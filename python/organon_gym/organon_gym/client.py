"""Async persistent worker pool & sync convenience client over `organon-mcp`.

Integrates Organon into PyTorch, JAX, verl, OpenRLHF, or autonomous agent loops in 3 lines:

    async with OrganonWorkerPool(binary="organon-mcp", workers=8) as pool:
        results = await pool.verify_batch(rollouts)
"""

from __future__ import annotations

import asyncio
import json
import os
import subprocess
from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class RlvrResult:
    status: str
    reward: float
    cached: bool
    latency_ms: int
    proof_hash: str
    axioms_used: list[str]
    diagnostics: list[dict[str, Any]]

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> RlvrResult:
        return cls(
            status=str(d.get("status", "UNKNOWN")),
            reward=float(d.get("reward", 0.0)),
            cached=bool(d.get("cached", False)),
            latency_ms=int(d.get("latency_ms", 0)),
            proof_hash=str(d.get("proof_hash", "")),
            axioms_used=list(d.get("axioms_used", [])),
            diagnostics=list(d.get("diagnostics", [])),
        )


class OrganonWorkerPool:
    """Persistent async worker pool over `organon-mcp` for high-throughput RLVR & agent tooling."""

    def __init__(
        self,
        binary: str = "organon-mcp",
        workers: int = 4,
        env: dict[str, str] | None = None,
    ) -> None:
        self._binary = binary
        self._workers = max(1, workers)
        self._env = {**os.environ, **(env or {})}
        self._queue: asyncio.Queue[asyncio.subprocess.Process] = asyncio.Queue()
        self._procs: list[asyncio.subprocess.Process] = []
        self._req_id = 0

    async def __aenter__(self) -> OrganonWorkerPool:
        await self.start()
        return self

    async def __aexit__(self, *_: Any) -> None:
        await self.close()

    async def start(self) -> None:
        for _ in range(self._workers):
            proc = await asyncio.create_subprocess_exec(
                self._binary,
                stdin=asyncio.subprocess.PIPE,
                stdout=asyncio.subprocess.PIPE,
                stderr=asyncio.subprocess.DEVNULL,
                env=self._env,
            )
            await self._rpc(proc, "initialize", {})
            self._procs.append(proc)
            await self._queue.put(proc)

    async def close(self) -> None:
        for proc in self._procs:
            if proc.returncode is None:
                proc.terminate()
                try:
                    await asyncio.wait_for(proc.wait(), timeout=5.0)
                except asyncio.TimeoutError:
                    proc.kill()
                    await proc.wait()
        self._procs.clear()
        while not self._queue.empty():
            self._queue.get_nowait()

    async def _rpc(
        self, proc: asyncio.subprocess.Process, method: str, params: dict[str, Any]
    ) -> dict[str, Any]:
        self._req_id += 1
        payload = (
            json.dumps({"jsonrpc": "2.0", "id": self._req_id, "method": method, "params": params})
            + "\n"
        )
        assert proc.stdin is not None and proc.stdout is not None
        proc.stdin.write(payload.encode("utf-8"))
        await proc.stdin.drain()
        raw = await proc.stdout.readline()
        if not raw:
            raise RuntimeError("organon-mcp worker closed stdout unexpectedly")
        return json.loads(raw.decode("utf-8"))

    async def list_tools(self) -> list[dict[str, Any]]:
        proc = await self._queue.get()
        try:
            resp = await self._rpc(proc, "tools/list", {})
            return list(resp["result"]["tools"])
        finally:
            await self._queue.put(proc)

    async def call_tool(self, name: str, arguments: dict[str, Any]) -> dict[str, Any]:
        proc = await self._queue.get()
        try:
            resp = await self._rpc(proc, "tools/call", {"name": name, "arguments": arguments})
            if "error" in resp and resp["error"] is not None:
                raise RuntimeError(resp["error"]["message"])
            return json.loads(resp["result"]["content"][0]["text"])
        finally:
            await self._queue.put(proc)

    async def verify_lean(self, task: dict[str, Any]) -> RlvrResult:
        raw = await self.call_tool("organon_verify_lean", task)
        return RlvrResult.from_dict(raw)

    async def verify_batch(self, tasks: list[dict[str, Any]]) -> list[RlvrResult]:
        """Evaluate an RLVR rollout batch concurrently across all warm workers."""
        return list(await asyncio.gather(*(self.verify_lean(t) for t in tasks)))

    async def inspect(self, path: str) -> dict[str, Any]:
        return await self.call_tool("organon_inspect", {"path": path})

    async def certify(
        self,
        path: str,
        emit_cert_path: str | None = None,
        emit_lean_dir: str | None = None,
    ) -> dict[str, Any]:
        args: dict[str, Any] = {"path": path}
        if emit_cert_path:
            args["emit_cert_path"] = emit_cert_path
        if emit_lean_dir:
            args["emit_lean_dir"] = emit_lean_dir
        return await self.call_tool("organon_certify", args)

    async def falsify(
        self,
        assumptions: list[dict[str, Any]],
        experimental_lo: float,
        experimental_hi: float,
        risk_delta: float = 0.01,
    ) -> dict[str, Any]:
        return await self.call_tool(
            "organon_falsify",
            {
                "assumptions": assumptions,
                "experimental_lo": experimental_lo,
                "experimental_hi": experimental_hi,
                "risk_delta": risk_delta,
            },
        )

    async def cegis_bio(
        self, sbml_path: str, observed: str = "oscillations", top_k: int = 5
    ) -> dict[str, Any]:
        return await self.call_tool(
            "organon_cegis_repair",
            {"mode": "bio", "sbml_path": sbml_path, "observed": observed, "top_k": top_k},
        )

    async def cegis_physics(
        self,
        quantities: list[dict[str, Any]],
        target_dim: dict[str, int],
        empirical_residuals: list[float],
        max_total_degree: int = 6,
        top_k: int = 5,
    ) -> dict[str, Any]:
        return await self.call_tool(
            "organon_cegis_repair",
            {
                "mode": "physics",
                "quantities": quantities,
                "target_dim": target_dim,
                "empirical_residuals": empirical_residuals,
                "max_total_degree": max_total_degree,
                "top_k": top_k,
            },
        )

    async def oed_design(
        self, hypotheses: list[str], experiments: list[dict[str, Any]]
    ) -> dict[str, Any]:
        return await self.call_tool(
            "organon_oed_design", {"hypotheses": hypotheses, "experiments": experiments}
        )

    async def certify_ode(
        self,
        rhs: list[list[Any]] | None,
        y0: list[list[str]],
        step_h: str,
        steps: int = 10,
        grid_den: int = 10_000,
        model_id: str = "picard_ode",
        order: int = 1,
        expr_rhs: list[dict[str, Any]] | None = None,
        emit_cert_path: str | None = None,
        emit_lean_path: str | None = None,
    ) -> dict[str, Any]:
        args: dict[str, Any] = {
            "model_id": model_id,
            "order": order,
            "y0": y0,
            "step_h": step_h,
            "steps": steps,
            "grid_den": grid_den,
        }
        if expr_rhs is not None:
            args["expr_rhs"] = expr_rhs
        elif rhs is not None:
            args["rhs"] = rhs
        if emit_cert_path is not None:
            args["emit_cert_path"] = emit_cert_path
        if emit_lean_path is not None:
            args["emit_lean_path"] = emit_lean_path
        return await self.call_tool("organon_certify_ode", args)

    async def certify_sos(
        self,
        *,
        model_id: str = "sos_cert",
        mode: str = "direct",
        target: list[Any] | None = None,
        rhs: list[Any] | None = None,
        v_poly: list[Any] | None = None,
        offset_c: str | None = None,
        h_poly: list[Any] | None = None,
        alpha: str | None = None,
        constraints: list[dict[str, Any]] | None = None,
        max_iters: int = 1500,
        emit_cert_path: str | None = None,
        emit_lean_path: str | None = None,
    ) -> dict[str, Any]:
        args: dict[str, Any] = {
            "model_id": model_id,
            "mode": mode,
            "max_iters": max_iters,
        }
        if target is not None:
            args["target"] = target
        if rhs is not None:
            args["rhs"] = rhs
        if v_poly is not None:
            args["v_poly"] = v_poly
        if offset_c is not None:
            args["offset_c"] = offset_c
        if h_poly is not None:
            args["h_poly"] = h_poly
        if alpha is not None:
            args["alpha"] = alpha
        if constraints is not None:
            args["constraints"] = constraints
        if emit_cert_path is not None:
            args["emit_cert_path"] = emit_cert_path
        if emit_lean_path is not None:
            args["emit_lean_path"] = emit_lean_path
        return await self.call_tool("organon_certify_sos", args)

    async def list_resources(self) -> list[dict[str, Any]]:
        proc = await self._queue.get()
        try:
            resp = await self._rpc(proc, "resources/list", {})
            return resp["result"]["resources"]
        finally:
            await self._queue.put(proc)

    async def list_prompts(self) -> list[dict[str, Any]]:
        proc = await self._queue.get()
        try:
            resp = await self._rpc(proc, "prompts/list", {})
            return resp["result"]["prompts"]
        finally:
            await self._queue.put(proc)


class OrganonClient:
    """Synchronous single-process client for notebooks and scripts."""

    def __init__(self, binary: str = "organon-mcp", env: dict[str, str] | None = None) -> None:
        self._proc = subprocess.Popen(
            [binary],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            env={**os.environ, **(env or {})},
        )
        self._req_id = 0
        self._rpc("initialize", {})

    def __enter__(self) -> OrganonClient:
        return self

    def __exit__(self, *_: Any) -> None:
        self.close()

    def close(self) -> None:
        if self._proc.poll() is None:
            self._proc.terminate()
            self._proc.wait(timeout=5)

    def _rpc(self, method: str, params: dict[str, Any]) -> dict[str, Any]:
        self._req_id += 1
        assert self._proc.stdin is not None and self._proc.stdout is not None
        self._proc.stdin.write(
            json.dumps({"jsonrpc": "2.0", "id": self._req_id, "method": method, "params": params})
            + "\n"
        )
        self._proc.stdin.flush()
        raw = self._proc.stdout.readline()
        if not raw:
            raise RuntimeError("organon-mcp closed stdout unexpectedly")
        return json.loads(raw)

    def call_tool(self, name: str, arguments: dict[str, Any]) -> dict[str, Any]:
        resp = self._rpc("tools/call", {"name": name, "arguments": arguments})
        if "error" in resp and resp["error"] is not None:
            raise RuntimeError(resp["error"]["message"])
        return json.loads(resp["result"]["content"][0]["text"])
