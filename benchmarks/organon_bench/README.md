# Organon-Bench v1.0 (200 Formal Scientific Verification & RLVR Tasks)

**Organon-Bench v1.0** is an open, deterministic, anti-reward-hacking benchmark suite of **200 machine-verifiable scientific reasoning tasks** (**100 Physics** + **100 Systems Biology**) designed to evaluate frontier LLMs, autonomous scientific agents, and RLVR post-training loops.

Unlike synthetic math benchmarks where models can game formatting or exploit vacuous theorem statements, every task in `Organon-Bench` enforces:
1. **Spec-Locked Verification**: Certificates must match immutable mathematical targets (`.orgnc` exact arithmetic micro-checker + Lean 4 `OrganonKernel`, `0 sorry`, `trustLevel := 0`, `Kernel.isDefEq`).
2. **Anti-Hallucination Calibration (`CERTIFIABLE` vs `REFUTABLE`)**: Includes explicitly false/unbounded/thermodynamically-impossible instances (e.g. unbounded $\lambda_1 < 0$ quartic Higgs potentials, futile cycles, broken Wegscheider cycles, dimensionally invalid $\Pi$ groups) where claiming a proof scores `0.0`.
3. **Semantic Mutation Testing**: Every task specifies an adversarial semantic mutation that valid proofs must reject.

## Task Breakdown (`200` Total)

| Domain | Category | Tasks | Certifiable / Refutable | Primary Verifier |
| --- | --- | ---: | :---: | --- |
| Physics | `SOS_POTENTIAL` | 20 | 15 / 5 | `organon_certify_sos` / `OrganonKernel.Poly.SOS` |
| Physics | `LYAPUNOV_STABILITY` | 20 | 20 / 0 | `organon_certify_sos` (Lyapunov $-\dot{V} \ge 0$) |
| Physics | `CONTROL_BARRIER_CBF` | 20 | 20 / 0 | `organon_certify_sos` (CBF $\dot{h} + \alpha h \ge 0$) |
| Physics | `PICARD_NONLINEAR_ODE` | 20 | 20 / 0 | `organon_certify_ode` (Order-2 & `ExprQ` `sin`) |
| Physics | `BUCKINGHAM_PI_APPROX` | 20 | 15 / 5 | `OrganonKernel.LinearCert` (non-vacuous SI) |
| Biology | `SPARSE_CONSERVATION` | 20 | 20 / 0 | `OrganonKernel.LinearCert` + Semantic Mutation |
| Biology | `SECOND_LAW_FARKAS` | 20 | 12 / 8 | `organon-thermo` exact Bland Simplex Farkas |
| Biology | `WEGSCHEIDER_BALANCE` | 20 | 10 / 10 | `organon-thermo` exact reversible cycle balance |
| Biology | `THOMAS_IMPOSSIBILITY` | 20 | 20 / 0 | `OrganonKernel.Bio.Thomas` (DAG + Harary 2-color) |
| Biology | `CEGIS_OED_DISCOVERY` | 20 | 20 / 0 | `organon_cegis_repair` (1-edge & 2-edge) |

## Quick Evaluation
```bash
cargo build --release --bins
python3 scripts/generate_organon_bench.py
python3 scripts/eval_organon_bench.py
```

### Reference Organon Solver Baseline
- **Pass Rate:** `200 / 200` (`100.0%`, `0` false certifications on refutable instances)
- **Total Evaluation Time (over live `organon-mcp` stdio):** `0.24 s` (`1.2 ms` / task)
