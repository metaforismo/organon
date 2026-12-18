"""Zero-friction Python SDK for Organon (RLVR worker pool + MCP client)."""

from .client import OrganonClient, OrganonWorkerPool, RlvrResult

__all__ = ["OrganonClient", "OrganonWorkerPool", "RlvrResult"]
__version__ = "0.8.0"
