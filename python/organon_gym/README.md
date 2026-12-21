# `organon-gym` — Zero-Dependency Python SDK for Organon

Async and synchronous Python client + multi-worker RLVR pool (`OrganonClient`, `OrganonWorkerPool`) talking to `organon-mcp` over JSON-RPC 2.0 stdio.

## Quickstart

```python
import asyncio
from organon_gym import OrganonWorkerPool

async def main():
    async with OrganonWorkerPool(binary="organon-mcp", workers=4) as pool:
        results = await pool.verify_batch([...])
        print(results[0])

asyncio.run(main())
```

See the main repository for full documentation: https://github.com/metaforismo/organon
