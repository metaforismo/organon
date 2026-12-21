# Organon v1.2 Robotics & Control Theory Safety Benchmark (CBF / ROA / Lyapunov)

Formal safety & stability certification across **6 nonlinear control and robotics systems** using automatic S-procedure Positivstellensatz synthesis (`organon-sos`) + Order-2 Taylor-Picard reachability tubes — **6 / 6 kernel-verified in zero-dependency Lean 4 (`0 sorry`, default 200k heartbeats)**.

| # | Robotics / Control System | Certified Safety / Stability Property | SOS Rust / Microcheck / Lean 4 | Order-2 Picard Reachability (Lean 4) | BLAKE3 |
| --- | --- | --- | --- | --- | --- |
| 1 | **Quadrotor Vertical Hover (Drag)** | CBF h=4-2z^2-v^2>=0 (auto S-proc) + 20-step O2 tube | `606.35ms` / `14.97ms` / `3558.6ms` (OK) | `295.64ms` / `120340.9ms` (20 steps, OK) | `59dadabeb33956ff` |
| 2 | **Stabilized Inverted Pendulum** | Nonlinear ROA |theta|<=1 via Auto S-Proc (-Vdot>=0 on g>=0) | `42.73ms` / `37.93ms` / `5704.9ms` (OK) | `365.48ms` / `100596.3ms` (20 steps, OK) | `ba2d500054857fb5` |
| 3 | **3D Rigid-Body Spacecraft (Euler)** | Global Nonlinear Attitude Lyapunov V=||w||^2 + 20-step O2 tube | `38.49ms` / `15.62ms` / `2335.6ms` (OK) | `558.22ms` / `61823.6ms` (20 steps, OK) | `6a6c3f3332b117db` |
| 4 | **Autonomous Robot Velocity Envelope** | Global Nonlinear CBF h=4-vx^2-vy^2>=0 + 20-step O2 tube | `49.69ms` / `17.73ms` / `1336.4ms` (OK) | `117.71ms` / `21324.5ms` (20 steps, OK) | `49f4ea1510cbb25c` |
| 5 | **Circular Obstacle Avoidance (CBF)** | Auto S-Proc CBF h=x^2+y^2-1>=0 (negative inside obstacle, >=0 outside) | `61.53ms` / `31.9ms` / `1287.6ms` (OK) | — | `e67fbccb05b7a6b1` |
| 6 | **Bioreactor Thermal Safety (CBF)** | Nonlinear Thermal Runaway Barrier h=4-c^2-T^2>=0 + 20-step O2 tube | `22.24ms` / `13.59ms` / `2095.4ms` (OK) | `185.26ms` / `58490.2ms` (20 steps, OK) | `21384dc1c1947362` |

## Reproducibility
```bash
python3 scripts/run_control_safety_benchmark.py
```
