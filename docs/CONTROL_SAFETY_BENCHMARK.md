# Organon v1.2 Robotics & Control Theory Safety Benchmark (CBF / ROA / Lyapunov)

Formal safety & stability certification across **6 nonlinear control and robotics systems** using automatic S-procedure Positivstellensatz synthesis (`organon-sos`) + Order-2 Taylor-Picard reachability tubes — **6 / 6 kernel-verified in zero-dependency Lean 4 (`0 sorry`, default 200k heartbeats)**.

| # | Robotics / Control System | Certified Safety / Stability Property | SOS Rust / Microcheck / Lean 4 | Order-2 Picard Reachability (Lean 4) | BLAKE3 |
| --- | --- | --- | --- | --- | --- |
| 1 | **Quadrotor Vertical Hover (Drag)** | CBF h=4-2z^2-v^2>=0 (auto S-proc) + 20-step O2 tube | `13.8ms` / `4.39ms` / `269.9ms` (OK) | `40.58ms` / `6431.6ms` (20 steps, OK) | `e2e8c1cc9fad9ec4` |
| 2 | **Stabilized Inverted Pendulum** | Nonlinear ROA |theta|<=1 via Auto S-Proc (-Vdot>=0 on g>=0) | `19.01ms` / `6.04ms` / `482.3ms` (OK) | `48.02ms` / `7306.1ms` (20 steps, OK) | `cf8661499ef795b2` |
| 3 | **3D Rigid-Body Spacecraft (Euler)** | Global Nonlinear Attitude Lyapunov V=||w||^2 + 20-step O2 tube | `20.32ms` / `10.05ms` / `312.0ms` (OK) | `88.28ms` / `10502.8ms` (20 steps, OK) | `1204957d22bca7f2` |
| 4 | **Autonomous Robot Velocity Envelope** | Global Nonlinear CBF h=4-vx^2-vy^2>=0 + 20-step O2 tube | `12.06ms` / `6.89ms` / `254.3ms` (OK) | `45.39ms` / `9141.6ms` (20 steps, OK) | `99f1e2f3b8ec709d` |
| 5 | **Circular Obstacle Avoidance (CBF)** | Auto S-Proc CBF h=x^2+y^2-1>=0 (negative inside obstacle, >=0 outside) | `20.34ms` / `7.13ms` / `373.4ms` (OK) | — | `3c704d6d4495840b` |
| 6 | **Bioreactor Thermal Safety (CBF)** | Nonlinear Thermal Runaway Barrier h=4-c^2-T^2>=0 + 20-step O2 tube | `7.59ms` / `5.04ms` / `362.1ms` (OK) | `66.49ms` / `7353.2ms` (20 steps, OK) | `771b251c2621063e` |

## Reproducibility
```bash
python3 scripts/run_control_safety_benchmark.py
```
