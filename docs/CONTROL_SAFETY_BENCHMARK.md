# Organon v1.2 Robotics & Control Theory Safety Benchmark (CBF / ROA / Lyapunov)

Formal safety & stability certification across **6 nonlinear control and robotics systems** using automatic S-procedure Positivstellensatz synthesis (`organon-sos`) + Order-2 Taylor-Picard reachability tubes — **6 / 6 kernel-verified in zero-dependency Lean 4 (`0 sorry`, default 200k heartbeats)**.

| # | Robotics / Control System | Certified Safety / Stability Property | SOS Rust / Microcheck / Lean 4 | Order-2 Picard Reachability (Lean 4) | BLAKE3 |
| --- | --- | --- | --- | --- | --- |
| 1 | **Quadrotor Vertical Hover (Drag)** | CBF h=4-2z^2-v^2>=0 (auto S-proc) + 20-step O2 tube | `27.08ms` / `8.05ms` / `1323.9ms` (OK) | `35.83ms` / `7788.8ms` (20 steps, OK) | `e27974ed5c8cd4af` |
| 2 | **Stabilized Inverted Pendulum** | Nonlinear ROA |theta|<=1 via Auto S-Proc (-Vdot>=0 on g>=0) | `11.48ms` / `5.38ms` / `375.5ms` (OK) | `38.03ms` / `5944.2ms` (20 steps, OK) | `14b7a2adadd16c13` |
| 3 | **3D Rigid-Body Spacecraft (Euler)** | Global Nonlinear Attitude Lyapunov V=||w||^2 + 20-step O2 tube | `10.66ms` / `5.44ms` / `193.9ms` (OK) | `44.45ms` / `5737.5ms` (20 steps, OK) | `5d58a80395d6b1f8` |
| 4 | **Autonomous Robot Velocity Envelope** | Global Nonlinear CBF h=4-vx^2-vy^2>=0 + 20-step O2 tube | `4.97ms` / `3.18ms` / `161.5ms` (OK) | `33.71ms` / `3864.2ms` (20 steps, OK) | `55504d00978df8af` |
| 5 | **Circular Obstacle Avoidance (CBF)** | Auto S-Proc CBF h=x^2+y^2-1>=0 (negative inside obstacle, >=0 outside) | `10.14ms` / `3.13ms` / `198.9ms` (OK) | — | `c0f33a8216bef02c` |
| 6 | **Bioreactor Thermal Safety (CBF)** | Nonlinear Thermal Runaway Barrier h=4-c^2-T^2>=0 + 20-step O2 tube | `4.8ms` / `3.16ms` / `199.4ms` (OK) | `40.45ms` / `4706.6ms` (20 steps, OK) | `3cc016ddbffe4640` |

## Reproducibility
```bash
python3 scripts/run_control_safety_benchmark.py
```
