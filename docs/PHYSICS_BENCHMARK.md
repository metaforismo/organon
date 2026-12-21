# Organon v1.1 Continuous-Physics SOS + Picard ODE Benchmark (10 Nonlinear Systems)

Reproducible end-to-end verification across **10 classic nonlinear dynamical systems** spanning classical mechanics, chaos theory, systems biology, computational neuroscience, high-energy physics, and statistical physics (`scripts/run_physics_benchmark.py`).

Every certificate below was:
1. Synthesized automatically in Rust (`organon sos` / `organon picard --order 2` / `ExprQ` transcendental),
2. Independently cross-verified by the `< 1 ms` BLAKE3 `.orgnc` micro-checker (`organon verify-cert`),
3. Formally kernel-verified in **zero-dependency Lean 4 (`OrganonKernel`, `0 sorry`, default 200,000 heartbeats)**, and
4. Cross-checked against high-precision RK4 numerical trajectories (**100% containment** across every step).

| # | Dynamical System | Type | SOS Synth / Lean 4 | Picard Steps & Order | Picard Rust / Microcheck / Lean 4 | RK4 Contained | Over-Approx Ratio | Highlight / Cross-Check |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | **Damped Harmonic Oscillator** | 2D dissipative linear | `5.48ms` / `162.2ms` (OK) | 50 steps (O2) | `27.56ms` / `11.15ms` / `7869.5ms` | **50/50** | `0.66x` | Lyapunov V=x^2+y^2, -Vdot=y^2>=0 + 50-step tube 100% RK4 contained |
| 2 | **Duffing Oscillator** | 2D cubic nonlinear | `6.03ms` / `125.5ms` (OK) | 30 steps (O2) | `33.79ms` / `11.26ms` / `5640.2ms` | **30/30** | `0.14x` | Linear beta=0 falsified (MUS=['linear_hooke_beta_0'], delta=0.01) |
| 3 | **Van der Pol Oscillator** | 2D stiff limit cycle | — | 25 steps (O2) | `40.53ms` / `15.59ms` / `6424.1ms` | **25/25** | `0.04x` | Order-2 cuts wrapping 44.3x vs Order-1 (0.0461 -> 0.00104) |
| 4 | **Lotka-Volterra Predator-Prey** | 2D bilinear CRNT | — | 20 steps (O2) | `27.5ms` / `10.97ms` / `4316.7ms` | **20/20** | `0.07x` | Strict positivity certified across all 20 steps; illegal IC exits box |
| 5 | **Sel'kov Glycolysis** | 2D cubic biochemical | — | 25 steps (O2) | `55.37ms` / `18.13ms` / `5785.4ms` | **25/25** | `0.02x` | Exact cubic autocatalysis tube certified + RK4 100% contained |
| 6 | **Lorenz-63 Chaotic Attractor** | 3D chaotic quadratic | `6.37ms` / `170.8ms` (OK) | 15 steps (O2) | `37.28ms` / `11.66ms` / `5212.1ms` | **15/15** | `0.45x` | Global trapping ellipsoid (2000 - Vdot >= 0) SOS verified in Lean 4 |
| 7 | **Rössler Chaotic System** | 3D chaotic (100 steps) | — | 100 steps (O2) | `144.51ms` / `49.4ms` / `33968.1ms` | **100/100** | `0.28x` | 100 steps Lean-verified; max_denom=100000 <= 100000 (0 blowup) |
| 8 | **FitzHugh-Nagumo Neuron** | 2D excitable cubic | `16.6ms` / `350.9ms` (OK) | 25 steps (O2) | `32.7ms` / `12.99ms` / `5239.8ms` | **25/25** | `0.02x` | Global membrane-voltage dissipativity SOS (5 - Vdot >= 0) + spike tube |
| 9 | **2HDM Higgs Potential (4D)** | 4D quartic HEP | `9.51ms` / `350.7ms` (OK) | — | — | — | — | Automatic 4D SOS Lean-verified; lambda1=-1 refuted with negative witness |
| 10 | **Kuramoto Oscillators (N=3)** | 3D transcendental (sin) | — | 15 steps (O1) | `58.42ms` / `16.04ms` / `4098.1ms` | **15/15** | `0.4x` | sinTaylor7 Lean-verified; phase gap contracts 1.000 -> <=0.719 |

## Reproducibility
```bash
cargo build --release --bins
./scripts/build_lean.sh
python3 scripts/run_physics_benchmark.py
```
