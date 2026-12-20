# Organon v1.1 Continuous-Physics SOS + Picard ODE Benchmark (10 Nonlinear Systems)

Reproducible end-to-end verification across **10 classic nonlinear dynamical systems** spanning classical mechanics, chaos theory, systems biology, computational neuroscience, high-energy physics, and statistical physics (`scripts/run_physics_benchmark.py`).

Every certificate below was:
1. Synthesized automatically in Rust (`organon sos` / `organon picard --order 2` / `ExprQ` transcendental),
2. Independently cross-verified by the `< 1 ms` BLAKE3 `.orgnc` micro-checker (`organon verify-cert`),
3. Formally kernel-verified in **zero-dependency Lean 4 (`OrganonKernel`, `0 sorry`, default 200,000 heartbeats)**, and
4. Cross-checked against high-precision RK4 numerical trajectories (**100% containment** across every step).

| # | Dynamical System | Type | SOS Synth / Lean 4 | Picard Steps & Order | Picard Rust / Microcheck / Lean 4 | RK4 Contained | Over-Approx Ratio | Highlight / Cross-Check |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | **Damped Harmonic Oscillator** | 2D dissipative linear | `7.99ms` / `526.2ms` (OK) | 50 steps (O2) | `36.81ms` / `14.28ms` / `14404.5ms` | **50/50** | `0.66x` | Lyapunov V=x^2+y^2, -Vdot=y^2>=0 + 50-step tube 100% RK4 contained |
| 2 | **Duffing Oscillator** | 2D cubic nonlinear | `23.99ms` / `351.1ms` (OK) | 30 steps (O2) | `71.74ms` / `24.82ms` / `10074.1ms` | **30/30** | `0.14x` | Linear beta=0 falsified (MUS=['linear_hooke_beta_0'], delta=0.01) |
| 3 | **Van der Pol Oscillator** | 2D stiff limit cycle | — | 25 steps (O2) | `49.55ms` / `19.69ms` / `8916.2ms` | **25/25** | `0.04x` | Order-2 cuts wrapping 44.3x vs Order-1 (0.0461 -> 0.00104) |
| 4 | **Lotka-Volterra Predator-Prey** | 2D bilinear CRNT | — | 20 steps (O2) | `35.06ms` / `12.78ms` / `5149.7ms` | **20/20** | `0.07x` | Strict positivity certified across all 20 steps; illegal IC exits box |
| 5 | **Sel'kov Glycolysis** | 2D cubic biochemical | — | 25 steps (O2) | `67.94ms` / `22.43ms` / `6999.5ms` | **25/25** | `0.02x` | Exact cubic autocatalysis tube certified + RK4 100% contained |
| 6 | **Lorenz-63 Chaotic Attractor** | 3D chaotic quadratic | `6.49ms` / `231.5ms` (OK) | 15 steps (O2) | `50.33ms` / `15.29ms` / `5958.7ms` | **15/15** | `0.45x` | Global trapping ellipsoid (2000 - Vdot >= 0) SOS verified in Lean 4 |
| 7 | **Rössler Chaotic System** | 3D chaotic (100 steps) | — | 100 steps (O2) | `170.28ms` / `57.22ms` / `39749.6ms` | **100/100** | `0.28x` | 100 steps Lean-verified; max_denom=100000 <= 100000 (0 blowup) |
| 8 | **FitzHugh-Nagumo Neuron** | 2D excitable cubic | `18.09ms` / `396.9ms` (OK) | 25 steps (O2) | `44.67ms` / `17.8ms` / `7273.5ms` | **25/25** | `0.02x` | Global membrane-voltage dissipativity SOS (5 - Vdot >= 0) + spike tube |
| 9 | **2HDM Higgs Potential (4D)** | 4D quartic HEP | `12.63ms` / `486.2ms` (OK) | — | — | — | — | Automatic 4D SOS Lean-verified; lambda1=-1 refuted with negative witness |
| 10 | **Kuramoto Oscillators (N=3)** | 3D transcendental (sin) | — | 15 steps (O1) | `140.48ms` / `34.65ms` / `7003.3ms` | **15/15** | `0.48x` | sinTaylor7 Lean-verified; phase gap contracts 1.000 -> <=0.721 |

## Reproducibility
```bash
cargo build --release --bins
./scripts/build_lean.sh
python3 scripts/run_physics_benchmark.py
```
