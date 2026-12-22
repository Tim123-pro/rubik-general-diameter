# A General Asymptotic Diameter Theorem for Parallelizable Twisty Puzzles

**Author:** DMK - Tim123-pro  
**Date:** December 21, 2026  
**Repository:** <https://github.com/Tim123-pro/rubik-general-diameter> (verification tag: `v1.0-verification`, commit `ebb4f2a424407b9e3d00982248f8cfb6aac69ccd`; no proof-assistant or AI output is presented as an independent referee review).

---

## Contents of This Bundle

| Path | Purpose |
| :--- | :--- |
| `paper/general_diameter.tex` | Full LaTeX manuscript (`amsart`, 11pt, A4; compiles with zero errors, zero warnings, zero overfull/underfull hboxes) |
| `paper/general_diameter.pdf` | Compiled 61-page PDF manuscript |
| `run_all_checks.sh` | One-command clean-room reproducibility script (handles arbitrary paths, exits non-zero on any failure) |
| `CHECKSUMS.sha256` | SHA-256 digests of all 12 Lean, JSON, Python, and runner source files |
| `lean_mapping.json` | Machine-readable mapping of all 31 Lean 4 declarations to paper statements, exact kernel axioms, evidence layer, and unformalized obligations |
| `lean_proof/` | Standalone Lean 4 project (`leanprover/lean4:v4.37.1`, Lake 5.0.0, zero external packages / no Mathlib; uses only standard Lean kernel axioms `propext`, `Classical.choice`, `Quot.sound`; zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`) |
| `lean_proof/Main.lean` | `#print axioms` audit driver for all 31 headline declarations |
| `lean_proof/GeneralPuzzle/Basic.lean` | Declarations 1–8: left-to-right word inversion, commuting block order, cyclic compensation (`m \| e`), counting lower bound |
| `lean_proof/GeneralPuzzle/TubeStage.lean` | Declarations 9–14: Lemma 4.1 tube-stage action, length bound, outside/controlled-leakage compensation, single-component reverse bound |
| `lean_proof/GeneralPuzzle/Spectator.lean` | Declarations 15–16: Proposition 5.1 abstract spectator inclusion-exclusion |
| `lean_proof/GeneralPuzzle/Templates.lean` | Declarations 17–31: LTR cycle commutators (orders 2, 3, 5), 3-cycle LTR fix step, disjoint-support Goursat witnesses, board/cuboid parity laws, finite template certificates (`rubik_square`, `cuboid180`, `sqCuboid_side`), order-5 sweep balance, and arbitrary-`(n, lx, ly)` Pyraminx second-sweep separation |
| `lean_audit.log` | Complete clean-room build and `#print axioms` transcript from `run_all_checks.sh` |
| `verify_general_theorem.py` | 8-section standard-library Python 3.12 finite sanity-check script (zero external packages, deterministic seed `20261221`) |
| `audit_output.txt` | Complete output log from `python3 verify_general_theorem.py` |

---

## One-Command Clean-Room Reproduction

From the root directory of this bundle:

```bash
bash run_all_checks.sh
```

This script performs three automated checks and exits with non-zero status on any error, forbidden axiom, or failed assertion:

1. **Lean 4 clean build, `#print axioms` audit, and `lean_mapping.json` cross-check (`lean_proof/`):** Runs `lake clean`, `lake build`, `lake exe generalpuzzle`, and `lake env lean Main.lean`, confirms all 31 headline declarations use only standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` and zero `Lean.ofReduceBool` (ruling out `native_decide` compiler shortcuts), and verifies 31/31 declaration names and exact axiom lists against `lean_mapping.json`.
2. **Python 3.12 finite sanity checks (`verify_general_theorem.py`):** Verifies exact asymptotic leading constants, 200 random non-symmetric graded chains (max operator error `1.11e-16`), total sticker counts and `(CR2)` non-base vanishing across finite board/cuboid/Megaminx/Pyraminx simulators (including the complete 3-class `m=8` Megaminx with `4,332 = 12 + 480 + 3,840` stickers, exact length-22 square-cuboid cap 3-cycles, `n=12` Pyraminx `T(3,z)` diagonal `Alt(12)` conjugacy to `T(1,x)` and 3-cycle Dijkstra bound `<= 90` moves per 3-cycle, `n=10^6` Pyraminx 5-region residual ratio `4.4974 < 31/6`, exact BFS `chi_x` distance `dist(x*, s0) = m` on `2x2x1` and `4x2x1` strips, and labelled-strip parity pre-reduction worst-case `ceil(m/2)` for `m = 1..8`). Finite Python tests serve as sanity checks only and never substitute for the universal prose proofs in Sections 2–6.
3. **SHA-256 source integrity (`CHECKSUMS.sha256`):** Runs `sha256sum -c CHECKSUMS.sha256` across all 12 source files.

Tested environment: `Linux 6.18.65 x86_64`, `Lean 4.37.1` (`commit 6be762c4573d`), `Python 3.12.16`.

## Compiling the Manuscript

```bash
cd paper && pdflatex general_diameter.tex && pdflatex general_diameter.tex
```
