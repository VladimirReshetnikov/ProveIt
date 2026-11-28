# One quadrature identity for the stationary position

Read **report.pdf**. The editable main source is **report.tex** and the arithmetic appendix is **arithmetic.tex**. The report proposes two independent replacements in the theta-lift proof of Dirichlet GRH. The primary result constructs the stationary position from one top-coefficient identity on the combined weight sets. The appendix obtains an exactly smaller uniform integer for the odd Selmer bound.

## Build the report

With standard TeX Live installed, run the following after extracting the archive.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex
```

## Verify the mathematics in Lean

The reference ProveIt revision is `6e1b236f34f7840c014fac93343746acfa69223b`, the Lean release is `v4.35.0`, and the Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. From an extracted copy, point the script to a configured checkout of that Mathlib revision, or the repository's configured `Analysis/GeneralizedRiemannHypothesis/Lean/grh` project. The relevant Mathlib compiled dependencies must be present (use `lake exe cache get` inside the chosen project when setting it up). Put the pinned toolchain's `lake` on PATH.

```sh
bash check_lean.sh /path/to/configured/mathlib-or-grh
```

The script compiles six modules into a fresh temporary directory using the supplied project's environment. It replays them with Lean's checker and prints axiom dependencies. The original output is in `verification/lean.txt`.

| File | Content |
| --- | --- |
| JointQuadrature.lean | Combined interpolation, signed rank-one correction, normalized cardinal columns and four scalar Gram identities |
| OrderedNodes.lean | Signs in the repository's ordering and derivative identities on both node sets |
| FlagIndependence.lean | Complex independence and the shift of the flag |
| CoordinateBounds.lean | Coordinate bounds for the flag, its extended powers and the isometric columns |
| PositionMatrices.lean | Complex matrix equalities, including the full common positive block |
| ArithmeticIntegers.lean | Integer polynomial interpolation with a factorial denominator and eigenvalue divisibility over a commutative ring |
| CheckAxioms.lean | Axiom reports for principal verified statements |

The five stationary-position modules establish the finite construction on canonical sum coordinates. The repository-specific packaging into `IsSteep.exists_isStationary`, a build of its clients, a checked port of the entire Voronoi witness, and the resulting net source-line savings are open integration work.

## Reproduce the exact examples and source audit

```sh
python3 check_stationary.py
python3 check_arithmetic.py
python3 audit/check_sources.py /path/to/ProveIt
```

The first script uses the Python standard library. The second also requires SymPy. The audit uses Git and expects the reference commit in the local repository. Its output is recorded in `audit/source_result.json`. Both example scripts should run with Python assertions enabled. `audit/proposals.tsv` summarizes all 32 proposal packages at the reference commit. `audit/revision_comparison.json` records the comparison with the later observed branch head. The user-facing report links to immutable source locations.
