# Summing the Bessel bounds over their denominator ideals

Read **report.pdf** for the seven-page mathematical argument. **report.tex** is the complete editable source. The first proposal changes the local Bessel integrals in the second-moment proof of Theorem B. The second concerns the torsion-function count in the Shimura model used in the determinant lower bound.

## Source and revisions

The study uses the readable edition in VladimirReshetnikov/ProveIt at `42fef19fc350f962f2764d4f969997453437fe61`. Its README attributes the original proof to Levent Alpöge, with Claude. The conclusions of the project concern the Riemann zeta function and Dirichlet L-functions. The report links to exact declarations in this edition. [Source](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/Lean/grh)

The twelve proposal directories at the study revision were considered. A second comparison at `6a67b12661e9ba9f9310381ded321e74752462f4` found that four had been removed, with no new proposals added. The four existing source files directly targeted by the two proposals and their immediate geometric inputs had identical Git blobs at both revisions. Some other parts of the proof had changed. Details and comparisons with earlier suggestions are in **comparison/**.

## What is checked

| Artifact | Status |
|---|---|
| `verification/WeightedShells.lean` | The per-piece inequality and support-cover integral bound elaborate over the extended nonnegative reals. Covers may overlap. |
| `verification/ShellBudget.lean` | The two explicit polynomial budgets and the logarithmic form of the estimate elaborate. |
| `verification/AdapterChecks.lean` | Checks the reserve comparison, one-frame factors, geometric series, and ideal-weight comparison. |
| `verification/AdapterContracts.lean` | Checks the complete new composition with the one-frame and geometric estimates as typed inputs. A second theorem checks support coverage and zeta summation over an explicit subtype. |
| `verification/PrimitiveDegree.lean` and `FrobeniusStep.lean` | Eight polynomial theorems elaborate. They include deduction of a power of q from truncated primitive/scalar identities, and Frobenius factorization of a tangent-vanishing primitive. The two compiled modules also passed targeted Lean kernel replay. |
| `integration/weighted-shells.patch` | A self-contained four-file candidate. Applies cleanly to the study revision. Its new common module is byte-for-byte the checked WeightedShells.lean. The integrated project modules and their downstream consumers await a build. |
| Shimura geometric adapter | Proved on paper in sections 5 and 6. The natural-function to polynomial passage and the final dimension argument remain to be integrated in the project. |

Every printed axiom closure in the supplied transcripts is contained in `propext`, `Classical.choice`, and `Quot.sound`. The report does not provide an independent verification of the repository's final theorems. The patch keeps the public consumer constants. Its 155-line net reduction describes the candidate text before integration. The tangent line counts are gross replacement footprints.

## Reproduce

Use Python 3, GNU-compatible patch tooling via Git, and the readable proof's Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set the following paths to the extracted archive directory and a checkout at the study revision.

```sh
archive=/absolute/path/to/grh_proof_simplifications
repo=/absolute/path/to/ProveIt
project="$repo/Analysis/GeneralizedRiemannHypothesis/Lean/grh"

python3 "$archive/checks/check_shells.py" "$repo"
python3 "$archive/checks/patch_footprint.py" "$repo"
python3 "$archive/checks/check_tangent.py"
python3 "$archive/checks/audit_tangent.py" "$project/src"
python3 "$archive/checks/audit_scope.py" "$repo"
git -C "$repo" apply --check "$archive/integration/weighted-shells.patch"
git -C "$repo" apply --numstat "$archive/integration/weighted-shells.patch"
```

The Python programs use only the standard library. The accompanying output files record 30,294 exact scalar comparisons, 2,220 ideal tuples over sixteen finite examples, and the tangent-space experiments. Output in **verification/logs/** records the separate Lean checks. After fetching the pinned Mathlib build cache in the proof project, run the following commands to elaborate the independent modules. The `.olean` needed by AdapterContracts is written to a temporary directory.

```sh
cd "$project"
lake exe cache get
lake env sh "$archive/verification/replay.sh" "$archive/verification"
```

For an integration build, use a separate checkout with the same revisions.

```sh
git -C "$repo" apply "$archive/integration/weighted-shells.patch"
cd "$project"
lake build New.Spanning.Frames.FiniteShells New.Spanning.Frames.RealShells
lake build Main
lake env lean scripts/PrintAxioms.lean
```

To regenerate the report in a standard TeX Live installation, run `pdflatex -halt-on-error report.tex` twice from the extracted directory. The PDF includes links to the guide and the source at the study revision.
