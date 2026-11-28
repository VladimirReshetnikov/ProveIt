# Compact localization for the coprime-factor term

Start with **report.pdf**. Pages 2–4 prove the proposed replacement for the local trace-formula theorem. Page 5 maps it to the Lean development, and page 6 compares the closest earlier proposals. The original LaTeX is in **report.tex**.

## Contents

| Path | Purpose |
| --- | --- |
| `lean/` | Eleven small Lean modules checking the common compact bound, cancellation on an orbit, the compact normalized subgroup, projector incidence, masks on the closed locus, a finite cover, and an optional congruence-cell formulation. |
| `port/ProjectorAdapter.lean` | The project-specific polynomial conjugator on a fibre defined by the **image** of the primary projector, including a continuity lemma. The import names the source module containing the existing projector facts. |
| `port/replay.py` | Replays the adapter against verbatim declarations from three SHA-256-checked project files. The script compiles and kernel-checks the resulting module without requiring a prior build of the full project. |
| `checks/` | Standalone Lean driver, axiom inspection, exact arithmetic tests, and Python source-line and dependency audit. |
| `audit/` | Captured verification results, proposal inventories, and the revision and blob IDs used in the comparison. |
| `SHA256SUMS` | Checksums of every other file in the package. |

The mathematical statement is the one exported as `New.eq_zero_of_coprime_factors`. The included components formalize individual steps. A production replacement still has to instantiate the local-field subgroup, the relative test space and the finite average from the existing cuspidality API, and rebuild downstream consumers. The 614 physical lines (453 nonblank code lines) in the report measure two disjoint intervals of the existing derivation. Net deletions, compile times and the full RH/GRH development were outside these runs.

## Reproduce the checks

Use the ProveIt and Mathlib commits below, a working Mathlib checkout with the imported oleans, and Lean 4.35.0 with `lean`, `leanchecker` and `lake` on PATH. The exact tests need Python 3 and SymPy. Starting in this extracted directory, set the paths to your two checkouts.

```sh
BUNDLE=$(pwd)
GRH=/absolute/path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh
MATHLIB=/absolute/path/to/mathlib4

(cd "$MATHLIB" && bash "$BUNDLE/checks/verify_lean.sh")
python3 port/replay.py "$GRH/src" "$MATHLIB"
python3 checks/audit_sources.py "$GRH"
python3 checks/check_examples.py
sha256sum -c SHA256SUMS
```

For the PDF, run `pdflatex report.tex` twice in a working copy with the LaTeX packages listed in its preamble. The compilation also generates the internal equation links. The substantive Lean declarations reviewed with `#print axioms` depend only on `propext`, `Classical.choice` and `Quot.sound`. The exact tests include a nonintegral rank-two conjugator and examples with repeated eigenvalues inside a factor.

## Source comparison

- [ProveIt source and guide at the analysis commit](https://github.com/VladimirReshetnikov/ProveIt/tree/14a6a5c3bfcba64efa6957ab9b6b3abe73ecfc64/Analysis/GeneralizedRiemannHypothesis)
- [Original coprime-factor theorem](https://github.com/VladimirReshetnikov/ProveIt/blob/14a6a5c3bfcba64efa6957ab9b6b3abe73ecfc64/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Lib/Adelic/TraceFormula/CoprimeFactors.lean#L752)
- [Mathlib revision used in the Lean runs](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
- [Proposal directory at the last revision compared](https://github.com/VladimirReshetnikov/ProveIt/tree/033bb93ec8e3b2fb979769457286b5c5c5faded1/Analysis/GeneralizedRiemannHypothesis/docs/proposals)
- [Historical false-lift averaging proposal](https://github.com/VladimirReshetnikov/ProveIt/tree/6e1b236f34f7840c014fac93343746acfa69223b/Analysis/GeneralizedRiemannHypothesis/docs/proposals/GRH_false_lift_averaging_proposal)
- [Historical orbital-theta exchange proposal](https://github.com/VladimirReshetnikov/ProveIt/tree/6e1b236f34f7840c014fac93343746acfa69223b/Analysis/GeneralizedRiemannHypothesis/docs/proposals/orbital_theta_exchange)

The three proposal-directory snapshots contain 16 distinct folder names in total. The seven relevant Lean source files have identical Git blobs across all three snapshots. The historical index adds 46 named entries. The name and text inventories support the comparison on page 6, where the nearest antecedents are distinguished by their hypotheses and conclusions.
