# Counting congruence rows in the theta-lift proof of Dirichlet GRH

Open **lattice_count.pdf** for the mathematical proof, the two corank cases, and the proposed changes to the Lean sources. The editable document is **lattice_count.tex**. At the existing pre-averaging interface the factor `2^k H^(2ρ+6)` can be replaced by `H exp([E:Q])`, with an additional division by the size of the residue quotient at full rank. The paper also gives an exact expression for every individual full-rank class.

## Files

| Path | Purpose |
|---|---|
| `lattice_count.tex`, `lattice_count.pdf` | Standalone LaTeX source and its compiled six-page report. |
| `lean/FiniteCokernel.lean` | Finite endomorphisms, quotient maps, distinct rows and surjective restrictions. |
| `lean/ConsecutiveZeta.lean` | The successive exponents in the rank recursion in an ordered commutative monoid. |
| `lean/ConsecutiveZetaPort.lean` | The specialization to ProveIt's submodule-zeta definition and its one-step recursion. |
| `lean/verify_lean.py`, `lean/verification.txt` | Rebuild and replay the two standalone modules and the specialization against the original source section. |
| `checks/` | Exact arithmetic tests, including individual full-rank kernel counts, and their output. |
| `audit/` | Proposal inventories, snapshot and blob checks, and a textual caller inventory. |
| `SHA256SUMS` | SHA-256 digests of the other archive entries. |

## Reproduce

The textual source anchors in the paper point to ProveIt commit `62adcb6aa2235f0223b4dea50558c891835829f9`. The four central lattice modules also agree byte for byte at the other three audited revisions. Use Python 3.9 or later for the scripts. In a ProveIt checkout with the relevant Git objects and a configured mathlib checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679`, run the following from this directory. Replace the two example paths with your checkout paths.

```sh
proveit=/path/to/ProveIt
mathlib=/path/to/mathlib4

sha256sum -c SHA256SUMS
python3 checks/check_kernel_count.py
python3 audit/verify_snapshots.py "$proveit"
python3 audit/source_audit.py "$proveit/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src"
python3 lean/verify_lean.py "$proveit" "$mathlib"
latexmk -pdf -interaction=nonstopmode -halt-on-error lattice_count.tex
```

Use Lean 4.35.0, with `lake`, `lean`, and `leanchecker` on PATH for the Lean check. A standard mathlib checkout can obtain the compiled prerequisites with `lake exe cache get`. The check script uses a temporary module for the specialization. It extracts `section SubmoduleZeta` verbatim from the checkout, imports the necessary mathlib modules, appends the new theorem, compiles it and replays it. It also compiles and replays the finite-cokernel and abstract product modules. The snapshot audit needs the four Git commits listed in `audit/proposal_snapshots.tsv`. A shallow clone may need to fetch them.

The full lattice inequality and class formula have mathematical proofs in the report. Applying the checked lemmas to the adelic residue maps and elaborating the revised `LatticesOfCorank.lean` and its downstream consumer are the remaining formal integration work. The reported 383-line region is a count of existing source lines. No whole-project deletion count, timing improvement, or new end-to-end proof check is claimed.
