# Counting stable subspaces in the Dirichlet GRH proof

Read **report.pdf**. The recommended first change is in §1. It evaluates Green's local label characters at the identity by counting flags. Sections 2–5 derive the supporting character identities from one polynomial and explain the consequences for the pinned source. Sections 6–7 give two independent changes to the theta-lift argument. Section 8 records what has been verified and what an integrated port needs.

## Archive

| Path | Contents |
| --- | --- |
| `report.tex`, `parts/` | Complete editable LaTeX source |
| `lean/` | Six standalone modules with printed axiom dependencies |
| `port/GreenIdentityPort.lean` | Identity-value formula for a homogeneous Hall factor, checked with the definitions of the pinned Hall algebra |
| `port/replay_identity.py` | Elaboration of that bridge against definitions extracted directly from a hash-checked source file |
| `checks/` | Exhaustive finite checks, source and proposal audits, and the standalone Lean replay script |
| `verification/` | Outputs of the mathematical checks, Lean elaboration and kernel replay, source-adapter replay and revision check |
| `audit/green_source.txt` | Physical source ranges, lexical callers and an import path from Main |
| `audit/proposal_census.tsv` | Every proposal directory at the reference revision, its Git tree ID, number of TeX sources and subject |

## Reproduce

The source revision is [VladimirReshetnikov/ProveIt at f05a07be](https://github.com/VladimirReshetnikov/ProveIt/tree/f05a07be3bda29ddd100931fdb4bb28aeeaaa52b/Analysis/GeneralizedRiemannHypothesis). The proof package uses Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Use an existing checkout at this revision with the required dependencies installed. Place the pinned toolchain on PATH. Run the commands below from the extracted archive with an absolute checkout path.

```sh
archive_dir=$(pwd)
proveit=/absolute/path/to/ProveIt
project="$proveit/Analysis/GeneralizedRiemannHypothesis/Lean/grh"

python3 checks/verify_pin.py "$proveit"
python3 checks/audit_green_source.py "$project/src"
python3 checks/check_degrees.py
python3 checks/check_boxes.py
python3 checks/check_green.py

(cd "$project" && lake env bash "$archive_dir/checks/check_lean.sh")
python3 port/replay_identity.py "$project/src" "$project/.lake/packages/mathlib"

pdflatex -interaction=nonstopmode -halt-on-error report.tex
pdflatex -interaction=nonstopmode -halt-on-error report.tex
```

The three finite checkers require Python 3.10+ and its standard library. The matrix checker traverses 66,067 endomorphisms and their stable-subspace lattices. The degree checker includes degree lists as formal inputs, including lists unavailable as squarefree labels over the specified field. The source-line audit checks the Git blob IDs before counting the Green modules. Its caller search is textual.

The six standalone modules were compiled and replayed with Lean's kernel checker. The seventh file was elaborated by replaying the identity adapter against the pinned definitions. It can also be tried directly in an already built project with `lake env lean /absolute/path/to/port/GreenIdentityPort.lean`. The report proves the full mathematical replacements on paper. Integration into ProveIt, a rebuild of Main and measurement of the net line savings remain open.

## Attribution

The ProveIt source credits the original proof to Levent Alpöge with Claude. The degree formula, Gaussian binomial identity, and submodule Möbius formula have classical antecedents. The proposed contribution is a shorter derivation and implementation route for the named consumers of this proof. Citations and links to pinned definitions are in the report.
