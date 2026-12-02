# Sharp common-core stability

This archive proves a sharp answer to the question “Stability of sharp equality, not merely directness” in ProveIt's sharp-incidence-stability manuscript, pinned to commit `b7d97c7142f09a3501704515d62473386c9e8f84`.

## Read

`sharp_common_core.pdf` is the complete mathematical report; `sharp_common_core.tex` is its source. The proof is self-contained finite-dimensional linear algebra over an arbitrary field. Its main step constructs quotient flags that do not create a spurious common intersection.

For edge-indexed subspaces, write `C = intersection H_e`, `c = dim C`, `R = sum dim H_e - dim(sum H_e)`, and `Delta = sum_v dim(sum_{e incident v} H_e) - a dim(sum H_e)`. If the uniform hypergraph is strictly balanced, with full density `mu` and largest proper-support density `mu_*`, the exact minimum total number of dimensions that must be deleted to obtain a shared-core-plus-independent-private arrangement is

`D = R - (m-1)c <= [mu_* / (mu-mu_*)] (mu Delta - R)`.

The coefficient is optimal over every field, including for equal-dimensional nonzero spaces and with an arbitrarily large common core. The construction retains the entire original common core and the entire collective span. A more general sharp inequality, not requiring balance, and a fractional-partition version are also proved.

## Reproduce

Python 3.10 or later, standard library only:

```sh
python3 code/verify.py
```

This performs exact finite-field checks, exhaustive small arrangements, sharpness checks, the 13-vertex source-graph certificate, and weighted-partition checks. It writes results to `data/`. These checks support the proofs; they are not a theorem-prover verification of the universal statements.

To compile the report with a normal TeX Live installation:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error sharp_common_core.tex
```

## Contents and status

- Full proof, optimality examples, constructive repair, and linear-information interpretation.
- Exact verification code and recorded outputs.
- Source provenance and a formalization plan.
- Separate mathematical review notes.

The contribution is new relative to the inspected repository manuscript and resolves its stated question. The literature comparison is targeted, not a certification of historical priority. This package contains no completed Lean proof and does not claim a new proof or audit of RH, GRH, or Sidorenko's conjecture. No repository changes are made by the archive.

Prepared for Vladimir Reshetnikov, November 28, 2026.
