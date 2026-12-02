# Counting with connectivity gates at the new #SAT scale

Research note dated December 2, 2026. All imported theorem claims are accepted as premises, as requested. The new results are mathematical reductions under those premises; this is not independent verification of the source model counters or an unconditional claim about their correctness.

## Contents

- `paper.tex`: self-contained LaTeX manuscript with statements, proofs, complexity accounting, literature comparisons, limitations, and research questions.
- `paper.pdf`: compiled manuscript.
- `compiler.py`: reference CNF builder for ordinary gates, CNF-predicate gates, parity cuts, signed path markers, signed q-color projection, and sign splitting. Includes a small exact DPLL counter and DIMACS export. Does not implement an imported subexponential counter.
- `verify.py`: finite regression suite using independent graph traversal, exact enumeration and rational arithmetic. The hash tests use dense affine hash maps **only as finite reference distributions**, not as the linear-size implementation needed by the asymptotic proof.
- `verification.txt`: actual run of `verify.py`.
- `sources.md`: source provenance and comparison notes.
- `Makefile`: rebuild manuscript and rerun checks.
- `SHA256SUMS`: checksums of delivered files.

## Reproduction

Python 3.10+ and a standard TeX Live installation with `pdflatex`, `amsmath`, `amsthm`, `booktabs`, `microtype`, `lmodern`, `xcolor`, and `hyperref` are sufficient.

```sh
make verify
make pdf
sha256sum -c SHA256SUMS  # before rebuilding, to verify the delivered bytes
```

The reference compiler is for correctness testing, not a performance benchmark. The imported #SAT algorithms and polynomial-uniform linear-size hash construction are specified and cited, not implemented in this package. No Lean formalization of the new results is supplied. The proofs are conditional on the catalogued premises. Priority beyond the focused source search is unverified.
