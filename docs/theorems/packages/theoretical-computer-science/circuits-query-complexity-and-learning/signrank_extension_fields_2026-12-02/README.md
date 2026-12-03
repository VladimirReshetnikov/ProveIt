# Closing the sign-rank exponent gap over finite extension fields

Research note prepared for the ProveIt theorem collection, December 2, 2026.

## Main result

Write `S_(d,q)` for the point–hyperplane incidence sign matrix of PG(d,q),
`T_(d,q)` for affine incidence, and `q=p^e`. For even dimension `d=2k`,
put `G=(q^k-1)/(q-1)+1`. Define `nu_p(e)` as the minimum of
`sum_f p^deg(f)` over finite sets of distinct monic irreducibles over F_p
whose degrees sum to at least `e`.

The paper proves the uniform bounds

```
q^(k-1/2) <= sr(T_(2k,q)) <= sr(S_(2k,q))
          <= (1+2 nu_p(e)) * (G*(p^floor(e/2)+p^floor((e-1)/2))-1).
```

For fixed `p`, `nu_p(e)=Theta_p(e^2/log(e+1))`. Thus the earlier local
upper exponent `k-1/8+o(1)` becomes `k-1/2+o(1)`, matching the classical
lower exponent. The conclusion holds uniformly whenever `e -> infinity`,
even if `p` and `k` vary. For projective planes this gives `N^(1/4+o(1))`
where `N=q^2+q+1` is the number of points.

A separate small-height construction for quadratic extensions gives
`O(q^(k-1/2)*sqrt(abs(a)))` for any signed integer quadratic nonresidue
`a` modulo `p`. This is constant-factor sharp for `p = 3 mod 4` (take
`a=-1`) and gives an `O(log p)` overhead for all odd primes under the
catalogued Dirichlet GRH (AX-1 specialized to Q).

The primary polynomial-remainder bound does not assume GRH. The new
proof uses classical finite-field arithmetic, the block-localization
argument (reproved in the paper), and the classical spectral lower bound.
It does not prove a constant-factor upper bound in every extension field.

## Files

- `paper.tex`: standalone LaTeX research paper, complete proofs and references.
- `paper.pdf`: compiled eight-page research paper.
- `verify.py`: standard-library Python exact-arithmetic regression suite.
- `verification.json`: recorded successful test results, with parameters and counts.
- `source_manifest.json`: source URLs, blob identifiers, and dependency roles.
- `Makefile`: rebuild and rerun checks.
- `SHA256SUMS`: checksums of the deliverables.

## Reproduction

```sh
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Or `make all`. The verification script enumerates auxiliary moduli,
computes exact optimum costs for small instances by bounded knapsack,
checks polynomial zero tests and explicit local integer witnesses, and
builds and checks complete global integer sign factorizations for eight
small projective incidence matrices. It also checks scalar signed-height
penalties for several prime fields. It requires no external Python packages.
The output is not an independent proof of the asymptotic theorem and does
not compute minimum sign-rank. For very small matrices the constructive
factor dimension can exceed the trivial matrix-order upper bound.

## Provenance and scope

The local theorem directory and its `web` subdirectory were inspected
through the GitHub connector. The selected source is the package
`projective_signrank_2026-12-02`, particularly its Theorem `thm:extension`
and Lemma/Theorem `thm:glue`. The upstream block theorem is also recorded
as entry C07 in the Hexagon complexity catalog. The separate AX-1 input
is used only for the quadratic GRH corollary.

The main theorem and the other derivations have been checked by a written
proof and exact small-instance regressions, not by Lean or independent
peer review. The external literature search was targeted, not an exhaustive
novelty determination. No changes were made to the GitHub repository.
