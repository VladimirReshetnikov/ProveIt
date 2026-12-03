# The sharp sign-rank exponent of finite projective incidence

Research package, December 2, 2026. Start with `paper.pdf` (9 pages).

## Main results

Let `S(d,q)` be the ±1 point–hyperplane incidence matrix of the finite projective space PG(d,q). For **every prime q** and every d ≥ 1, and also for **every prime power q when d is odd**, the paper proves

    signrank(S(d,q)) = Θ(q^((d-1)/2)),

with absolute constants. The same bound holds for affine incidence. In particular, the sign-rank of the projective plane over a prime field of size p is Θ(sqrt(p)), or Θ(N^(1/4)) for N=p²+p+1. The known classical upper bound is O(p); the matching lower bound is classical. The paper provides the new upper construction and derives the matching unbounded-error private-coin communication exponent.

The main structural theorem extends Amano's rank-one block localization: if an m×n grid has blocks of sign-rank at most r, the maximum possible global sign-rank is exactly r(m+n−1). For block budgets min(a_i,b_j), the exact maximum is the sum, over nonempty levels t, of (#a_i≥t + #b_j≥t − 1). The proof includes a finite shattering gadget and a dimension-removal argument for sharpness.

The paper also gives an upper bound O(min(q^k, e p^3 q^(k−1/8))) for PG(2k,p^e), and a sharp fixed-field asymptotic classification of every nonconstant predicate of a finite-field bilinear form. The even-dimensional nonprime-field case is not resolved at the sharp exponent.

## Files

| File | Contents |
|---|---|
| `paper.tex` | Complete proofs, explicit constants, comparison with prior work, references and limitations |
| `paper.pdf` | Compiled manuscript |
| `verify.py` | Standard-library Python exact arithmetic checks and explicit local/global factor construction |
| `verification.txt` | Actual output of the test run |
| `SOURCES.md` | Repository inspection, source identifiers, and novelty assessment |
| `Makefile` | PDF and test reproduction |
| `SHA256SUMS` | Integrity hashes for all package files other than the hash manifest |

## Reproduce

Use Python 3.10+ and TeX Live (pdfLaTeX, AMS packages, lmodern, geometry, microtype, enumitem, booktabs, xcolor, hyperref and fancyhdr).

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

The checks are exact, not floating-point experiments. They test the 15-term quartic factorization, small projective geometry sign representations, common-incidence identities, the universal shattering gadget, the heterogeneous block construction, nested-budget identities and extension-field coefficient supports. They do not implement a general sign-rank optimizer or independently prove the classical spectral lower bound. No Lean formalization or independent expert review has been performed. The paper is a research derivation, not a verified priority claim. No repository changes were made.
