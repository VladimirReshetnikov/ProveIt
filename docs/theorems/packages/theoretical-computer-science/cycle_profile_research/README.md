# Exact cycle profiles of dense matrices with sparse block corrections

Research note, December 2, 2026. The main deliverable is `paper.pdf` (13 pages), with the complete editable LaTeX source in `paper.tex`.

For A=S+UV^T with supplied width r, the paper computes all coefficients of the cycle-weighted permanent. The exponential parameter is b, the largest cycle rank of a biconnected block of the off-diagonal support of S, rather than the sum of these ranks. With d=max(1,r), D(n,k)=binomial(n+k,k), and f(b)=b/sqrt(log2(b+2)), the results include:

* Full profile, unconditional: poly(L) D(n,d^2)^O(1) 2^O(b log(d+1)).
* Full profile, accepting the catalog's uniform clique-contraction theorem: poly(L) D(n,d^2)^O(1) 2^[b+O(f(b) log(d+1))].
* Positive integer fugacity q<=n, accepting the same theorem: poly(L) D(n,qr)^O(1) 2^O(f(b) log(q+1)).
* A full-profile palette tradeoff using a certified upper bound on the number of vertex-disjoint long sparse cycles per connected component.
* All cycle-resolved edge weights with the full-profile asymptotic bounds.

Consequences include unconditional polynomial bit time for fixed-width decompositions with cactus corrections; conditional 2^(n/2+o(n)) poly(L) full-profile time for subcubic corrections and fixed width; and conditional subexponential fixed-positive-fugacity evaluation for r=o(n), b=O(n), and polynomial input length.

## Contents

- `paper.tex`, `paper.pdf`: proofs, assumptions, complexity estimates, examples, limitations, citations, further research questions.
- `verify.py`: independent exact Python reference checks, standard library only.
- `verification.txt`: actual output of the reference checks (772 comparisons plus the illustrative example).
- `SOURCES.md`: provenance, pinned repository paths, and literature context.
- `PROOF_REVIEW.md`: author-side proof and scope checklist; not independent peer review.
- `Makefile`: reproduction instructions.
- `SHA256SUMS`: integrity checks for the other archive files.

## Reproduce

From this directory:

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

The PDF build requires a standard TeX Live installation with pdfLaTeX, Latin Modern, AMS packages, geometry, microtype, mathtools, booktabs, enumitem, xcolor, xurl and hyperref. No network access is needed for the tests or build. The reference enumerates local configurations rather than implementing the accepted subexponential backend; it is not a runtime benchmark. The new results are mathematical derivations, not newly machine-checked Lean theorems. Global novelty and optimality are not certified. No repository files were modified.
