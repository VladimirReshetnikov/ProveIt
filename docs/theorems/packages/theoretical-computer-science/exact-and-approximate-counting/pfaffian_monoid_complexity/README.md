# Exact global constraints in Pfaffian networks

Research note, December 2, 2026. Start with `paper.pdf` (10 pages).

## Main theorem

Assuming the explicit characteristic-zero hitting sets in ProveIt's `pit-from-permanent-hardness` package, networks of rational principal-skew-minor constraints with at most two occurrences per Boolean variable and a finite commutative monoid label constraint admit uniform deterministic feasibility, witness search, attainable-state computation, state-dependent optimization, and enumeration with worst-case delay in

    exp exp(O(sqrt(log(L+q)) log log(L+q)))

bit operations, where L is local input bit length and q is the monoid order. The weaker imported hitting-set theorem gives exp exp(O((log(L+q))^(3/4))). Both are 2^(L^o(1)) for polynomially many states. The stronger rate still gives 2^(L^o(1)) for log(q+1) = o((log L)^2/(log log L)^2), including a growing polylogarithmic number of polynomially bounded exact budgets.

The proof constructs one skew matrix over the monoid algebra with a path switch for each variable. A coefficient identity preserves the support of feasible assignments while respecting true Pfaffian cancellations. A trace-Newton recurrence computes all monoid coefficients with polynomial bit overhead and no division by a ring element. The same construction handles twisted and projected linear delta-matroids, linear matroid-constrained graph factors, exact matching with multiple budgets, and two-matroid common bases. Separate unconditional reductions show NP-completeness for three occurrences, and for an ordered product in a fixed noncommutative monoid even with one local occurrence per bit.

## Contents

- `paper.tex`, `paper.pdf`: full proofs, quantitative bounds, applications, limitations, literature and further research questions.
- `verify.py`: executable standard-library Python reference compiler, exact recursive Pfaffian expansion, independent brute-force oracle, ring-safe Newton recurrence, and prefix enumeration with a supplied set of evaluation points.
- `verification.txt`: recorded results of 160 support/coefficient checks, 80 exact ring evaluations, a cancellation test, exact-budget enumeration, and a fixed transition monoid test.
- `SOURCES.md`: source paths, snapshot identifiers and provenance.
- `Makefile`, `SHA256SUMS`: reproduction and integrity checks.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

Requires Python 3.8+ and pdfLaTeX with AMS, Latin Modern, microtype, geometry and hyperref packages. The verification program uses a tiny complete Boolean grid for enumeration, not the imported asymptotic generator. It does not establish the asymptotic bound empirically. The paper provides a proof conditional on the specified hitting-set theorem; the boundary reductions do not require it. The derivation has not been formalized in Lean or refereed. The literature and catalog overlap search was targeted; worldwide novelty is not certified. No repository files were changed.
