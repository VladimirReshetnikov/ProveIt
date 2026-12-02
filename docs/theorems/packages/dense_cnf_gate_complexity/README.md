# Dense-CNF gates do not evade superlinear circuit lower bounds

Research note, 1 December 2026. Conditional on AF-E01 in the ProveIt web theorem catalog, as requested.

## Results

- Exact signed reduction from arbitrary acyclic CNF-test circuits to two ordinary CNF model counts. If the original circuit has n inputs, g gates, and L_k clauses longer than k across the normalized gate descriptions, each compiled CNF has width at most k+1 and at most n+4g+2L_k+4 variables. Short clauses do not consume auxiliary variables.
- Uniform deterministic counting time: polynomial preprocessing plus 2^{O((k+2)^2 V log log(V+4)/sqrt(log(V+4)))}. Conditional counting, exact sampling and equivalence follow.
- A single W in E^NP, a constant c>0, and infinitely many hard lengths N, such that every CNF-test circuit computing W at such a length and every k>=2 obey (k+2)^2(N+g+L_k)>c N sqrt(log N)/log log N.
- Fixed-width dense CNF/DNF gates, growing widths, and near-endpoint threshold gates are corollaries. This is a strengthening of the permitted gate basis, not an improvement to the catalog's numerical binary-basis lower bound.

## Contents

- `paper.tex`, `paper.pdf`: complete mathematical proof, assumptions, complexity ledger, related work, limitations and further questions.
- `reference.py`: signed compiler, exact small-instance DPLL oracle, DIMACS export, threshold gate builders.
- `verify.py`, `verification.txt`: 1,504 finite checks using a fixed seed and independent enumeration where applicable; actual recorded output.
- `example_even.cnf`, `example_odd.cnf`, `example.txt`: example of signed cancellation (30-21=9).
- `SOURCES.md`: source provenance and dependency/novelty audit.
- `Makefile`, `SHA256SUMS`: build and integrity instructions.

## Reproduce

Python 3, standard library only. For the manuscript use pdfLaTeX with the standard packages imported in the source.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

`compile_counts` takes a number of input bits, an acyclic list of gates `(clauses, inverted)`, a designated output, and a cutoff k. Gates are numbered after the inputs, positive/negative literals encode signs, and clauses are iterables of literals. Its return value is `(V, F_even, F_odd, L_k)`. The bundled backend `slow_count` is solely for small cases; the asymptotic bounds require the imported AF-E01 algorithm. The optional `oracle` argument of `signed_count` has signature `(nvars, clauses) -> exact_integer`.

The new proofs are written mathematical arguments; no Lean verification or independent proof of AF-E01 is claimed. A targeted related-work search identified Wu–Wang's existing extended-gate bounds; priority for the dense gate model and adaptive tradeoff is not established. No repository modifications were made.
