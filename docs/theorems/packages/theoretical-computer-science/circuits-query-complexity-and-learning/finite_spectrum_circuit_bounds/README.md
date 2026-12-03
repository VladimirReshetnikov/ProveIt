# Superlinear lower bounds for finite-spectrum counting and quantum circuits

Research note, 1 December 2026.

## Main contribution

Assuming the clause-sensitive exact counting theorem AF-E01 from the ProveIt web catalog, a single language in E^NP requires `r (s+1) = Omega(n sqrt(log n))` infinitely often in the signed-counting circuit model, where `s` is the number of binary gates and `r` is the number of distinct attained integer gaps. An arbitrary Boolean decoder of the gap is permitted. The same conclusion holds for any fixed finite algebraic quantum gate set using acceptance probabilities as readouts, conditional also on the catalogued exact probability-coordinate simulation. A stronger polynomial-decoder formulation uses `(d+1)(s+1)`, where `d` is the decoder degree and the pointwise error is at most `2^-n`. It assumes polynomial-bit coefficients and normalized witness inputs for the signed model.

Consequences include unambiguous nondeterministic, bounded-ambiguity, exact signed-gap, finite-spectrum probabilistic, and restricted postselected quantum circuits. The lower bounds are infinitely often and for a language in E^NP, not necessarily NP or P. They do not establish unrestricted constant-error quantum or nondeterministic circuit lower bounds.

## Files

- `paper.tex`: complete mathematical manuscript, including the source premises, new proofs, bit-complexity bounds, and research directions.
- `paper.pdf`: compiled manuscript (12 pages).
- `verify_examples.py`: self-contained standard-library Python checks of the signed moment construction using ordinary CNF counts, exact interpolation, energy tests, and a shared-index quantum moment example.
- `verification.txt`: recorded output of the executed checks.
- `sources.md`: source provenance and scope of the catalog/literature search.

## Reproduction

From this directory, run:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify_examples.py
```

The tests are finite exact-arithmetic checks, not a formal verification of the theorem and not a reproduction of the imported subexponential model-counting algorithm. They use a small DPLL counter solely as a reference implementation. No Lean proof or independent review is claimed. The specific lower-bound statements are research candidates; a targeted search did not locate them, but priority is not established.
