# Restricted transversal decompositions of identity tensors

Research note (December 1, 2026). All claims imported from the specified OpenAI preprint are assumed correct, as requested. The new results have human-readable proofs, not Lean verification or a priority certification.

## Principal results

- Three equal wires: exact common rank exponents 3, sqrt(5), 2, sqrt(3) for one, two, three and four permitted transversal cuts, respectively, over every field, including geometric border decompositions.
- Weights (a,b,b), 0 < a <= b: with one cut forbidden the exact exponent is (a + sqrt(a^2+8b^2))/2.
- Complete unequal-budget characterization for any two distinct transversal cuts; two exact regions of the unequal-budget problem for three cuts with weights (a,b,b). The interval a < r < 2a remains unresolved.
- Finite-size Euclidean/semidefinite lower-bound certificates for arbitrary permitted cut families. Sufficiency for arbitrary families is not established.
- Root-sum-square fusion law for restricted families with matching Gram certificates. For k triples, each with one forbidden cut, the exact exponent is 2 sqrt(k) with 6^k/2 allowed cuts out of 8^k/2 (k fixed while wire dimensions grow).

## Reproduction

`paper.pdf` is the compiled 10-page manuscript. `paper.tex` is its standalone source. To repeat the finite algebraic tests, use Python 3:

```sh
python3 code/verify.py
```

To recompile using a standard TeX Live installation (AMS, Latin Modern, microtype, hyperref, booktabs):

```sh
make pdf
```

To verify file integrity before editing or rerunning the build:

```sh
sha256sum -c SHA256SUMS.txt
```

The tests check exact rational Gram and energy identities, finite rank transfer over prime fields, the two-cut obstruction, and exact cut counts. They do not prove the imported Euclidean-price or shifted-crossing results, or replace the manuscript's proofs. No asymptotic decomposition arrays or Lean proofs are claimed to be generated. See `provenance/sources.md` for the precise source boundary and prior-work comparison.
