# Sharp logarithmic amortization for heterogeneous matrix multiplication batches

Research note, December 2, 2026. The results are conditional on the exact asymptotic sum formula imported from the supplied ProveIt theorem catalog. The proofs of the new bounds are self-contained relative to that assumption.

## Main results

* For at most m matrix multiplication tensors with individual log asymptotic rank bounded by L, the maximum possible ratio of the sum of their individual asymptotic ranks to their joint asymptotic rank is Theta(min(m, 1+L)). In terms of maximum matrix dimension N this is Theta(min(m, 1+log N)).
* A concrete family of Theta(L) distinct integer matrix shapes, all with individual asymptotic rank comparable to exp(L), has joint asymptotic rank Theta(exp(L)).
* A universal set of O(1+L/epsilon) price tests estimates the asymptotic rank of every such batch within a factor exp(epsilon). Any universal fixed set needs Omega(L/epsilon) points for L>384 and 5 exp(-L/4) <= epsilon <= 1.
* Deterministic FPTAS in the succinct integer-dimension input model, including binary multiplicities. This estimates the invariant, not a matrix multiplication circuit.

## Files

| File | Purpose |
|---|---|
| `paper.tex`, `paper.pdf` | Nine-page proof, definitions, complexity model, limitations, further questions and references |
| `estimate.py` | Reference implementation of the universal net using rational prices and Decimal interval enclosures; returns a conditional certified interval for the logarithm of the rank |
| `verify.py`, `verification.txt` | Executable regression checks and actual recorded output |
| `packing_examples.csv` | Numerical illustrations for continuous unrounded packed shapes; sampled maxima are not certified optima |
| `example_estimate.json` | Actual result of running the estimator on its default example |
| `SOURCES.md` | Imported result, provenance and limited novelty check |
| `Makefile`, `SHA256SUMS` | Rebuild and integrity information |

## Reproduction

Python 3.10+ standard library and pdfLaTeX with standard AMS, microtype, xcolor, hyperref, enumitem, geometry packages.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
python3 estimate.py
python3 estimate.py --blocks '[[2,2,2],[4,2,4,3]]' --delta 1/2
make pdf
```

A block is `[A,B,C]` or `[A,B,C,multiplicity]`, with positive integer entries. `estimate.py` uses the documented correctly rounded Decimal `ln` and `exp`, encloses each with adjacent representable numbers, and uses directed rounding for interval sums. The interval width is checked before returning. This certifies the numerical evaluation conditional on the imported rank formula and the proved net theorem; it is not a formal proof of either. Very small requested tolerances can be expensive because the number of grid points grows as 1/delta. The verification code uses exact fractions for the algebraic identities and grid tests, and explicitly labeled floating-point comparisons for example calculations.

## Status

The mathematical results have not been independently peer reviewed or Lean-formalized. The assumption was accepted as instructed, not independently proved. The external search and repository inspection did not establish worldwide priority. These are results about asymptotic bilinear rank and its approximation, not an explicit finite-size algorithm for multiplying matrices with a logarithmic speedup. No changes were made to the GitHub repository.
