# A sharp power law for clique extension

Research note — December 2, 2026. Start with `paper.pdf`.

## Main theorem

Assuming the exact formal rectangular matrix multiplication exponent stated in the supplied ProveIt web catalog, let e_h(k) be the optimized cost exponent of Algorithm 1 of Dalirrooyfard, Mathialagan, Vassilevska Williams and Xu (STOC 2024), for detecting a k-clique from the complete list of (k-h)-cliques. Put p = log(9/5)/log(3/2) = 1.44966028678679.... Then

* e_h(k) >= 1 + 1/((k/h)^p - 1) for every k > h >= 1;
* e_h(k)-1 = Theta((h/k)^p) with absolute constants for k >= 2h;
* exactly e_h(h(3/2)^j) = 1 + 1/((9/5)^j - 1) for j >= 1 and 2^j dividing h.

The proof introduces a sharp nonlinear simplex inequality for the rectangular exponent function, normalizes the recurrence using F = e/(e-1), and handles both small and large groups in one induction. The new lower bound is on the formal cost ledger of the existing three-way algorithm, NOT all possible algorithms for clique detection. The upper bound gives fixed-parameter deterministic word-RAM algorithms with arbitrary exponent slack; no claim of uniformity of constants as k grows is made.

Separate weighted K4 and K5 counting applications give exponents 1.593827736799... and 2.001555801887..., including all edge derivatives and Hessian-vector products. The sparse clique grouping itself is prior work; the decimal improvements are substitutions of the accepted rectangular law, with the weighted arithmetic reduction and derivative implementation detailed here.

## Files

- `paper.tex`, `paper.pdf`: full mathematical manuscript, proofs, scope, bit-cost accounting, references, and further questions.
- `verify.py`: standard-library reference implementation for optimizing the recurrence, exact balanced lattice checks, numerical analytic regression checks, exact signed weighted graph contractions and reverse/dual differentiation. Uses naive contraction instead of the assumed fast algorithm.
- `verification.txt`: recorded output from running the finite checks.
- `SOURCES.md`: repository provenance, exact dependencies, and prior-art comparison.
- `Makefile`, `SHA256SUMS`: build instructions and checksums.

## Reproduce

Requires Python 3.8+ and standard pdfLaTeX packages (AMS, Latin Modern, geometry, microtype, hyperref, booktabs, enumitem). No internet access is needed for building or running tests.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

The tests are not proofs of the asymptotic theorem, not performance benchmarks, and not independent checks of the imported matrix multiplication theorem. The new analytic inequality and recurrence theorem have complete human-readable proofs; neither is newly Lean-formalized. The targeted repository and literature inspection does not establish worldwide priority. No repository was modified.
