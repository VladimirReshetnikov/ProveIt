# A sharp treewidth law for exact Laplacian computation

Research note, December 2, 2026. Begin with `paper.pdf`.

## Main result

Accepting the ProveIt-catalogued exact matrix multiplication exponent 9/4 and the direct-sum asymptotic rank formula, the worst-case exact arithmetic complexity of weighted spanning-tree and rooted-forest partition functions on n vertices and treewidth at most k is

    lower: Omega(n k^(5/4))
    upper: O_epsilon(n k^(5/4+epsilon) (1+log n)^(9/4+epsilon)).

For pathwidth k the upper bound has no depth-log factor. The exponent for k = Theta(n^alpha) is 1+5 alpha/4. The same law holds for traces of fixed positive inverse powers, full diagonal vectors, and full edge resistance vectors. Forest root probabilities and expected root count, and both tree and forest edge probability vectors, are corollaries (tree edge probabilities are trivial on trees, so their law requires k>=2).

The hard connected topology is a chain of cliques linked at anchors. Pair-antisymmetric perturbations embed independent matrix products while all edge weights remain positive near one. The proof is for straight-line rational arithmetic circuits defined at the all-ones input, with known topology/decomposition. The shifted hard matrices can be uniformly conditioned arbitrarily close to identity. This is not a per-graph bound or a bit-complexity, approximation, or fixed-degree result.

## Files

- `paper.tex`, `paper.pdf`: complete proof and research questions.
- `verify.py`, `verification.txt`: executed exact-rational finite regression suite (227 checks).
- `SOURCES.md`: assumptions, source URLs and retrieved blob identities, predecessor comparison, novelty limits.
- `Makefile`: reproduce the paper and tests.
- `SHA256SUMS`: final payload hashes (excluding the checksum file itself).

## Reproduce

Python 3.8+ standard library and a TeX distribution providing pdfLaTeX and the packages imported in `paper.tex` suffice. No network access is needed to build.

```sh
sha256sum -c SHA256SUMS
make verify
make pdf
```

The verifier uses exact Gaussian elimination, small graph enumeration, truncated polynomial series and ordinary multiplication. It is not an implementation of the assumed fast matrix multiplication circuits and cannot establish their asymptotic performance or the imported rank lower bound. The new deductions are written mathematical proofs, not machine-formalized results. The source screen was selective; worldwide priority and independent peer review are unverified. No repository changes were made.
