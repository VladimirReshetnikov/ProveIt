# One Gaussian Orthant Retains Permanent Complexity

Research note, 2 December 2026. Designed as a candidate contribution to the ProveIt theorem collection, without modifying the repository.

## Main results

- Assuming the catalogued AF-V05 real-permanent lower bound, evaluation of a single centered Gaussian orthant probability in dimension d needs `d^{Omega((log d)^(1/3))}` gates in the specified fixed-arity scalar smooth-circuit model, even on arbitrarily small neighborhoods of independence with all off-diagonal correlations positive and comparable within a factor of two. The regularity order is floor(d/2). Only O(d^2) fixed equicorrelation bases are needed.
- The result transfers to normalized solid angles of nearly orthogonal simplicial cones, including inputs given by facet normals or generating rays. On the shrinking covariance promise ||C-I|| <= 1/d^2, the independence probability is nevertheless a deterministic 1+O(1/d) relative approximation.
- Without AF-V05, a single polynomial-bit evaluation of one shifted Gaussian orthant is #P-hard. The proof explicitly encodes a binary permanent into a rational covariance with positive, nearly equal cross-block correlations and a common integer threshold, using polynomial-bit rational decoding. This theorem does not establish bit-hardness under the centered promise.

## Contents

- `paper.tex`, `paper.pdf`: complete proof manuscript, 9 pages.
- `code/verify.py`: finite exact combinatorial and rational-decoder regression tests; optional numerical common-factor illustration.
- `verification/checks.json`: results of the executed tests.
- `verification/proof_audit.md`: scope and mathematical audit.
- `verification/sources.md`: retrieved catalog paths, Git blob identifiers, and literature search scope.
- `verification/build-pass*.txt`: PDF build logs.
- `SHA256SUMS`: artifact integrity manifest.

## Reproduce

```sh
python3 code/verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The exact checks use only the standard library. The optional numeric illustration uses NumPy/SciPy. The proofs are mathematical, not Lean-formalized. The finite tests do not validate the general analytic arguments, the assumed lower bound, or priority. The PDF was built with pdfTeX and all nine pages were rendered and visually inspected. The centered interpolation is nonuniform and no numerical condition number bound is claimed. The bit-hardness decoder was checked with simulated dyadic magnitude scales, not a real high-precision multivariate Gaussian probability oracle.
