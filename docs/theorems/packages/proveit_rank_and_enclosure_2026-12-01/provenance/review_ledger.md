# Proof and validation ledger

## Scope

The deliverable consists of complete human-readable proofs and exact finite
supporting calculations. Repository statements are accepted as requested.
No upstream proof audit, numerical elliptic-curve construction, or Lean
formalization is claimed.

## Arithmetic paper

| Item | Mathematical review | Computational evidence |
|---|---|---|
| Exact total-rank spectrum | Two independent derivations using quadratic pair elimination, radical constraints, and a three-variable residual polynomial | Exhaustive coefficient enumeration through dimension 6; randomized arbitrary linear forms |
| Fixed base-rank endpoints | Translation preserves the cubic class and weight; constant patterns force the sole possible endpoint | 584 prescribed-base-value witness checks |
| Five subfield ranks | A fixed pattern has at most five Walsh values; hyperplane weight is `R/2-W(a)/4` | Exact sharp example, all fifteen degree-eight subfields; higher-dimensional padding |
| Histogram algorithm | Orthogonality gives moments; at most nine controlling linear forms reduce moment sums to quadratic sums; a Vandermonde system gives multiplicities | Exhaustive and random independent Walsh comparisons; all structural types; dimension 64 examples |
| Dyadic completion | Local squareclass image dimension at most two forces a quadratic sign pattern; contradicts the detecting total-rank bias | Rank-416 coefficient certificate illustrates the bias; no numerical local-field computation claimed |
| Tower laws | The finite local image stabilizes; finitely many defects give a fixed additive constant; iterative positive-density construction realizes all slopes | An existence proof, not a finite-computation claim |

Classical Boolean normal forms were identified during the novelty review
and are credited explicitly. Their spectrum is not advertised as a new
coding-theory theorem.

## Geometric paper

| Item | Mathematical review | Computational evidence |
|---|---|---|
| Fourier tail bound | Averaged translation differences give a uniformly positive multiplier above the frequency cutoff | The argument is analytic, not inferred from tests |
| Weighted Dini sufficiency | Cauchy–Schwarz on frequency shells, then again on dyadic blocks of shell indices | Exact exponent and critical-dimension accounting |
| Matching sequence | Telescoping square-energy allocation; a nonnegative summation argument forces the exact mass scale | Six finite tail and increment diagnostics |
| Arbitrary critical even dimension | Shell cardinality and derivative energy cancel at `d=2m`; all lower derivatives converge uniformly | Boundary matching through order 10; isotropy in dimensions 2,4,6 |
| Null intersections | Orthogonal support-function test bounds every positive-measure subset, independently of ellipsoid centre and orientation | The universal assertion is proved, not numerically certified |
| Exact flatness | Signed/permutation shell symmetry makes the derivative Gram matrix scalar; an explicit rescaling makes it the identity | Exact rational finite-shell Gram matrices |
| Quantitative critical blowup | Uniform doubling for `1/2<alpha<=1` and an explicit integral evaluation | Algebraic and analytic proof |

The main geometric proof was reviewed independently by two additional
mathematical work streams. No unresolved mathematical defect was found in
those reviews. This is internal review, not independent publication or
proof-assistant certification.

## Document checks

Both PDFs were compiled with pdfLaTeX, cross-references resolved, and all
pages rendered for visual inspection. The final LaTeX logs have no overfull
boxes, unresolved references, or compilation errors. Final file integrity
is recorded in the archive checksum manifest.
