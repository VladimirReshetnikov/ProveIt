# One principal-angle statistic retains matrix multiplication complexity

Research package — December 3, 2026. Start with `paper.pdf` (10 pages).

## Result

For real orthonormal frames U (N x r), V (N x s), with r <= s and m=N-r-s >= 1, let C=U^T V and G=CC^T. For each fixed nonconstant rational f regular on [0,1], the exact cost of tr f(G) on every nonempty relatively open set of frames is at least a constant (depending only on scalar gate arity) times the asymptotic rank of the r x m by m x s matrix multiplication tensor. This finite-shape reduction does not depend on the numerical catalog exponent.

Assuming the catalogued exact rectangular exponent and its asymptotic-rank form, if m=Theta(N), r=Theta(N^alpha), s=Theta(N^beta), 0<=alpha<=beta<=1, the sharp arithmetic exponent is

    E(alpha,beta) = 1+beta+max(0,(1+beta)*alpha-beta)^2/(4*alpha*beta)

for alpha>0, and E(0,beta)=1+beta. At equal ranks N^rho the exponent is 1+rho+rho^2/4. At constant-fraction ranks it is 9/4. Lower bounds include bounded-arity C^3 primitives and comparisons, not just rational arithmetic; upper bounds have arbitrary fixed positive exponent slack.

The manuscript also gives a general analytic Hessian transfer, extends lower bounds to all nonconstant analytic spectral sums on (0,1), including the exceptional square-root function, proves exact laws for principal-angle volume determinants, and gives a randomized relative approximation for fixed positive moments without forming the cross Gram matrix.

## Contents

- `paper.tex`, `paper.pdf`: full mathematical derivation, theorem statements, proofs and references.
- `verify.py`, `verification.txt`: exact symbolic/rational finite checks (2,071 passes), with fixed seed; not performance benchmarks.
- `SOURCES.md`: provenance, imported assumptions, inspected catalog material and comparison scope.
- `PROOF_AUDIT.md`: proof-critical issues and model limitations.
- `requirements.txt`, `Makefile`, `SHA256SUMS`: reproducibility and integrity.

## Reproduction

```
sha256sum -c SHA256SUMS
python -m pip install -r requirements.txt
make check
make pdf
```

Requires Python 3.10+ with SymPy 1.14.0 and a standard TeX distribution with AMS, Latin Modern, microtype, geometry, booktabs, xcolor, hyperref and fancyhdr. No network is needed after dependencies are available. Check original hashes before rebuilding, since PDF metadata may change.

## Status

The user-requested upstream claims are adopted as premises. The new proof is not machine-formalized or independently peer-reviewed. Targeted comparison found no matching result in the inspected catalog, but worldwide publication priority is not established. No changes were made to the GitHub repository. The exact complexity model is nonuniform real scalar arithmetic/smooth computation, not bit complexity or floating-point numerical stability. The theorem concerns input frames, not explicit dense projection matrices or arbitrary subspace encodings.
