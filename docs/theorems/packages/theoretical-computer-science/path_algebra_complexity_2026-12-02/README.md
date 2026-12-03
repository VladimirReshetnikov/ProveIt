# Sharp complexity of acyclic path algebras

Start with `paper.pdf` (9 pages). The companion `paper.tex` is complete,
standalone LaTeX. This research note derives an optimal worst-case
arithmetic exponent for ordinary and matrix-valued path algebras of
finite acyclic quivers, accepting the ProveIt catalogue's results as
stipulated.

## Main theorem

For every fixed field F, write omega for its square matrix multiplication
exponent, D for the number of scalar path coefficients, and H for the
maximum sum of vertex weights along a directed path (including trivial
paths). For every fixed epsilon > 0:

- All quivers: multiplication in
  O(D H^(omega-2+epsilon) (1+log D)(1+log H)) arithmetic operations.
- Every feasible integer D,H (D >= H(H+1)/2): a scalar-valued quiver with
  exactly those parameters requires Omega(D H^(omega-2)) operations.
- Inversion has the same worst-case exponent on the regular domain
  specified in the paper. Unitriangular inversion matches for H >= 3.
- A single trilinear scalar test, all its first derivatives, and a
  Hessian-vector product have the same worst-case exponent.

Under the catalogued omega=9/4, the sharp exponent is 1+alpha/4 for
H=Theta(D^alpha), 0<=alpha<=1/2. The general theorem in terms of omega is
independent of the numerical catalogue claim. The lower bound is
worst-case, not a per-graph bound; the algorithm is per-instance.

## Files and reproduction

- `paper.pdf`, `paper.tex`: complete written proof and references.
- `verify.py`: exact reference compiler, naive independent product,
  cut-partition and ledger checks, inversion and lower-bound embeddings.
- `verification/report.json`: executed deterministic test report.
- `SOURCES.md`: pinned GitHub provenance and novelty screen.
- `Makefile`: reproduction commands.
- `SHA256SUMS`: hashes of all other archive files.

Run `sha256sum -c SHA256SUMS` to check the original payload. Run
`python3 verify.py` (Python 3.8+ standard library only) to reproduce the
checks. Run `make pdf` with pdfLaTeX, AMS, Latin Modern, geometry,
microtype, booktabs, xcolor and hyperref to rebuild the paper. The PDF
metadata may differ across builds.

The reference code tests 298 weighted-quiver cases, 1,192 products,
1,192 two-sided inverse checks, and 36 direct-sum embeddings. It uses
ordinary small matrix products; it does not implement an asymptotically
fast matrix multiplication backend or prove the upstream exponent.
The proofs are mathematical, not machine-formalized. No peer review or
worldwide novelty certification is claimed. No bit-complexity or
floating-point stability lower bound is implied. The source repository
was not modified.
