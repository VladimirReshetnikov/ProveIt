ASYMPTOTIC COMPLEXITY: TWO RESEARCH PAPERS
Prepared for Vladimir Reshetnikov, December 1, 2026

The papers accept the claimed source results in ProveIt's theorem catalogue
as premises, in accordance with the request. All new reductions and their
complexity consequences are proved in the papers.

START HERE

1. lowrank_gaussian/lowrank_gaussian_complexity.pdf
   Exact arithmetic complexity of low-rank Gaussian normalization.

   Let X be n by r, with r=floor(n^rho), 0<=rho<=1, and Q=I+XX^T.
   The determinant, reciprocal determinant, latent inverse (I+X^T X)^(-1),
   and entire score factor X(I+X^T X)^(-1) have exact exponent

       Phi(rho) = 1 + rho + rho^2/4.

   Writing every entry of Q^(-1) has exact exponent

       Psi(rho) = 2                         for 0<=rho<=1/2,
                  1+rho+1/(4rho)            for 1/2<=rho<=1.

   These are matching upper and lower arithmetic exponents, conditional on
   the imported exact rectangular multiplication theorem. The lower bounds
   persist for Q arbitrarily close to the identity. The key new reduction
   recovers a rectangular product from a quadratic coefficient of a gradient
   of ONE scalar determinant, with constant gate overhead.

   In an explicitly enlarged smooth scalar model with the appropriate
   logarithm/positive-square-root primitives, the actual relative normalizer,
   log-determinant, and single-observation log likelihood also have exact
   exponent Phi. Thus likelihood evaluation is subquadratic for
   rho < 2*sqrt(2)-2, while full inversion is superquadratic for rho > 1/2.

2. witness_index/thin_product_witness_index.pdf
   Complete witnesses below quadratic preprocessing.

   Given N sets on each side over a universe of size D<=N^(1/18), and a
   reporting cap K, deterministic preprocessing takes

       soft-O(K N^2 / D^0.063).

   An adaptive query whose intersection has s<=K elements reports ALL of
   them in soft-O((s+1)D^0.437) time. An overflowing query returns its exact
   count and an explicit OVERFLOW result. At D=floor(N^(1/18)) and
   K=polylog(N), preprocessing plus all witness lists for at most
   N^2/sqrt(D) cap-respecting queries takes soft-O(N^1.9965) time.

   The same index supports changes to numerical weights within a fixed
   support envelope, without rebuilding. Word-sized updates take O(1) time;
   queries can aggregate over any semiring with commutative addition.

CONTENTS

Each paper directory includes its complete LaTeX source (paper.tex), compiled
PDF, source provenance, and runnable reference code. The low-rank paper also
includes a vector figure, PNG, and exact exponent table. Recorded verification
outputs are JSON files. SHA256SUMS lists the archive's payload checksums.

SOURCE SNAPSHOT

Repository: https://github.com/VladimirReshetnikov/ProveIt
Commit: 56e6db45775ae9f89aa70c3a2a6f68da11a805c8
Catalogue inspected: docs/theorems, including docs/theorems/web.
Main imported inputs: exact rectangular multiplication (OpenAI family 379),
thin matrix-product entry queries (Anthropic AF-F12 / AF-F14).
Classical tools include reverse differentiation and universal peeling.
The papers and sources.json files distinguish all these inputs from the
new arguments. Reconstruction and automatic differentiation are credited
as classical techniques.

REPRODUCIBILITY

To rerun both exact reference suites using only the Python standard library:

    python3 rebuild.py --skip-pdf

To also rebuild both PDFs with a standard pdflatex installation:

    python3 rebuild.py

To regenerate the plot too (requires numpy and matplotlib):

    python3 rebuild.py --plots

The verification programs deliberately use ordinary small-instance matrix
operations and a slow reference scalar-product oracle. They do not implement
or benchmark the imported fast matrix-multiplication families, the thin
entry oracle, or Indyk's asymptotically efficient selector construction.

STATUS AND SCOPE

The results are human-readable mathematical proofs with exact finite checks,
not newly machine-checked Lean developments. "Exact exponent a" means an
upper bound O_epsilon(n^(a+epsilon)) for every epsilon>0 and impossibility of
an O(n^(a-epsilon)) family in the specified arithmetic model. It does not
assert an attained O(n^a) algorithm.

The Gaussian paper distinguishes exact arithmetic from bit complexity and
approximate numerical computation. Its smooth-gate extension specifies the
larger allowed gate model explicitly. The witness paper keeps the thin
universe, reporting cap, and fixed support envelope visible in its claims.

The claims of novelty are scoped to the derivations and inspected catalogue;
the package does not certify publication priority across all literature.

