UNIVERSAL SQUARE-ROOT COMPLEXITY OF TENSOR TRANSFORMS
Bounded local dimension, robust lower bounds, and a rank-loss phase transition
Prepared December 1, 2026, from the ProveIt theorem collection

MAIN DELIVERABLE

paper.pdf is the complete research paper. paper.tex is its editable LaTeX source.
The paper treats the catalogued ProveIt results as accepted premises, as requested.
Its main input is the binary-zeta transform upper and robust lower bound in the
binary_kernel_complexity package. The new arguments are proved in the paper.

MAIN RESULTS

1. Arbitrary invertible kernels of bounded local size.

   Let T be a tensor product of invertible matrices of sizes between 2 and a
   fixed Q. Let N be its dimension and r the number of nonmonomial factors
   (factors that do more than permute and rescale coordinates). For r >= 1,

      c_Q N sqrt(r) <= C_K(T) <= C_(Q,epsilon) N r^(1/2+epsilon).

   This holds over every field, including characteristic two. The robust lower
   theorem permits batches, cross-instance mixing, uniquely solvable binary
   linear feedback, algebraic border limits, and a small fixed fractional-rank
   correction. The upper bound is an ordinary acyclic circuit over K.

2. Singular factors and surviving rank.

   If every local matrix has no zero column and at least one is singular, let
   H be the rank of T and let r count only the nonmonomial invertible factors.
   Then

      c_Q (N + H sqrt(r)) <= C_K(T)
                         <= C_(Q,epsilon) (N + H r^(1/2+epsilon)).

   This is an exact-computation theorem. A free fractional-rank correction
   would invalidate the N term for low-rank products, so that additional
   robustness is deliberately not claimed for the singular theorem.

3. An explicit phase transition.

   For the binary zeta matrix Z and the all-ones 2-by-2 matrix J, take
   T = Z^(tensor r) tensor J^(tensor m), N = 2^(r+m), and
   m = floor(b log_2 r). The logarithmic exponent of C_K(T)/N is

      max(0, 1/2 - b).

   For b > 1/2 the complexity is Theta(N). At b = 1/2 the proved bound is
   N r^o(1), with an Omega(N) lower bound; an exact linear upper bound at the
   endpoint remains open. Every input still matters: the singular factors
   have no zero columns.

Applications cover powers of fixed nonabelian-group Fourier transforms,
arbitrary bounded Cartesian interpolation grids, product-poset zeta and
Moebius transforms, and fixed nonmonomial invertible coding kernels. A further
theorem gives the mixing-mass parameter for sparse shear products when local
dimensions are allowed to grow.

COMPUTATIONAL MODEL

C_K counts binary linear gates au+bv, with arbitrary fixed field coefficients.
Individual output selection, scalar rescaling, and permutations are free in
this standard weighted-linear model. The stated positive asymptotic orders
also transfer to ordinary exact formal arithmetic circuits, with the output
scaling cost accounted for in the paper. Divisions do not improve the lower
exponent, by differentiation at a valid generic point.

The upper bounds are nonuniform arithmetic circuit-size bounds. This archive
does not claim bit-operation bounds, efficient circuit generation, numerical
stability, bounded-depth circuits, bounded coefficient sizes, practical runtime
improvement, or a Lean-checked proof. The epsilon loss in the upper exponent
is retained throughout.

FILES

  paper.tex                      Complete editable paper.
  paper.pdf                      Compiled paper.
  verify.py                      Exact finite checks; Python standard library only.
  verification_results.json      Recorded output of verify.py.
  plot_phase.py                  Regenerates the analytic phase diagram.
  figures/singular_phase.pdf     Vector figure used by the paper.
  figures/singular_phase.png     Preview of the same figure.
  FORMALIZATION.txt              Explicit formalization roadmap; no placeholder code.
  PROOF_DEPENDENCIES.txt          Accepted inputs and new proof dependencies.
  ../source_manifest.json        Pinned source provenance for the full archive.

Additional review/build metadata may be included by the final archive process.

REPRODUCTION

From this directory, run:

  python3 verify.py
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex

The verification script has no nonstandard Python dependencies. Rebuilding the
figure separately requires the plotting dependencies used by plot_phase.py;
the already supplied PDF figure is sufficient to compile the paper.

RECORDED FINITE VERIFICATION

The exact checks passed for:

  - 702 invertible kernels over small finite fields, including Gaussian
    elimination factorizations;
  - 654 nonmonomial kernels, using multiplication of the actual Laurent-
    polynomial matrices to verify the shear specialization, including
    characteristic two;
  - 3 complete tensor-to-binary-block matrix identities and their exact
    dimension-weighted probability distributions;
  - 15 explicitly constructed inverse feedback systems, including genuine
    cycles, with every recovered equation having at most two sources;
  - 194 singular matrices with no zero columns, checking rank factorizations
    and nonsingular coordinate minors;
  - 15 exact binary-block aggregation cases;
  - 100 exact rank-correction identities with fixed pseudorandom seeds.

These finite checks verify identities and reductions. They do not prove an
asymptotic circuit lower bound by enumeration, validate the upstream spectral
axioms, or implement the imported fast transform. The proof of the asymptotic
claim is the argument in paper.pdf relative to its explicit accepted input.

SOURCE SNAPSHOT AND NOVELTY

ProveIt commit: 56e6db45775ae9f89aa70c3a2a6f68da11a805c8.

Main package:
  docs/theorems/packages/theoretical-computer-science/
  binary_kernel_complexity/paper.tex

The relevant upstream Fourier material was inspected through docs/theorems/web,
especially entry 379.4. The source binary paper explicitly identifies
classification of higher-dimensional kernels as a further question. The present
paper addresses that question for bounded local dimension and adds the singular
rank-loss classification. The literature review distinguishes unrestricted
arithmetic circuit size from bounded-depth and rigidity results. These checks
do not establish exhaustive publication priority; this is a proposed research
extension with complete proofs relative to the accepted catalogued premise.
