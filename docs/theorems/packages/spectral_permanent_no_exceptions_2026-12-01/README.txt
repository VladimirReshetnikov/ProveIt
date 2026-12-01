PERMANENT HARDNESS AT EVERY BALANCED TWO-POINT SPECTRUM
Research package -- December 1, 2026

Main deliverable: paper.pdf, with its complete source in paper.tex.

RESULT

Within the requested framework accepting the ProveIt theorem collection,
this paper resolves two questions explicitly left open by the package
spectral_permanent_research: every fixed rational spectral parameter
(especially alpha = 1/2), and rank-half orthogonal projections.

For a d x d real orthogonal B, write

  M_alpha(B) = [[I_d, alpha B], [alpha B^T, I_d]].

The new arithmetic theorem applies for every real alpha != 0, every
sufficiently large even matrix order N = 2d, every orthogonal block
center C, and every positive neighborhood radius. It gives exact and
Laurent-border arithmetic circuit complexity

  exp(Omega((log N)^(4/3))).

It also rules out pointwise convergence by sequences with bounded circuit
size below this threshold. The exponent and threshold are uniform in the
parameter and radius; arbitrary real scalar constants have unit gate cost.

For 0 < |alpha| < 1 these are positive definite correlation matrices with
the same two eigenvalues 1-alpha and 1+alpha. Alpha = 1/2 gives condition
number exactly 3. At alpha = 1, scaling M by 1/2 gives orthogonal
projections of rank N/2 with every diagonal entry 1/2.

The bit-complexity result is separate: exact rational evaluation is
#P-hard. At explicit source-derived centers one query of order 16n
suffices to recover an n x n zero-one permanent. At arbitrary effectively
supplied rational block centers, at most 128 n^2 + 1 nonadaptive queries
of the same order suffice. Polynomial-time, polynomial-bit parameter and
radius sequences may shrink with dimension, including alpha_N = 2^(-N^2).

CENTRAL IDENTITY

For any m x m matrix Q and c^2+s^2=1, set

  B(c,s;Q) = [[cI_m, sI_m], [-sQ, cQ]],
  y = (c^2-s^2)^2.

There is a polynomial G(y) of degree at most m with

  per M_alpha(B(c,s;Q)) = G(y),
  coefficient of y^m in G = alpha^(4m) (per Q)^2.

This is proved by a full expansion into squared minor permanents and
signed-permutation symmetries. It has no generic-parameter qualification.
Interpolation uses m+1 arbitrarily small rational rotations. In the bit
model a second, modular construction recovers the same coefficient from
one rational evaluation. A Cayley interpolation localizes rational queries
at any supplied rational orthogonal block center.

DEPENDENCIES AND PROOF STATUS

The new algebraic identities and rational reductions are proved in full.
The arithmetic lower bound uses the accepted ProveIt symmetric-involution
hardness theorem, which in turn uses AF-V02 in the web catalog.
The #P-hardness uses the source's explicit rational reduction and classical
zero-one permanent hardness; it does not use AF-V02.

The new paper is not a compiled Lean formalization. The Python checks are
exact finite diagnostics and are not a formal proof of the asymptotic
claims. The proof has been checked independently in the research workflow.
See PROOF_STATUS.txt and FORMALIZATION.txt for the precise boundaries.

The paper demonstrates novelty relative to the pinned source packet and
resolves its two explicitly stated questions. First-in-literature priority
has not been established. This is not a claim to have resolved an unrelated
longstanding famous conjecture.

FILES

  paper.tex                 Complete mathematical manuscript
  paper.pdf                 Compiled, visually checked PDF
  README.txt                This guide
  PROOF_STATUS.txt          Inputs, proved statements, and limits
  FORMALIZATION.txt         Interfaces for a future Lean development
  Makefile                  PDF build and exact-check commands
  code/
    verify_spectral_lift.py          24 exact algebraic/spectral cases
    verify_rational_localization.py 72 exact local-Cayley cases
    one_query_reference.py          9 exact modular-extraction cases
  checks/
    spectral_verification.json      Recorded PASS report
    localization_verification.json  Recorded PASS report
    one_query_verification.json     Recorded PASS report
    verification_summary.txt        Verification overview
  provenance/
    source_manifest.json            Pinned paths and Git blob hashes
    SOURCES.txt                     Source labels and URLs
    LITERATURE_SEARCH.txt           Comparison scope and limits
  MANIFEST.sha256            Checksums of the delivered package files

REPRODUCE

Python 3.10 or later is sufficient; the code uses only the standard library.
Run from this directory:

  python3 code/verify_spectral_lift.py
  python3 code/verify_rational_localization.py
  python3 code/one_query_reference.py

The scripts overwrite only their corresponding reports in checks/.
The one-query reference routine accepts an oracle callback. Its test
callback computes the small permanent directly; this is a demonstrator
of the reduction, not a fast permanent algorithm. The other two scripts
are also finite exact verification programs, not asymptotic solvers.

To rebuild the PDF on a configured TeX Live installation:

  latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

or run pdflatex twice. The bibliography is embedded in paper.tex.
Packages: lmodern, amsmath, amssymb, amsthm, mathtools, booktabs, array,
microtype, geometry, xcolor, xurl, hyperref, enumitem.

You can run both builds through `make all`; `make checks` runs only Python.

IMPORTANT SCOPE DETAILS

* Locality is measured in the orthogonal block B. The full-matrix radius
  is sqrt(2)|alpha| times the B radius; the projection radius is the
  B radius divided by sqrt(2).
* Every-center claims refer to the displayed bipartite block family.
* Arithmetic circuits allow arbitrary real constants. Bit algorithms
  instead track rational description length explicitly.
* The reductions establish exact and border hardness. No specified
  finite-error numerical approximation hardness is asserted.
* Off-diagonal entries may be negative. Entrywise nonnegativity is not
  part of the promise.
* Alpha = 0 is excluded and is easy: every matrix is the identity.
