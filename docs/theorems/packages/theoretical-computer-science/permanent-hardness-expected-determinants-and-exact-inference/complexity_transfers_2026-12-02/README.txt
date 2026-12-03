ASYMPTOTIC COMPLEXITY TRANSFERS FROM THE PROVEIT CATALOG
AI-assisted research notes -- December 2, 2026

Repository: https://github.com/VladimirReshetnikov/ProveIt
Pinned commit: f3da832e0404a3b6837e250fd8da5c72b7e2627b

START HERE

This archive contains two complete mathematical manuscripts, their editable
LaTeX sources, exact finite verification programs, verification reports, and
source provenance. The catalogued results are accepted as premises, as
requested. The new work is in the reductions and quantitative consequences.

1. linear_hash_connectivity.pdf / .tex (10 pages)
   Removing the Exponent Loss in Connected-Subset Counting

   For h(n) = n log_2 log_2(n+4) / sqrt(log_2(n+2)), a randomized algorithm
   relatively approximates the number of connected induced vertex sets of
   an arbitrary dense n-vertex graph in

       2^{O(h(n))} poly(n, input accuracy length, 1/epsilon, log(1/delta)).

   The answer is within a factor 1 +/- epsilon with probability at least
   1-delta. Empty families always receive zero. The time bound holds on
   every random tape. The same exponent supports almost-uniform generation,
   membership pins, cardinality profiles, and minimum/maximum cardinality.

   Other explicit applications are connected dominating sets, connected
   vertex covers, terminal-containing connected vertex sets, connected
   bipartitions, and inclusion-minimal dominating sets that are connected.
   Here minimality is among all dominating sets, not among connected ones.
   Steiner objects are vertex sets, not choices of Steiner trees.

   The prior connected_counting_research package gave relative-counting
   exponent n (log log n)^{3/2} / (log n)^{1/4}. The new exponent is smaller
   by a factor (log n)^{1/4} (log log n)^{1/2}, tending to infinity. It
   answers that paper's question about eliminating its Hamming-ball penalty.

   Core mechanism: rooted binary component colors give an exact parity
   representation with only O(n) variables; a classical pairwise-independent
   hash has a linear-size circuit; two such circuits yield singleton
   isolation and a capped bucket estimator. Prefix partitioning gives a
   running-time bound even when the witness finder has false negatives.

   Corollary 7.1 also counts the support of odd fibers of a fixed-width
   CNF F(x,y), using the same exponent in the total variable count N.
   A visible string is counted exactly when its number of satisfying
   extensions is odd. This is different from existential projection.

   Imported time premise: exact fixed-width CNF counting, AF-E01 and 378.1.
   Polynomial-space claims additionally use the explicit space premise in
   378.1. The classical hashing input is attributed and stated precisely.

2. inverse_assignment_inference.pdf / .tex (8 pages)
   Permanent Complexity in Local Inverse Assignment Inference

   Given assignment marginals near the uniform doubly stochastic matrix,
   recover the canonical log-weights of their maximum-entropy distribution
   over permutations. Exact evaluation requires

       exp(Omega((log n)^2 / (log log n)^2))

   scalar gates under the accepted permanent lower bound in catalog 379.3.
   The same lower bound holds for the single scalar maximum-entropy value.

   The computational model permits arbitrary fixed-arity C^n primitives
   (C^{n+1} for entropy), finite branching, and randomization with a positive
   input-uniform exact success probability. Every forced branch must be
   smooth at the uniform input. The size bound counts scalar operations.

   Source-independent transfer inequalities, for arity r >= 2, are

       L_R(perm_n) <= A_r (s+1) n^{r+3}       [inverse map],
       L_R(perm_n) <= A_r (s+1) n^{r+5}       [scalar entropy].

   The proof extracts a correct Taylor polynomial from a regular branch,
   reverses the local inverse, recovers marginals along J+tX, and integrates
   the logarithmic derivative of perm(J+tX). Its coefficient of t^n is
   perm(X).

   The same bound already applies to explicit finite rational polynomials:
   the degree-n Taylor polynomial of the inverse map and the degree-(n+1)
   Taylor polynomial of entropy minus its constant. This strengthening
   avoids relying on representability of a whole transcendental inverse.

   In whitened coordinates the inverse derivative is the identity at zero.
   Its eigenvalues lie in [1/2,2] throughout a mean-parameter ball of radius
   log(2)/(4(n-1)). The lower bound holds on any neighborhood of zero,
   however small. Thus poor local conditioning is not its explanation.

   This is an exact-real circuit result. It makes no assertion about
   fixed-error numerical approximation, singular forced branches, or a
   new Boolean P-versus-NP separation.

REPRODUCING THE FINITE CHECKS

Requirements: Python 3.10 or later, standard library only. No network,
third-party Python package, or connection to the source repository is needed.

From the extracted directory:

    python reproduce.py

Or run each check directly:

    python code/check_connectivity.py
    python code/verify_inverse_inference.py

The programs regenerate verification/connectivity_checks.json and
verification/inverse_inference_checks.json. Elapsed-time fields will vary.
Checks include 22,725 graph/CNF parity comparisons, 688 nested-hash CNFs,
1,888 gate/cardinality checks, 70,490 tiny affine maps, 2,816 capped
enumeration runs, 336 odd-fiber parity identities, exact covariance through
n=6, two-way formal inversion for n=2,3, and 40 permanent reconstructions.

The finite hash backend is dense affine hashing; it is a small reference
implementation, not the asymptotic linear-size hash construction. The small
CNF counter is likewise a reference implementation, not the accepted fast
counting machine. Timings do not substantiate the asymptotic theorems.

REBUILDING THE PDFS

Install Tectonic, or a LaTeX distribution with latexmk/pdflatex and the
packages named in the source preambles. Then run:

    python reproduce.py --pdf

This runs the checks and rebuilds both PDFs. For PDF builds only:

    python reproduce.py --pdf --skip-checks

Tectonic may download its standard TeX support files on its first run.
The delivered PDFs were compiled with Tectonic, and all pages were rendered
and visually inspected. Build logs and layout reports are included.

PROVENANCE, NOVELTY, AND REVIEW STATUS

The complete RESULTS.md index and 91 theoretical-computer-science statement
files in web were screened; relevant packages were read in detail. The
source manifest pins the repository and records SHA-256 digests. The
manuscripts also cite primary literature on linear-size hashing and the
classical connection between counting, entropy, and parameter inference.

The quantitative deductions appear new relative to the inspected catalog.
The first improves the closest predecessor and addresses its explicit
research question. The second supplies a local quantitative inverse-map
transfer with an explicit conditioning bound. This is not a certification
of worldwide historical priority or of publication readiness.

The verification directory contains separate AI mathematical reviews and
executable finite checks. No external peer review or proof-assistant
formalization is claimed. Imported source theorems were assumed, not
re-proved. The manuscripts contain the full written proofs of the transfers.

CONTENTS

  *.tex, *.pdf          Complete editable manuscripts and compiled papers
  *.log                TeX compilation logs
  code/                Reproducible standard-library verification programs
  verification/        Finite results and mathematical/layout review notes
  provenance/          Pinned source manifest and repository-screen record
  reproduce.py         Check/build entry point
  SHA256SUMS.txt         Integrity hashes for all other delivered files

SHA256SUMS.txt describes the delivered files before any local rebuild.
Regenerating reports or PDFs will change some hashes. The archive is a
research deliverable, not an end-user implementation of the asymptotic
algorithms.
