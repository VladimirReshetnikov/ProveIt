EXACT CONNECTIVITY AND HIDDEN-STATE RECONSTRUCTION
Research archive prepared for Vladimir Reshetnikov
December 2, 2026

START HERE

research_overview.pdf gives the main results, proof mechanisms, assumptions,
applications, and scope. The two papers contain the complete proofs:

  papers/sharp_matrix_query_realization.pdf
  papers/exact_component_profiles.pdf

Matching LaTeX source is included for all three PDFs.

The repository snapshot is VladimirReshetnikov/ProveIt at commit
e942192cee48164ebeaafc6acf6d59a399eeaf8a. Both docs/theorems/packages and
docs/theorems/web were inspected. Exact dependencies and primary literature
are identified in source_manifest.json and the papers' bibliographies.

RESULT 1: POLYNOMIAL IDENTIFICATION OVER EVERY FIELD

Under the catalog's matrix hitting-point theorems, an unknown weighted
finite-state system of representation dimension at most r on q letters can
be reconstructed in its smallest possible dimension from q+2 predetermined
matrix evaluations. The complete matrices, responses, and computation have
polynomial size. The result works over every field, including F_2, and uses
only word coefficients through length 2r-1. This horizon is optimal.

With a promise that the binary language comes from a complete DFA with at
most r states, the same method recovers its minimal complete DFA from parity
matrix evaluations in polynomial total bit complexity. Ordinary word
membership requires at least 2^(r-2) queries in the worst case. Matrix access
is explicitly stronger; this is not an ordinary membership-only learning
algorithm. Noncommutative rational formulas regular at the scalar origin
also admit polynomial-resource minimal realization.

RESULT 2: EXACT CONNECTIVITY BELOW EXPONENTIAL TIME

Accepting AF-E01's bounded-width counting algorithm, an n-vertex graph G
with independence number a has its entire vertex-subgraph component
polynomial computed exactly in

  poly(n) * 2^O(n (1+log(a+1)) log log(n+4) / sqrt(log(n+4))).

The algorithm can compute a itself. This is subexponential when
log(a+1) = o(sqrt(log n)/log log n), including every fixed independence
bound. The graph may be dense. Exact connected-set counts, full size
profiles, prescribed terminals, connected domination, connected vertex
covers, connected bipartitions, ranking/unranking, and exact uniform
generation follow. Minimality for domination with an additional
connectivity condition is supported; minimality only among connected
dominating sets is not asserted.

A unique distance-certificate construction gives exact subexponential
algorithms on every fixed induced-path-free class P_t-free, without an
independence bound. Exact connected-set counting remains #P-complete even
on the common subfamily of co-bipartite graphs (a <= 2 and P_5-free).

REPRODUCING THE FINITE CHECKS

Python 3.10 or newer is sufficient; no third-party Python package is needed.
From this archive's top-level directory, run:

  python3 reproduce.py

This executes both exact verifiers and writes their JSON reports to
verification/. To also rebuild the PDFs using Tectonic or a working
pdflatex installation, run:

  python3 reproduce.py --pdf

Tectonic can download its TeX support files on first use. The existing PDFs
require no compiler or network connection to read. Build logs and the
visual-layout inspection record are included under verification/.

WHAT WAS CHECKED

The algebra verifier checks the actual block-matrix responses, compressed
Hankel identities, minimal realization, the sharp horizon, and minimal-DFA
recovery against independent computations over F_2, F_3, and F_5.
It uses small full word-shift tuples to test the new algebra. It does not
implement or verify the imported polynomial-size hitting-point generator.

The graph verifier checks all labeled graphs through five vertices,
component-color values, exact interpolation, actual generated width-four
CNFs, signed equality/parity gadgets, distance-certificate uniqueness,
and the co-bipartite hardness identity. Its small exact counter is a
reference backend, not the imported asymptotically fast counting machine.

The papers provide human-readable proofs. No new Lean or Rocq verification
is claimed. The imported claims are accepted as stipulated in the request.
The archive separates these assumptions, the new reductions, and finite
verification. Novelty is assessed relative to the inspected catalog and
targeted primary literature, not certified worldwide priority.

CHECKSUMS

SHA256SUMS records every delivered file other than the checksum list itself.
Rebuilding PDFs or rerunning timed checks can change file hashes; the
checksums describe this delivered snapshot.
