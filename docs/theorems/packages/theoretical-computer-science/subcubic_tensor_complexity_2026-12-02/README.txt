A FORBIDDEN-MINOR BOUNDARY FOR EXACT TENSOR CONTRACTION
Complete low-exponent classification and positive-domain smooth lower bounds
Prepared for Vladimir Reshetnikov, December 2, 2026

MAIN RESULT

Accept the exact rectangular matrix-multiplication exponent claimed in
ProveIt's web catalog, as requested. Give every edge of a fixed connected
simple graph G a common bond dimension D, and give each vertex an arbitrary
independent dense tensor. Compute the scalar sum over all edge labels of
the product of the local tensor entries.

When G has maximum degree three, the exact formal arithmetic exponent is:
  * 3 for a cactus;
  * 25/8 for a noncactus graph with no K4 minor;
  * at least 27/8 if a K4 minor is present.

Together with paths, cycles, and the input-size lower bound for degree >=4,
the complete set of OPTIMAL graph exponents below 27/8 is

                 {0, 1, 2, 9/4, 3, 25/8}.

Thus no fixed connected simple graph has an exponent in (25/8,27/8).
The same classification holds for exact bounded-arity regular C^3 smooth
computation, including finite comparison trees, on any nonempty open input
domain. In particular the result survives arbitrarily small neighborhoods
of the all-positive, all-one tensors. It also applies to log Z in a model
allowing scalar logarithm and exponential.

The main new contribution is the general graph classification and smooth
positive-domain extension. The theta special case and the tetrahedron
routing lower bound were already known in the sources and are credited.
The generic tetrahedron's EXACT exponent is not determined here.

FILES

  paper.pdf                       Full paper with proofs and references.
  paper.tex                       Complete LaTeX source.
  figures/complexity_boundary.pdf  Vector figure used by the paper.
  figures/complexity_boundary.png  Standalone readable figure.
  code/check_graph_boundary.py    Exact finite reference checker.
  code/make_figures.py             Regenerate the figure.
  verification/graph_boundary_checks.json
                                  All graph certificates and check results.
  verification/independent_research_audit.txt
                                  Source comparison and audit record.
  verification/proof_audit.txt     Final proof status and scope.
  verification/build_summary.txt  Final build and rendering checks.
  source_manifest.json            Pinned sources and retrieval hashes.
  formalization_plan.txt          Explicit proof-assistant route; not a proof.
  requirements.txt                Python dependencies for the reference code.
  Makefile                        Build and verification commands.
  SHA256SUMS                      Checksums of packaged files.

REPRODUCING THE CHECKS

From this directory:

  python3 -m pip install -r requirements.txt
  python3 code/check_graph_boundary.py

The recorded run uses NetworkX 3.7 and checks all 113 connected simple
subcubic graphs in its atlas through seven vertices. All 91 K4-minor-free
graphs also pass exhaustive D=2 comparisons with the contraction schedule.
Five theta identities and five explicit D=4 tetrahedron routing identities
pass; each tetrahedron test sums all 4096 edge assignments and separately
checks modular arithmetic over F2, F3, F5, and F7.

The code is a reference implementation of the reductions. It does NOT
implement the imported asymptotically fast multiplication routines,
benchmark their hidden constants, or certify the asymptotic lower bounds.

REBUILDING THE PAPER

  python3 code/make_figures.py
  tectonic paper.tex

Alternatively use a complete TeX Live installation:

  pdflatex -interaction=nonstopmode -halt-on-error paper.tex
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex

The delivered PDF was compiled with Tectonic. The graph figure is generated
from exact graph structures and theorem exponents, not empirical timings.

SOURCE AND PROOF STATUS

ProveIt snapshot: e942192cee48164ebeaafc6acf6d59a399eeaf8a
OpenAI/math input snapshot: 3344da59991ed94f9ba711217b29c1d760badfa6

The repository's main catalog, RESULTS.md, and web catalog were examined.
The closest prior package is proveit_complexity_dec02/paper.tex, whose
classification explicitly leaves broader series-parallel blocks open.
The tetrahedron 27/8 lower bound is already in Wang, Cao, Li, and Gao,
arXiv:2611.37796v1, Proposition 38. Both sources are credited in the paper.

The new results have written proofs, independent internal audits, and
finite computational checks. No Lean proof or independent verification
of the imported matrix-multiplication theorem is claimed. Novelty is
assessed against inspected sources, not certified worldwide priority.
