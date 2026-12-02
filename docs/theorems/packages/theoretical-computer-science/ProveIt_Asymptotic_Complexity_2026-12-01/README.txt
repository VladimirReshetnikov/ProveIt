PROVEIT: NEW ASYMPTOTIC COMPLEXITY RESULTS
Research developed December 1, 2026

This archive contains two complete research papers, their LaTeX sources,
exact finite verification programs, recorded results, source provenance,
proof-review notes, and a reproducible PDF build script.

All claims in the cited ProveIt collection are accepted as premises, as
requested. The new deductions are proved in the papers. Neither a global
publication-priority certification nor machine-checked formal verification
is claimed. No upstream repository has been modified.

START HERE

  tensor_transform_classification/paper.pdf  Main paper, 15 pages.
  counting_extensions/paper.pdf             Companion paper, 11 pages.

1. UNIVERSAL SQUARE-ROOT COMPLEXITY OF TENSOR TRANSFORMS

For any fixed bound Q on local matrix dimensions, let T be a tensor product
of invertible matrices over any field K. Let N be the full dimension and
r >= 1 the number of nonmonomial factors (those that do more than permute
and rescale coordinates). Its weighted binary linear-circuit size obeys

  c_Q N sqrt(r) <= C_K(T) <= C_(Q,epsilon) N r^(1/2+epsilon)

for every fixed epsilon > 0. The lower bound also survives batching,
mixing between instances, uniquely solvable binary feedback, algebraic
border limits, and a small fixed fractional-rank correction. This resolves
the binary source paper's higher-dimensional classification question for
bounded local dimension, relative to its accepted binary theorem.

For square local matrices with no zero columns and at least one singular
factor, let H = rank(T), and count only nonmonomial invertible factors in r.
Then the exact-computation bounds become

  c_Q (N + H sqrt(r)) <= C_K(T)
                     <= C_(Q,epsilon) (N + H r^(1/2+epsilon)).

This identifies a sharp logarithmic-exponent phase transition. For the
binary zeta matrix Z and the all-ones 2-by-2 matrix J, put

  T = Z^(tensor r) tensor J^(tensor m),
  N = 2^(r+m),   m = floor(b log_2 r).

The exponent of r in C_K(T)/N is max(0, 1/2-b). For every fixed b > 1/2,
the size is Theta(N). At b = 1/2 the proved upper bound is N r^o(1);
the exact linear endpoint is not asserted. Every input remains relevant.

The main reduction isolates an elementary shear from every nonmonomial
invertible matrix using one global transform, its inverse, and diagonal
interfaces. A feedback-inversion lemma and a dimension-aggregation argument
transfer the accepted robust binary theorem. Rank factorizations and
nonsingular coordinate minors yield the singular classification.

Applications include Fourier transforms on powers of fixed nonabelian
groups over splitting fields of nonmodular characteristic, interpolation
on arbitrary bounded Cartesian grids, product-poset zeta/Moebius transforms,
and fixed nonmonomial coding kernels. The paper also treats unbounded local
dimensions for products of elementary shears.

Model: these are nonuniform exact arithmetic circuit-size statements, with
arbitrary fixed coefficients. They do not give numerical-stability or
bit-operation guarantees, bounded-depth circuits, or efficient circuit
generation. The upper-exponent epsilon loss is explicitly retained.

2. ALL-LENGTH SIMPLE PATHS AND EXACT SAMPLING

Let A = S + U V^T be rational, with U,V having r columns. Let beta be the
feedback edge number of the simple undirected off-diagonal support of S,
and L the complete binary input length. The entire length profiles of
simple directed cycles and simple directed paths, including mandatory
vertices and endpoint weights, are computable in

  (L+1)^O(1) 2^O(beta / sqrt(log_2(beta+2))) binom(n+r,r)^O(1)

deterministic bit operations, relative to the accepted signed routing
contraction theorem. This supports signed rational counting weights.

For nonnegative actual weights, exact weighted sampling has the same
expected bit complexity. Zero-one instances also admit deterministic
search, ranking, and unranking. The supplied sparse/low-rank decomposition
itself may have signed entries.

The new proof adds an inactive-vertex term to a determinant/permanent
cycle filter, proves that the source's finite boundary routing interface
is preserved, and establishes a parameter-stable contraction rule:
prescribing q disjoint nontrivial directed paths increases beta by at most
q; a growing single prefix costs at most one extra feedback edge, regardless
of length. This supplies the conditioning step omitted by the source.

Enumerating the same compressed kernel instead of invoking the fast solver
gives a 2^O(beta) factor unconditionally. In particular, fixed-rank forest
corrections admit polynomial exact profiles and expected polynomial exact
weighted sampling without the imported speedup.

REPRODUCTION

Both finite verification programs use only the Python 3 standard library:

  cd tensor_transform_classification
  python3 verify.py

  cd ../counting_extensions
  python3 verify_extensions.py

Alternatively, from the archive root run:

  python3 build_all.py

This reruns both checkers and rebuilds both PDFs until references stabilize.
It requires a TeX installation with pdfTeX, LaTeX, and the packages listed
in the paper preambles. It can bootstrap a missing local pdflatex format
and font map from installed TeX resources. It performs no downloads.
The supplied vector figure suffices for building. Its optional regeneration
script, tensor_transform_classification/plot_phase.py, requires NumPy and
Matplotlib. The build creates temporary files under .build/ and in each
paper directory.

VERIFICATION SCOPE

The finite tests use exact finite-field, integer, rational, and Laurent-
polynomial calculations, not floating-point tolerances. They check the new
algebraic identities, inverse feedback constructions, rank factorizations,
dimension aggregation, rank-error formulas, path contractions, feedback
parameter inequalities, cycle filters, coefficient profiles, and ranking
partitions on explicit small instances.

They do not implement the accepted fast transform or signed routing
backend, prove an asymptotic lower bound by testing, or validate the deeper
upstream premises. The complete proofs are in the two papers. The proof
reviews are independent agent reviews in this research session, rather
than external peer review. All 26 paper pages were rendered and inspected.

SOURCE PROVENANCE

Pinned repository: VladimirReshetnikov/ProveIt
Pinned revision: 56e6db45775ae9f89aa70c3a2a6f68da11a805c8

The package catalog and the web subdirectory were inspected. The principal
accepted inputs are the binary_kernel_complexity and
hamiltonian_feedback_rank_2026-12-01 papers, with relevant web materials
including the OpenAI Fourier/finite-grid entry 379.4 and the Anthropic
k-CNF exact-counting statements. Exact source URLs and available blob or
content hashes are recorded in source_manifest.json and in the companion
directory's source_manifest.json.

The original upstream files are not republished in this archive. The
new papers cite them directly and clearly mark which premises are imported.
Targeted primary-literature comparisons are included in the main paper;
they do not establish exhaustive global novelty.

ADDITIONAL ARTIFACTS

  build_all.py                      Offline build/recheck driver.
  build_report.json                 Recorded successful build status.
  source_manifest.json              Pinned source and literature provenance.
  SHA256SUMS.txt                     Hashes of archive files, excluding itself.

Each paper directory includes its own README, verification program/results,
and review notes. The main directory additionally contains a proof-dependency
map, a concrete formalization roadmap without placeholder Lean code, and
the analytic phase diagram in vector PDF and PNG formats.
