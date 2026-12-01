DETERMINISTIC GENERIC GLOBAL RIGIDITY
December 1, 2026
Prepared for Vladimir Reshetnikov

MAIN RESULT
Taking the supplied repository theorems as correct, the paper proves
deterministic recognition of generic global rigidity for an n-vertex
graph in time exp(exp(O(sqrt(log n) log log n))) = 2^(n^o(1)).
The dimension is an input; constants are uniform for 1 <= d <= n-2.
The algorithm uses polynomial working space by streaming the explicit
hitting-set generator, including its Ryser permanent evaluations.

A YES instance receives integer positions in [0,D] with
r = nd-d(d+1)/2, k = n-d-1, D = r+k(r+1)+d <= n^3,
and integer equilibrium stresses with O(n^2 log n) bits per entry.
The certificate is checkable in polynomial time.

The weaker Anthropic permanent-hardness input gives instead
exp(exp(O((log n)^(3/4)))), still 2^(n^o(1)).

CONTENTS
- deterministic_global_rigidity.tex: complete LaTeX manuscript.
- deterministic_global_rigidity.pdf: compiled, visually checked manuscript.
- code/: exact certificate verifier, example generator, figure generator.
- examples/: eight exact finite examples.
- verification_results.json: exact example and rejection-check results.
- provenance/sources.json: pinned dependency ledger and verification status.
- provenance/incoming_scan_manifest.json: all 331 incoming text-source entries.
- provenance/incoming_duplicate_scan.txt: bounded duplicate-check report.
- proof_audit.txt: mathematical checks and scope.
- Makefile: ordinary local rebuild commands.
- SHA256SUMS: archive file checksums.

RUN
Python 3, standard library only, for certificate code:
  python3 code/generate_examples.py
  python3 code/verify_certificate.py examples/k4_d2.json

Verifier exit codes: 0 = accepted YES certificate; 1 = rejected candidate;
2 = input-file or JSON error. Rejection does not by itself prove a NO graph.

PDF:
  make pdf
This uses a standard TeX Live installation with pdflatex and the packages
listed at the start of the .tex file. The figure PDF is already included.
To regenerate the figure (optional), install matplotlib and run:
  python3 code/make_figure.py

WHAT THE CODE DOES
The code checks rational/integer certificates with exact Fraction arithmetic.
It reproduces all supplied examples without random sampling. It is not an
implementation or benchmark of the imported asymptotic PIT engine.

A certificate certifies the GRAPH'S GENERIC global rigidity. It does not
automatically certify global rigidity of the displayed integer realization.

SOURCES AND NOVELTY
The immediate new research input is the incoming PIT theorem, pinned at
ProveIt commit 07b3e6b677f33fa089e16d33ba914615db1dbe5b.
The classical rigidity characterization and symbolic algorithm are due
to Connelly and Gortler--Healy--Thurston.
The contribution here is the quantitative deterministic upper bound and
the carefully bounded deterministic certificate construction.

All 331 TeX/Markdown files in the pinned incoming tree were searched;
no generic/global rigidity result was found. A targeted literature check
found no exact duplicate of the bound. This does not establish worldwide
priority. The paper is a complete mathematical derivation relative to
the accepted source inputs, not a refereed or Lean-checked theorem.

The AxiomMath ERH results were surveyed but are not used.
No additional 'ports' hypothesis is assumed.

