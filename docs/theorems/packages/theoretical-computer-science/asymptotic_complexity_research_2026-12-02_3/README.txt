ASYMPTOTIC COMPLEXITY: TENSOR CONVERSION AND FINITE-MEMORY DYNAMICS
Research package -- 2 December 2026

Start with research_overview.pdf. The two papers are independent and contain
complete mathematical proofs of the new implications. Their imported premises
are accepted as requested in the research brief.

PAPERS
  papers/tensor_order_complexity.tex / .pdf
    A cube formula for asymptotic conversion rates of tagged star-wire tensors;
    coNP-hard comparison and inverse-polynomial-gap approximation hardness;
    an explicit sparse family with identical ranks across every bipartition.

  papers/finite_memory_complexity.tex / .pdf
    Exact eventual-rank complexity of the Drazin inverse; a classification of
    rational matrix functions by their Taylor coefficients at zero; and a sharp
    two-step/three-step threshold for discounted occupation and hitting-time
    matrices of positive, almost-uniform Markov chains.

REPRODUCIBILITY
  python3 code/verify_tensor_order.py
  python3 code/verify_finite_memory.py
  python3 build.py

The verifiers use exact rational arithmetic and Python's standard library.
They check finite algebraic identities and examples. They do not implement the
imported fast matrix multiplication algorithms, compute asymptotic tensor
conversions, or constitute proof-assistant verification.

The build script runs the checks and compiles all three LaTeX documents.
It requires Python 3 and either Tectonic or pdfLaTeX with standard TeX Live
packages. Tectonic may download missing TeX resources on a first build;
the verification scripts themselves make no network requests.
The supplied PDFs are already compiled.

OTHER CONTENTS
  examples/tensor_polynomial_examples.json
    Compact, explicit polynomial certificates for a satisfiable example and an
    unsatisfiable example; no huge tensor array is needed to inspect them.
  verification/tensor_order_verification.json and verification/finite_memory.json
    Recorded outputs of the exact checks.
  verification/independent_review.txt
    Independent mathematical review within this research session and its scope.
  verification/novelty_scope.txt
    What is new here, what is imported, and the limits of the priority search.
  source_manifest.json
    Pinned repository sources, checksums, and classical references.
  SHA256SUMS.txt
    Integrity checks for the delivered files, excluding the checksum file itself.

IMPORTANT MODEL DISTINCTIONS
The tensor hardness results use sparse input and a growing number of parties.
They do not establish hardness for fixed third-order dense tensors.
The matrix exponents count exact unit-cost rational operations, equality tests,
reads, and writes. Rational entries are supplied as integer numerator and
denominator pairs. No matching bit-complexity or numerical-stability theorem
is asserted for the eventual-rank algorithm.
The Markov results concern complete output matrices and nonreversible chains;
the hard systems have fixed positive discount and are well conditioned.

RESEARCH STATUS
The new results are proved conditional on the precise catalogued inputs stated
in the papers. The repository and targeted primary literature were screened
for overlap. Historical priority is not certified, and no Lean/Rocq proof of
the new results is included. The supplied finite checks support the derivations
but do not replace their mathematical proofs.

SOURCE SNAPSHOT
  VladimirReshetnikov/ProveIt
  c9eb96e73973bbe95e5ba1199c855902ad7e1198
  docs/theorems, including docs/theorems/web
