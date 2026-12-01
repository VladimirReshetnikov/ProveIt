A DETERMINANT-PARAMETER QUANTUM ALGORITHM FOR INTEGRAL SUMS OF SQUARES
Research note prepared for Vladimir Reshetnikov, December 1, 2026

START HERE
  paper.pdf     Complete mathematical argument and literature positioning.
  paper.tex     Editable LaTeX source, including bibliography.

RESULT
  Let G be a symmetric positive-definite integer n-by-n matrix, D=det(G),
  and beta its total binary input length. Accepting the precise Anthropic
  unit-vector theorem identified in the paper, all integer factors B^T B=G
  can be enumerated, modulo row signs and permutations after removal of zero
  rows, in quantum time

    2^{O(log^2(n+D+2) + D^2 log(D+2))}
      * poly(beta + log(1/epsilon)).

  Every listed factor is valid. The list is complete with probability at
  least 1-epsilon. This also computes the minimum number of integral linear
  squares with that probability, or gives a bounded-error negative answer.
  Accuracy is specified by an integer p>=2, with epsilon=2^(-p), so the
  polynomial factor is poly(beta+p). For fixed accuracy, or p polynomially
  bounded in beta, the time is quasipolynomial when D is polylogarithmic.

  Independently of the quantum theorem, the number of factorization classes
  is at most

    F(D) = D^{1+2 floor(log2 D)} (2D^3+1)^{D(D-1)/2}.

  This is 2^{O(D^2 log(D+2))}, regardless of n or coefficient magnitude.
  The paper also gives a sharper parameter bound when target excess
  dimension k is specified.

CONTENTS
  paper.pdf, paper.tex
  code/gram_reference.py        Exact classical small-instance gluing solver.
  code/verify_reference.py      Reproducible exact checks.
  code/verification_results.json
  code/requirements.txt
  code/README.txt               Code scope and execution instructions.
  code/build_pdf.py             Offline PDF builder using installed TeX.
  source_manifest.json          Immutable source IDs and primary references.
  verification_summary.json    PDF and example-verification summary.
  proof_audit.txt               Proof checks and corrections incorporated.
  formalization_plan.txt        Roadmap, not a checked Lean proof.
  build.sh                     PDF build command.
  SHA256SUMS                   Integrity hashes for the deliverables.

RUN THE REFERENCE CHECKS
  cd code
  python3 -m pip install -r requirements.txt
  python3 verify_reference.py

  The program uses SymPy and exact integer/rational arithmetic. Its unit-
  vector subroutine is exhaustive CLASSICAL enumeration after exact LLL.
  It is not a quantum implementation and does not achieve the theorem's
  running time. Excess dimensions 0, 1, and 2 are implemented. Resource
  limits raise an explicit exception rather than a false negative answer.
  Its fully completed small-instance searches are deterministic and exact.

BUILD THE PAPER
  With Python 3 and TeX Live/MiKTeX providing the listed packages:
    sh build.sh
  The bibliography is embedded in paper.tex; no BibTeX download is needed.
  The builder runs three TeX passes. On an incomplete Debian-style setup,
  it can reconstruct missing format/font caches from installed TeX files
  in a temporary directory without changing the system or using a network.

SCOPE AND CREDIT
  The problem of integer Gram factorization and classical all-factorization
  algorithms are established work, including Plesken (1995) and GAP's
  OrthogonalEmbeddings. The contribution developed here is the explicit
  determinant-uniform quantum complexity and counting argument.
  A targeted literature check found no matching bound; priority and a
  'breakthrough' assessment are not established by that check.

  The repository input is accepted as requested. It was inspected at an
  immutable commit; the upstream project was not rebuilt in this session.
  The new proof is human-readable mathematics, not a complete new Lean proof.
  No undecidability result is used or asserted.

  Positive matrices B are exact witnesses, checked by multiplication.
  For the theoretical quantum algorithm, minimality, list completeness and
  nonexistence retain bounded error; they are not deterministic certificates.
