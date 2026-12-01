ELLIPTIC RAMSEY CONFIGURATIONS, FOURIER EXTREMA, AND STRUCTURED PERMANENTS
Prepared 30 November 2026

Open research_report.pdf for the complete report and all three proofs.

The source statements from the three requested repositories are accepted
as premises. Their exact revisions are recorded in sources.json.
All additional arguments are included in the three articles.
Full Lean formalization of the new results remains an open follow-up.

RUN THE EXACT CHECKS

Python 3.10 or later is sufficient. The elliptic checker uses SymPy.
The other two checkers use the Python standard library.

    python elliptic/verify.py
    python primes/verify.py
    python circulant/verify_circulant.py

The elliptic checker writes elliptic/verification.json.
Expected standard output for the other two programs is recorded in
primes/output.txt and circulant/checks.txt.
The checks use exact integers, rational numbers, polynomials, and finite fields.

REBUILD THE PDFS

Use a standard TeX Live or MiKTeX installation with pdflatex and the
packages named at the start of each article. Run

    bash build.sh

The script compiles each article twice and then the combined report twice.
Rebuilding can change PDF metadata and therefore SHA-256 checksums.
SHA256SUMS describes the delivered version.

MATHEMATICAL CONTENT

elliptic/elliptic_ramsey.tex
    Elliptic Ramsey configurations for arbitrary finite label sets.
    Exact labeled moduli and single-configuration source recognition.
    Rational interpolation obstruction and full isogeny criterion.
    Poncelet trajectories for fixed algebraic transverse conics.
    Source assumption from OpenAI family 172.

primes/prime_signatures.tex
    Exact q-ary radius-one signed Fourier invariant.
    Matching dual distribution and exact product theorem.
    Prime signatures with exactly one error in each quartet.
    Proportional-radius bounds and low-weight dependency conditions.
    Arithmetic source assumption from AxiomMath's norm-twist endpoint.

circulant/circulant.tex
    Fixed rank-one translates of symmetric circulants.
    Permanent and hafnian coefficient identities.
    Formal border-circuit lower-bound transfer and exact integer reduction.
    Sharp update rank for the extraction in odd characteristic.
    Circuit lower-bound assumption from Anthropic's VP-versus-VNP project.

The new results are presented as candidate original research.
The articles compare the closely related sources located in targeted searches.
Historical priority and independent expert review remain open.
