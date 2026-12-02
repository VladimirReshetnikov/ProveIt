# Sharp One-Bit Information Bounds for Hidden Common Noise

Research prepared with ChatGPT for Vladimir Reshetnikov, November 30, 2026.

## Main result

Let X be uniform on the Boolean cube, and let U be a **balanced** randomized
binary summary chosen before independent channel randomness. Draw one hidden
correlation R in [0,1]. Conditional on R, flip the input coordinates independently
with probability (1-R)/2, and call the observed vector Y.

Writing psi(r) = log(2) - h((1+r)/2), with natural logarithms, the paper proves

    I(U;Y) <= psi(E[R] * psi_inverse(I(U;X))).

Every point of the curve is attained by a noisy copy of one input coordinate.
The bound is exact even though the shared random correlation makes the errors
dependent. When the distribution has positive mass inside (0,1), these soft
coordinates are the only nonzero equality cases. When the entire vector is
either preserved or independently resampled, every balanced constant-reliability
Boolean summary attains equality.

The paper also proves a sharp entropy-production and finite-time contraction
inequality for positive mixtures of cube resampling generators. Every fractional
power N^alpha, 0 < alpha < 1, has the same exact information profile after its
spectral gap is normalized to one.

An explicit new quantitative refinement for the preserve-or-resample channel is

    psi(q * radius(u)) - I(q*u)
       >= q^2 * (1-q) * Var(u^2) / 512,

for balanced u. It controls variability of conditional reliability, not distance
to a coordinate. The constant 1/512 is not claimed to be optimal.

## What is, and is not, established

- The paper contains complete human-readable proofs of its extensions,
  **relative to the explicitly imported sharp fixed-rate soft-channel theorem**
  in OpenAI's repository.
- The general convex quasi-arithmetic mean criterion is established background
  and is credited to Chudziak, Głazowska, Jarczyk, and Jarczyk (2019).
- The mixture, equality, nonlocal, and quantitative conclusions are proposed
  research contributions. Targeted searches did not locate their exact
  statements; that does not certify novelty or priority.
- The imported theorem's statement, comparator configuration, and solution
  wrapper were inspected at a pinned commit. Its entire Lean dependency closure
  was **not rebuilt in this workspace**.
- The new theorems have **not been compiled in Lean**. The formalization plan
  is explicitly a plan, not a proof certificate.
- Numerical checks test examples and implementation consistency. They do not
  establish the theorem in arbitrary dimensions.
- The result is a candidate new sharp extension, not a certified resolution of
  a prominent open problem or a certified field-wide breakthrough.

## Reading the archive

| File or directory | Contents |
| --- | --- |
| paper.tex | Complete LaTeX source |
| paper.pdf | Compiled 13-page research manuscript |
| code/verify_common_noise.py | Reproduces finite-cube checks and the scientific figure |
| code/verify_radial_stability.py | Separate high-precision checks for the quantitative refinement |
| artifacts/verification.json | Actual results of the finite-cube, symbolic, and equality checks |
| artifacts/radial_verification.json | Actual results for quantitative radial stability |
| artifacts/examples.csv | Data underlying the illustration |
| artifacts/common_noise_information.pdf | Vector scientific figure |
| artifacts/common_noise_information.png | Raster preview of the same figure |
| formalization/audit_certificates.py | Exact rational certificate of a biased-mixture counterexample |
| formalization/audit_certificate_results.json | Successful certificate output |
| formalization/formalization_plan.md | Exact source interfaces and remaining Lean proof obligations |
| formalization/review_notes.md | Independent mathematical audit |
| source_audit/independent_review.md | Additional independent review |
| source_audit/novelty_search.md | Primary sources, search queries, and novelty limitations |
| source_audit/sources.json | Source commits, exact paths, Git blob hashes, and content SHA-256 hashes |
| requirements.txt | Python dependency versions for reproduction |
| Makefile | Standard build and verification commands |
| SHA256SUMS | Checksums for the delivered files, excluding this checksum list itself |

## Source snapshots

The selected mathematical input is Theorem 1.1 of:

OpenAI, *Sharp binary-information contraction on the discrete cube*,
September 24, 2026.

- Repository: https://github.com/openai/math
- Commit: 3344da59991ed94f9ba711217b29c1d760badfa6
- Proved interface: OAI.InformationTheory.SoftChannel.Main
- Relevant theorem: OAI.SoftChannel204.softContraction
- Toolchain in that source: Lean 4.34.1

Anthropic's formal-math repository was also inspected at commit
487d55985d80f85f6b749248c513ec43eae38336. No Anthropic theorem is an
assumption of the selected proof.

The full source citations are in the manuscript and source_audit/sources.json.

## Reproduction

Use Python 3.12 and the package versions in requirements.txt for the closest
match to the delivered run.

    python -m pip install -r requirements.txt
    python code/verify_common_noise.py
    python code/verify_radial_stability.py
    python formalization/audit_certificates.py

The first script writes its reports, plot data, and figure to artifacts/.
The second writes its own separate report.
The exact certificate prints JSON on standard output.

For a standard TeX Live installation:

    latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

Alternatively, run pdflatex until references stabilize. No external bibliography
database, shell escape, network download, or proprietary font is required.
The included figure is already generated; Python is not needed just to build
the PDF.

## Delivered verification

The main configured run checked all 12,870 balanced Boolean functions on four
bits under four different common-noise laws, for 51,480 cases. It also checked
960 random balanced soft inputs in dimensions 1 through 6, yielding 3,840
mixture cases, 11,520 fractional semigroup cases, and 2,880 fractional generator
cases; 5,000 entropy-radius convexity examples; and exact-attainment examples.

The small negative numerical slacks in the main run were at floating-point
roundoff scale (about 10^-15), below its 2*10^-10 tolerance. All configured
checks passed. SymPy separately verified the displayed derivative identities
and the biased Boolean small-noise Taylor coefficients as exact algebra.

The additional radial report records its own high-precision checks. The exact
rational certificate establishes one specific biased counterexample without
floating-point assumptions.

## Hypotheses to preserve

The principal formula requires a balanced summary, a hidden common correlation
in [0,1], the conditional independence model described above, and independence
of the channel randomness from the summary given the input. It is not a claim
about arbitrary correlated error vectors. The manuscript supplies explicit
counterexamples to several broader formulations.

