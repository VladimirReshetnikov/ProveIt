OPTIMAL QUERY EXPONENTS FOR LOG-CONCAVE NORMALIZATION
Research prepared for Vladimir Reshetnikov -- December 1, 2026

MAIN DELIVERABLE

  normalization_complexity.pdf
  normalization_complexity.tex
  sections/*.tex
  references/references.bib

The paper proves an asymptotic oracle-complexity classification from the
accepted OpenAI theorem on subpolynomial-query log-concave sampling.

PROMISE AND MODEL

  V is C^2 on R^d; V(0)=0; grad V(0)=0;
  I <= Hess V(x) <= (1+beta) I, with 0 <= beta <= 1.

One query returns V(x) and its complete gradient exactly. Randomized
adaptive algorithms and unrestricted measurable computation between
queries are allowed. Query budgets must hold on every execution.
The target is Z = integral exp(-V), estimated to relative error epsilon
with probability at least 2/3.

RESULT

For every fixed eta > 0, the accepted sampler gives

  Q(d,beta,epsilon)
    <= C_eta d^eta (1 + beta^2*d/epsilon^2)^(1+eta).

A fully proved adaptation of the Ge--Lee--Lu lower-bound construction
matches the powers. For beta=d^(-b), epsilon=epsilon0*d^(-a), and fixed
a,b >= 0, 0 < epsilon0 <= 1/4,

  lim log(1+Q)/log d = max(0, 1+2a-2b).

At beta=1 and constant accuracy, the optimal query exponent is one.
The paper also gives the exact zero-query criterion

  epsilon >= tanh((d/4)*log(1+beta)),

and proves that exactly one query is optimal eventually whenever
a+1/2 < b < a+1. The low-curvature direct Gaussian algorithm and these
zero/one-query statements do not need the accepted source sampler.

FILES

  code/product_annealing.py
    The reduction, the product oracle, exact query accounting, source
    sampler callback contract, and direct Gaussian importance sampling.

  code/run_checks.py and code/checks.json
    Exact Fraction identities, rational Hessian checks, query counts,
    Gaussian moment formulas, and reproducible numerical illustrations.

  code/plot_phase.py and figures/phase_diagram.{pdf,png,svg}
    The proved asymptotic parameter classification, not runtime data.

  references/source_manifest.json
    Exact source commit, blob hashes, theorem labels and primary sources.

  references/incoming_inventory.json
    The 88 Git-blob-verified ProveIt incoming archive entries used for the
    bounded overlap search. The archive bytes themselves are not included.

  evidence/proof_audit.txt
    The mathematical checks and the scope of the independent assistant
    review. This is not external peer review or a formal proof certificate.

  evidence/pdf_build_report.json and evidence/latex_build.log
    Compilation results. The archive also contains a file hash manifest.

REPRODUCE

From this directory:

  python3 code/run_checks.py --output code/checks.json
  python3 code/plot_phase.py
  python3 build_pdf.py

The exact checks and reference wrapper use the Python standard library.
NumPy and SciPy enable the optional numerical examples. Matplotlib
generates the figure. The prebuilt figure is already included.

The PDF requires TeX Live with LaTeX, AMS packages, Latin Modern,
microtype, geometry, booktabs, enumitem, fancyhdr, hyperref and xurl,
plus BibTeX. The build script uses a configured installation when
available. Otherwise it can build a temporary format from installed
Debian TeX sources without downloading anything.

Standard alternative:

  pdflatex normalization_complexity.tex
  bibtex normalization_complexity
  pdflatex normalization_complexity.tex
  pdflatex normalization_complexity.tex

PREMISE, NOVELTY AND LIMITS

The user requested that all repository claims be assumed correct.
Only the OpenAI sampling theorem is used as a recent mathematical premise.
Its exact pin is 3344da59991ed94f9ba711217b29c1d760badfa6 in openai/math.
The new deductions are proved in the paper. The lower-bound method is
credited to Ge, Lee and Lu; the curvature parameter and normalized
promises are tracked explicitly. Nearby November 2026 sampling work is
included in the prior-work discussion.

This is a query-complexity result, not a runtime or bit-complexity bound.
The general source sampler is an explicitly specified callback and is
not implemented in this archive. The executable demonstrations cover
known special families. Finite-precision Python experiments do not
establish an exact-real or finite-precision complexity theorem.

No new Lean proof is claimed. Targeted searches and an incoming-report
comparison did not locate the stated phase law, but do not certify
worldwide historical priority or publication novelty.
