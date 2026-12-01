# Validation record

Prepared November 30, 2026, using the client's local date.

## Mathematical review

The proof takes the single-fold Diophantine representation theorem at the
repository revision recorded in `SOURCE_LOCK.json` as established, following
the user's instruction. Its internal number-theoretic proof was not audited.

The new deductions were checked for:

- preservation of the complete witness count by the quadratic compiler;
- exact classification of the selector's natural-number zeros;
- nonnegativity, unique known vacuum, exact gap, self-adjoint closure,
  compact resolvent, and the uniform spectral-counting bound;
- effective background heat-trace tails, the positive-weight coding lemma,
  and both directions of the Turing-degree classification;
- the distinction between computable strong action and noncomputable
  equilibrium normalization;
- occupation regularization and the absence of an effective limiting rate;
- the separate decision family's quantitative thermal separation and
  bounded-operator perturbation argument.

Two additional AI research agents reviewed the mathematical arguments. One
review is included as `independent_review.md`. A final review of the actual
LaTeX manuscript, after corrections, found no remaining substantive
mathematical or quantifier issue. These are internal AI reasoning checks,
not external expert peer review or a proof-assistant certificate.

## Executable checks

`python3 code/verify_construction.py` completed successfully. The recorded
environment was Python 3.12.14 and SymPy 1.14.0. The complete structured
output is in `code/verification_results.json`, with status `PASS`.

The run checked:

- three source polynomials, including one of degree seven, over 175
  original natural-number input assignments;
- 60 assignments with an external set-index parameter;
- 16 exhaustive checks of full auxiliary solution counts for a small
  square-relation example;
- 540 occupation tuples for the compiled fixed model, 540 tuples across
  the companion decision family, and 120 tuples for the hand-reduced
  three-mode example;
- symbolic quadratic residuals, degree-four penalties, degree-five
  Hamiltonians, and the required finite-example energy inequalities;
- exact rational constants supporting the thermal separation and
  perturbation margins, alongside the dimension-independent argument
  stated in the paper.

Finite examples test the implementation and illustrate the construction.
They do not prove undecidability, verify the source's universal polynomial,
or compute a noncomputable real number.

## PDF production and inspection

The final manuscript compiled with pdfLaTeX, using standard TeX Live
packages and Latin Modern/AMS fonts. Cross-references and the table of
contents were resolved by repeated compilation.

- Final PDF: 14 pages; US Letter (612 by 792 points).
- No overfull or underfull boxes in the final compilation log.
- No undefined-reference or cross-reference-rerun warnings.
- Every page was rasterized with Poppler and visually inspected in page
  contact sheets; a principal proof page was also inspected individually.
- Programmatic inspection found no text-word bounding box outside its page.
- No external figure files, bibliography processor, shell escape, or
  network download is needed for rebuilding in a normal TeX installation.

## Reproducibility and scope

`paper.tex` and the three files under `sections/` are the complete manuscript
source. Python source, example inputs, recorded verification, and a pinned
SymPy requirement are included. Source repository revisions and consulted
Git blob hashes appear in `SOURCE_LOCK.json`.

`SHA256SUMS.txt` covers every packaged file other than itself. The release
archive was checked for ZIP integrity and for agreement with this manifest.
Temporary TeX auxiliary files and Python bytecode are excluded.

The source does not numerically display the universal polynomial's
coefficients or a numerical universal mode count. The package therefore
contains an existence proof and an executable compiler for supplied
polynomials, not a numerical universal halting example. No Lean
formalization or priority certification is claimed.
