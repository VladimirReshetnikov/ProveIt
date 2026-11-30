# Translating Dirichlet GRH into iPRA

Open **report.pdf**. The manuscript targets the literal closed judgment
`Prf PRAAx [] RiemannIPRA.GRH` in ProveIt and treats the attached 18-page
translation study as its baseline. The paper gives quantitative proofs,
finite reductions and one new replayable object-calculus component. The
uniform theta-lift and Selmer inputs, their reconstruction in weak
arithmetic, and the final closed proof remain open.

## Reading paths

- For the exact arithmetic endpoint, read Sections 2 and 3. Section 3.1
  uses a Gaussian-rational polynomial on each finite contour and requires
  no list of Dirichlet zeros.
- For the analytic part, see the polynomial bound at 1, all-character
  auxiliary-prime bound, finite signed window and disk-to-zero theorem in
  Sections 4 through 6.
- For the remaining obstruction, see Sections 7 through 9 and the
  per-obligation table in `provenance/obligations.tsv`.

## Reproduce

With Python 3.10 or later, from this directory run

    python3 verify.py

All scripts use the standard library. The native proof has five numerical
variables and an empty hypothesis context. Its README describes the equation
and direct checker invocation. The replay includes rejection controls and
finite tests on models. Programs computing upper bounds return the enormous
exponents or their bit lengths. They do not enumerate an auxiliary prime in
the example at inflated level 18480.

With TeX Live and the standard Latin Modern, AMS, geometry, booktabs,
tabularx, fancyhdr, titlesec and hyperref packages, run

    pdflatex -interaction=nonstopmode -halt-on-error report.tex
    pdflatex -interaction=nonstopmode -halt-on-error report.tex
    pdflatex -interaction=nonstopmode -halt-on-error report.tex

The Lean file is a conditional adapter from the attachment, with its source
pin updated. It was source-checked, not elaborated here. From the ProveIt root
at the pinned commit, with its toolchain and Lake dependencies installed:

    lake build +IPRADerivations.Foundations.NegativeTranslation +IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses
    lake env lean /absolute/path/to/lean/GRHEndpointAdapter.lean

The mathematical input of that adapter is an actual empty-context classical
PRA proof of the same Riemann sentence. This archive does not contain it.
The raw scalar checker is distributed with its upstream license.
The sibling disk evaluator and disk certificate are copied from the uploaded
study. Source provenance, the revision comparison, the input archive digest
and successful replay output are under `provenance/`. The manifest hashes
all payload files except itself.
