# Translating Dirichlet GRH into intuitionistic primitive recursive arithmetic

Open **report.pdf** for the 18-page study. The intended final theorem is
`Prf PRAAx [] RiemannIPRA.GRH` in ProveIt. The report supplies a research plan,
paper lemmas, an independently replayable iPRA component and exact arithmetic
pilots. The uniform weak-system theta-lift estimates and the final derivation of
GRH remain open.

## Reading the study

- Sections 1–2 identify the exact iPRA judgment, the negative-translation
  adapter, the cyclotomic degree criterion, and the split-prime bridge.
- Sections 3–4 track the actual theta-lift argument, the order of its auxiliary
  choices, the signed remainder and the uniform denominator problem. Formula
  (P) measures the optimal clearing determinant for a supplied lattice model.
- Section 5 gives a quantitative calculation at 1, a bounded auxiliary-prime
  selection conditional on the analytic inputs, and a positive Laplace
  continuation followed by a scalar differential equation.
- Section 6 gives an alternative universal arithmetic equation from rational
  disk tests, with a rational quadrature and an inverse-polynomial degree budget.
- Section 7 gives the conservation route, work order and acceptance criteria.

## Files and replay

With Python 3.10 or later, from the unpacked directory run

    python3 verify.py

It uses only the Python standard library. The native proof is in
`proof/prime_exponent_native.json`. The unmodified scalar checker accepts its
four-variable equational proof and rejects both negative controls.
`proof/README.md` describes the native syntax, its provenance and the separate
conditional Lean adapter. The adapter was matched against the pinned
declarations and has not been compiled here.

`code/projector_cost.py` calculates a gcd of maximal minors and compares its
answer with independently enumerated finite subgroups. `code/disk/` contains
the numeric predicate, inverse-polynomial experiment and exact quadrature.
The disk evaluator is reused from the first supplied report and identified
by digest in that folder. Inputs used for positive zero detections are model
functions. No Dirichlet counterexample is asserted.

`audit/obligations.tsv` is a dependency-ordered work list (IDs refer to rows, and
some threads can proceed in parallel). `audit/source-map.tsv` gives the Git
blob IDs for the specific repository sources and links to their pinned paths.
`audit/revision-comparison.json` records the change from the supplied reports'
snapshot. `audit/replay.txt` records the independent replay of the bundled files.
`audit/supplied-finite-checks.txt` records a rerun of the two input archives'
finite checks. `audit/input-sha256.txt` identifies both input archives.

The TeX entry point is `report.tex`. Keep the five companion TeX files with
it and run `latexmk -pdf report.tex` in a TeX Live installation including
Latin Modern, AMS, microtype, titlesec, fancyhdr and hyperref. Each mathematical
source link is pinned to ProveIt revision
`dfc7589a651afabeec88510a55a1177516dd95e3`. No changes to the source repository
are required to read the report or replay the finite pilots.
