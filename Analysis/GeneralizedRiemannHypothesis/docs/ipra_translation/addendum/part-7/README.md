# Toward an iPRA proof of Dirichlet GRH

Read **report.pdf** for the 24-page seventh translation addendum. Its source starts at **report.tex**. The comparison is against ProveIt commit `40245fbaea8b8d2a9c4dc1519ce6cbfabdc1a5b1` and includes the repository's sixth addendum. Each repository link in the report points to this revision.

The endpoint is `Prf PRAAx [] RiemannIPRA.GRH`, the arithmetic sentence for the Dirichlet case. This package proves several of its supporting statements inside the object calculus. The final endpoint and a uniform conservative proof of the required signed prime estimate remain open. Section 9 gives the dependency order and the status of every obligation in the sixth addendum. The 21-row companion table in `provenance/obligations.tsv` gives an acceptance condition for each source ID.

## Contents and evidence

| Location | What to look for |
| --- | --- |
| `endpoint.tex` | Source half-plane theorem, literal dyadic packet and proof-theoretic receiver. |
| `arithmetic/` | Four Lean modules, sixteen audited declarations and a bounded two-row cancellation algorithm. The proof for the full scan is on paper. |
| `smoothing.tex`, `smoothing/` | Finite real-character lower bound, two Lean modules with six audited declarations and exact checks of the signed sums. |
| `nonreal.tex`, `euler/` | Explicit nonreal-character lower bound, two closed object proofs of the cleared local inequality, coefficient generator and its Lean template. |
| `prime_supply.tex` | A conditional finite auxiliary-prime cap using real-axis values. The calculation of the excluded mass is a separate hypothesis. Its finite group checks are in `smoothing/check_involution.py`. |
| `simultaneous.tex`, `group/` | Regularized all-character and common-twist disk certificates. Includes the rational residual verifier, producer and all 28 certificate records. |
| `ray.tex`, `ray_art/` | Fixed-direction infimum over algebraic extensions, a fixed-field counterexample, bounded projective tests and five audited object declarations for quadratic arithmetic. |
| `polynomial_height.tex` | A criterion using homogeneous polynomials for direction fields of arbitrary degree, with a worked plane example. |
| `balance.tex` | The exact determinant comparison, the two raw inequalities needed by the packet receiver and the obligation table. |
| `provenance/` | Source blob IDs, source verification, numerical replay record and upstream license. |

The eight Lean modules contain 29 audited declarations. A declaration can be a rule over arbitrary terms and contexts or an explicitly closed object sequent. The logs give the host dependencies printed by Lean for the proof constructors. The general analytic and height theorems have mathematical proofs in the report. The finite example programs independently test their specified inputs.

## Reproduce the finite checks

Use Python 3.10 or later with assertions enabled. The projective test uses SymPy (tested with 1.14.0). From the extracted package root run

```sh
python3 -B verify.py
```

The command runs the polynomial scans, real-character checks, involution-class checks and projective examples. It also regenerates both Euler coefficient tables, the Euler Lean module and all 28 disk certificates in a temporary directory and checks the packaged copies. The disk verifier tests two corruptions of every stored record. Each finite calculation can also be run independently. The successful aggregate output is in `provenance/verification.txt`.

## Reproduce the object derivations

Use a ProveIt checkout at the commit above with its root Lake manifest, configured package dependencies and Lean 4.32.0. From the extracted package root, replace the first path with the absolute path to that checkout.

```sh
repo=/absolute/path/to/ProveIt
kit=$(pwd)
python3 provenance/check_sources.py "$repo"
python3 arithmetic/replay.py "$repo"
python3 euler/replay.py "$repo"
(
    cd "$repo" || exit 1
    lake build IPRADerivations.Core.CommonLemmas:olean IPRADerivations.Core.BoundedSums:olean IPRADerivations.Core.Gcd:olean IPRADerivations.Core.Integers:olean &&
    lake env lean "$kit/smoothing/QuadraticSmoothing.lean" &&
    lake env lean "$kit/smoothing/SignedAbel.lean" &&
    lake env lean "$kit/ray_art/QuadraticRay.lean"
)
```

The polynomial replay checks its source and dependency pins and builds a 40-module supplemental import graph. Both replay drivers accept `--lake /path/to/lake`. The remaining three standalone files import only the named repository modules. The build logs are in the corresponding section directories. The analytic Lean project has its own toolchain. Its full build was outside the verification recorded here.

## Rebuild the report and check the archive

Use a standard TeX Live installation with pdfLaTeX and the packages in the preamble. Run the following from the extracted package root.

```sh
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
```

The distribution includes its compiled PDF. To check the original distribution bytes, run `sha256sum -c SHA256SUMS` immediately after unpacking, before rebuilding the PDF.

Upstream source and license are pinned in `provenance/`. Browse the source at [the report revision](https://github.com/VladimirReshetnikov/ProveIt/tree/40245fbaea8b8d2a9c4dc1519ce6cbfabdc1a5b1/Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation).
