# Sharp partial-transpose rank tradeoffs

Research note prepared November 30, 2026, for Vladimir Reshetnikov with AI assistance.

## Main result

Assume the Euclidean spectral-price and integral shifted-crossing theorems in the pinned OpenAI repository snapshot listed below. For every field, the identity on three equal tensor factors admits

    I_(n^3) = A_0 + Gamma_1(A_1) + Gamma_2(A_2) + Gamma_3(A_3)

with ordinary matrix ranks bounded by `n^(alpha+o(1))` for `A_0` and by `n^(beta+o(1))` separately for the other three matrices, for all sufficiently large integers `n`, if and only if

    alpha >= 3  OR  alpha^2 + 3 beta^2 >= 12,    alpha,beta >= 0.

Here `Gamma_i` exchanges the row and column coordinates in tensor factor `i`. The same exponent region holds for algebraic border decompositions. Border means Zariski closure at each fixed dimension and rank allocation; it does not mean approximation at fixed numerical error.

Consequences proved in the paper include:

- Forbidding any one of the four transpose types raises the optimal total-rank exponent from the previously known `sqrt(3)` to `2`.
- With local dimension rates `(u,u,v)` and the ordinary type forbidden, the optimal exponent is `(v + sqrt(v^2 + 8u^2))/2`.
- The full two-type rectangular exponent region is `alpha >= s+t OR beta >= s+t OR alpha^2+beta^2 >= 2(s^2+t^2)`.
- Finite-dimensional geometric lower bounds and real/complex cancellation bounds are included. In particular, normalized exact identity decompositions satisfy `R*kappa >= D`, where `R` is the sum of preferred ranks and `kappa` is total absolute entry mass of the summands.

## What is and is not claimed

The manuscript gives complete mathematical proofs relative to the two accepted repository inputs. The cancellation inequalities have self-contained proofs without repository assumptions. Known balanced rank exponents, the variable-vector geometric method, and the classical diagonal-mass inequality are credited explicitly.

The asymmetric and restricted results are candidate new contributions: a targeted literature review found no matching statements. This is not a certification of historical priority or an external assessment that the result constitutes a major breakthrough. See `literature_audit.md` for the comparison and its limits.

No new theorem in this archive is claimed to have been checked by Lean. The Python programs are finite exact checks, not formal proofs of the general asymptotic theorems. See `formalization_plan.md` for a concrete route to formalization.

## Files

| File | Purpose |
| --- | --- |
| `paper.pdf` | Complete typeset manuscript, including proofs, figures, attribution, and references |
| `paper.tex` | Editable LaTeX source |
| `build.sh` | Two-pass PDF build; optional checks and figure regeneration |
| `figures/*.pdf` | Vector figures used in the manuscript |
| `figures/*.png` | Raster previews of the same figures |
| `make_figures.py` | Reproducible plotting source |
| `checks/verify_main.py` | Rational parameter identities and small integral matrix examples over several fields |
| `checks/verify_cancellation.py` | Exact sharpness, diagonal-tail, and partial-transpose checks |
| `checks/*_checks.json` | Recorded outputs of the verification programs |
| `source_manifest.json` | Repository commits, exact source paths, theorem labels, and comparison references |
| `literature_audit.md` | Delineation of prior work and candidate new contributions |
| `formalization_plan.md` | Interfaces and lemmas needed for future proof-assistant work |
| `SHA256SUMS` | Integrity hashes for all other archive files |

## Reproduce

From this directory:

```sh
bash build.sh
bash build.sh --checks
```

The first command needs a normal pdfLaTeX/TeX Live installation with Latin Modern, AMS packages, `geometry`, `microtype`, `graphicx`, `booktabs`, `enumitem`, `fancyhdr`, `xcolor`, and `hyperref`. All four vector figures are included, so rebuilding the PDF does not require Python packages.

The checks require only Python 3's standard library and can also be run separately:

```sh
python3 checks/verify_main.py
python3 checks/verify_cancellation.py
```

To regenerate the figures, install NumPy and Matplotlib in your Python environment and run:

```sh
bash build.sh --figures
```

The build script recognizes a prebuilt TeX format in `/var/lib/texmf/web2c/pdftex/pdflatex.fmt` when present, and otherwise uses the usual `pdflatex` command. Build logs and intermediate LaTeX files are reproducible and intentionally omitted from the archive. Rebuilding changes generated file hashes; `SHA256SUMS` describes the delivered version.

## Accepted source inputs

Primary snapshot: [openai/math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6), commit `3344da59991ed94f9ba711217b29c1d760badfa6`.

Manuscript directory: `preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/`.

- `build/intro.tex`, label `thm:main`: Euclidean spectral prices.
- `build/curvature.tex`, label `thm:crossing`: shifted crossing.
- `build/crossing-appendix.tex`: integral crossing construction.
- `build/prices.tex`, label `lem:spectral-closure`: source closure argument, also proved in this note.

The Anthropic repository supplies the earlier crossing lineage. The AxiomMath repository was also investigated, but no result from it is required by the selected tensor argument. Source documents are referenced rather than redistributed; the exact accepted mathematical interfaces are stated in Section 2 of the paper.

## Verification summary

All supplied checks passed: 125 rational ellipse parameter cases, 100 unequal-rate parameter cases, 59 correlation cases, a three-factor integral identity over the rationals and fields of characteristics 2, 3, 5, 7, and 11, 73 sharp block constructions, 432 diagonal-tail examples, 240 multipartite cut checks, and 120 probability-array examples. The explicit three-factor example has preferred ranks `(1,1,2)` and attains equality in the multiplicative cancellation inequality.

The PDF was compiled and its pages rendered and visually reviewed. Mathematical review covered the endpoint cases, fixed integer dimensions, integral specialization, orientation bookkeeping, and algebraic border argument in addition to the displayed algebraic identities.
