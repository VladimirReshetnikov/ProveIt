# A quantitative hierarchy for multipartite tensor conversion

Research prepared with AI assistance, December 1, 2026.

## Main result

This package proves an extension of the ProveIt result on tensor conversions invisible to every tripartite coarsening. It answers that package's explicit question about groupings into more than three parties, and permits the number of groups to grow.

For integers `d >= 32`, `r >= 2`, write `D = d / ln(r+1) >= 16`, choose the even grid side length `k = 2 ceil(sqrt(D)/2)`, and put `N = k^d`. Over every field, the construction gives explicit `N`-party tensors `S,T` with these properties:

1. Every grouping of all original parties into at most `r` superparties admits the exact one-copy restriction `S_grouped -> T_grouped`.
2. The ungrouped exact amortized copy cost obeys `sqrt(D)/10 <= c(S,T) <= 3 sqrt(D)`.
3. There is an explicit exact conversion `S^(tensor 2k) -> T`.
4. The lower bound survives arbitrary exactly returned nonzero catalysts, including additional catalyst-only parties, and common-diagonal assistance of subexponential dimension.
5. A conversion certificate for any supplied grouping is computable in polynomial time in its explicit input size. The complete source itself has exponentially many blocks.

In particular, for any desired gap `G >= 1` and any number of allowed groups `r >= 2`, choosing `d = ceil(100 G^2 ln(r+1))` gives `G <= c(S,T) <= 31 G`, while all the permitted grouped conversions use just one source copy.

Additional results prove the necessary order of the prescribed-table matching length, and give a finite-alphabet converse that permits coherent use of direct-sum blocks. The latter sharpness statement is about the specified geometric spectral witness under the stated source-size budget; it is not a universal upper bound on arbitrary tensor conversion costs.

## Read the proof

The complete 18-page manuscript is `paper.pdf`; its editable source is `paper.tex`. All new mathematical claims are proved in the paper. The only deep imported assumption for the main separation is the Euclidean spectral-point theorem from OpenAI's November 24, 2026 manuscript, accepted as stipulated in the request.

The source-relative contribution and its limits are explained in Section 10 and in `provenance/research_review.txt`. This is not a certified field-wide literature-priority claim. No complete Lean or Rocq formalization is included. Finite computational checks complement the written proofs and do not replace them.

## Archive contents

| Path | Contents |
| --- | --- |
| `paper.tex`, `paper.pdf` | Complete theorem statements, proofs, context, and bibliography |
| `code/verify.py` | Deterministic finite verification; Python standard library only |
| `code/build_pdf.py` | Offline pdfLaTeX build, including a local-format fallback |
| `code/make_figures.py` | Optional exact-data figure and example-certificate generator |
| `verification/README.md` | Meaning and scope of the checks |
| `verification/run.txt`, `verification/summary.json` | Saved successful run and detailed counts |
| `verification/pdf_review.json` | Final compilation and visual-review record |
| `figures/grouping_example.pdf`, `figures/grouping_example.png` | Illustration of exact grouped equivalence of a selected source block |
| `examples/grouping_certificate.json` | Full finite matching and factor-permutation certificate for the illustration |
| `provenance/sources.json` | Pinned upstream repositories, paths, and retrieved-file hashes |
| `provenance/research_review.txt` | Source comparison, mathematical review, and scope |
| `formalization_plan.txt` | Proposed formalization interfaces and dependency order |
| `MANIFEST.sha256` | Integrity hashes for every other delivered file |

Upstream manuscripts are linked and identified by hashes rather than copied into this archive. Temporary build files, downloaded runtime files, and caches are excluded.

## Reproduce the finite checks

From the extracted archive directory:

```sh
python3 code/verify.py
```

Python 3.10 or later is sufficient; the recorded run used Python 3.12.16. No third-party package or network access is needed. The command overwrites the two saved verification reports. The elapsed time and Python version may differ on another machine; the seeded combinatorial counts are deterministic.

The recorded run checked all 4,140 set partitions of an eight-vertex cube, 1,059,840 binary tensor coefficients, 17,092 exact integer assignment certificates, additional sampled partitions, routing paths, sign-partition extremizers, and the explicit parameter inequalities. See `verification/README.md` for the distinction between exact and floating-point checks.

## Rebuild the PDF and optional illustration

With a normal TeX distribution and the packages named at the top of `paper.tex`:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
```

Alternatively:

```sh
python3 code/build_pdf.py
```

The helper requires pdfLaTeX. It runs three passes and rejects undefined references, LaTeX errors, and overflowing boxes. On the supplied runtime it builds a missing format locally under `.build/tex`; it does not install packages or use the network. The bibliography is embedded in `paper.tex`.

The existing figure files are sufficient to compile the manuscript. To regenerate them and the example certificate, install Matplotlib in your chosen Python environment and run:

```sh
python3 code/make_figures.py
```

The small illustration is not a main-theorem separation instance: it demonstrates the exact matching-table and local-factor-permutation mechanism.

## Check the delivered files

Before regenerating files, use a SHA-256 checker from the extracted archive directory:

```sh
sha256sum -c MANIFEST.sha256
```

PDF output need not be byte-identical after recompilation because TeX includes build metadata. Regeneration also changes run-time metadata in the verification reports.

## Scope

The operations are exact local linear restrictions. The paper makes no assertion about norm approximation, approximately returned catalysts, deterministic quantum channels, or conversion success probabilities. The source has `L = r^N + 2` matching blocks and local dimension `Lq`, with `q = 2^ceil(d log2(r+1))`. Polynomial-time generation of one requested grouping certificate does not imply polynomial total source size.

The quantitative conclusions about `N` and `r` hold along the constructed parameter families, rather than for every independently specified pair of integers. The explicit constants are convenient proven bounds, not optimized constants.
