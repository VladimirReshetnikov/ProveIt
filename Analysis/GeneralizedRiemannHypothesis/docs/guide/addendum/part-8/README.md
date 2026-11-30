# A source audit of the Dirichlet GRH guide

**Start with [report.pdf](report.pdf)** for the 17-page eighth addendum. Read [reading-edition/riemann.pdf](reading-edition/riemann.pdf) for the 277-page guide with corrections in context. Both PDFs have searchable text, section bookmarks and clickable references.

The source is Vladimir Reshetnikov’s [ProveIt, commit 6ca75c758ab6b4e72429a0455f24e1ade77595f4](https://github.com/VladimirReshetnikov/ProveIt/tree/6ca75c758ab6b4e72429a0455f24e1ade77595f4/Analysis/GeneralizedRiemannHypothesis). The guide at that commit already incorporates six audits. The reading edition brings forward outstanding edits from Part VII while preserving the more recent main chapters. Six new mathematical sections give repairs to the Dirichlet argument and further results on the independent conditional zeta construction. Section 8 of the report records the common geometric and arithmetic data still required in J18. Section 9 records verification scope and the disposition of all 31 chapter files.

## Contents

| Path | Use |
| --- | --- |
| `report.tex`, `common.tex`, `parts/` | Complete sources of the short audit |
| `reading-edition/` | Integrated guide, TeX sources, bibliography, attribution and inherited source maps |
| `seventh-addendum/` | Previous standalone audit and its supporting files, retained with its original source pins |
| `guide-corrections.patch` | Forward patch from the pinned main guide to the integrated TeX edition |
| `checks/` | Reproducible arithmetic examples and a pinned-source verifier |
| `evidence/` | Input blob identifiers, line-level citations, source and patch checks, finite examples, and PDF review results |
| `SHA256SUMS` | Digests of the archive contents, excluding the digest list itself |

## Rebuilding

With a standard TeX Live distribution, latexmk and BibTeX, run these commands from the extracted directory.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex
latexmk -cd -pdf -interaction=nonstopmode -halt-on-error reading-edition/riemann.tex
```

The preserved seventh report can also be built with `latexmk -cd -pdf seventh-addendum/report.tex`.

## Checking the examples and source

The four example checkers use the Python 3 standard library. They test the local Hecke factors and oriented conductor, pointwise hyperplane descent over the field with three elements, the ray examples and integral tensor norms, and theta normalization and finite jet bounds.

```sh
python3 checks/hecke_values.py
python3 checks/hyperplane.py
python3 checks/ray_and_slopes.py
python3 checks/theta_examples.py
sha256sum -c SHA256SUMS
```

In a separate, clean ProveIt checkout at the commit above, the verifier recomputes the 1,132 Git blob identifiers of the input and checks that each of the 88 cited source ranges exists. Set the two paths below to the extracted archive and the checkout.

```sh
archive_dir=/absolute/path/to/Dirichlet_GRH_guide_audit_VIII
checkout=/absolute/path/to/ProveIt
python3 "$archive_dir/checks/verify_source.py" "$checkout"
git -C "$checkout" apply --check "$archive_dir/guide-corrections.patch"
```

To install the article changes on that checkout, run `git -C "$checkout" apply "$archive_dir/guide-corrections.patch"` and rebuild the guide. The patch changes the text sources. The two new PDFs are already included here.

The investigation follows the natural-language argument against the readable Lean source. The import and placeholder scans in `evidence/` are textual. A full Lean 4.35.0 kernel replay was outside the verification performed for this edition. Mathematical examples test specific deductions. Licenses and the original authors’ credits are preserved under `reading-edition/attribution/` and `seventh-addendum/attribution/`.
