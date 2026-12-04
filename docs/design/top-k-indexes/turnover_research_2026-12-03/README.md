# Turnover

**Persistent top-k selection under bulk score changes, with an application
to stable weighted sampling without replacement.**

The complete paper is `paper/turnover.pdf`; its editable LaTeX source is
`paper/turnover.tex`.

## Main result

The index stores a fixed universe of `n` integer keys and the `k` records
with smallest `(score, key)` priorities. A transaction contains `b`
positive-affine key-interval actions or existing-key assignments. Let `d`
be the number of selected records replaced in the final result.

- The basic implementation uses `O(1 + (b + d) log(n+2))` structural/score
  operations and new tree nodes, with exactly `d` exchanges.
- It returns exactly the entering and exiting IDs, even if intermediate
  membership changes canceled within the transaction.
- The optional dense fallback improves the bound to
  `O(1 + b log(n+2) + min(d log(n+2), n))`.
- A common positive-affine transformation, a fork, and returning the
  selected-set handle take constant time.
- Any retained version can be edited. The bound is worst case per
  transaction, without amortization shared across historical branches.

For independent exponential clocks `E_i`, scores `E_i / w_i` give the
established successive PPS sample without replacement. An interval weight
multiplier is one reciprocal score action. The paper proves:

1. A common reweighting of one fixed group makes the shared-clock coupling
   minimize expected membership changes, also with arbitrary fixed
   nonnegative item-specific change costs.
2. Along a monotone scale sweep of that group, total exchanges are at most
   `min(k, n-k, group_size, n-group_size)`.
3. For arbitrary fixed positive reweighting with multiplier spread `rho`,
   expected replacements are at most `min(k, n-k, k*(1-1/rho))`.

Sampling marginals require weights, population, capacity, and version
schedule to be independent of the retained clocks. The deterministic
index remains correct for adaptive scores. This is one retained correlated
sample, not a fresh independent draw on every query.

## Contribution and limits

This is a proposed combined interface with proved bounds and a tested
implementation. Lazy persistent trees, two-part selection, exponential
sampling, permanent random numbers, and linear selection are established
ingredients. A targeted prior-art review did not locate this exact combined
contract; historical novelty is **not certified**, and no general
state-of-the-art top-k or sampling lower bound is claimed.

The strict asymptotic separation is from named eager methods that rewrite
every affected score, and from rebuilding a maintained selection after
each bulk action, when update descriptions and final turnover are small.
Comparisons are not claims against every existing dynamic sampler.

Population and `k` are fixed in this prototype. The complement is stored
too, using `O(n)` tree nodes, unlike an `O(k)` streaming reservoir. Keys do
not move. Range actions have strictly positive slope. Costs count exact
scalar/priority operations separately from arbitrary-precision bit costs,
output enumeration, and garbage collection.

## Package contents

| Path | Contents |
| --- | --- |
| `paper/turnover.tex`, `paper/turnover.pdf` | Full paper, proofs, comparisons, and further questions |
| `code/turnover.py` | Persistent AVL index and linear dense fallback |
| `code/exact_sampling.py` | Lazy random-bit exponential comparator for rational weights |
| `code/test_turnover.py` | Exact rational oracle and persistence validation |
| `code/test_exact_sampling.py` | Certified comparator and integration tests |
| `code/experiment.py` | Structural-count experiment |
| `code/approximate_sampling_demo.py` | Explicitly approximate floating-generator illustration |
| `code/README.md` | Detailed API and counter definitions |
| `results/` | Test receipts, raw counts, distribution check, generated tables |
| `figures/` | Publication-ready plot and PNG preview |
| `review/` | Mathematical and implementation reviews with resolutions |
| `SOURCES.md` | Pinned repository revisions and primary literature |
| `scripts/` | Validation runner, report assets, and checksum verification |
| `SHA256SUMS` | Integrity manifest for packaged files |

## Reproduce

The structure, sampler, tests, and count experiment require Python 3.10+
and its standard library. They were run with Python 3.12.16.

From the extracted `turnover/` directory:

```bash
python3 scripts/run_validation.py
python3 code/test_turnover.py
python3 code/experiment.py
python3 code/exact_sampling.py --trials 12000 --output results/exact_sampling.json
```

The distribution experiment uses a seeded PRNG. The exact-distribution
theorem assumes independent fair input bits. Reproducibility with a shared
seeded source requires the same code, seed, and API/refinement order.

Regenerating the figure and tables additionally needs Matplotlib:

```bash
python3 scripts/make_report_assets.py
```

The included figure and tables allow rebuilding without Matplotlib:

```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error turnover.tex
pdflatex -interaction=nonstopmode -halt-on-error turnover.tex
```

The delivered PDF was built with Tectonic 0.17.0 and installed standard
TeX fonts. A complete Tectonic installation can alternatively run
`tectonic turnover.tex` from `paper/`. A full TeX Live installation can
use the two `pdflatex` commands above.

Verify packaged bytes before rerunning anything:

```bash
python3 scripts/verify_checksums.py
```

Tests and generators overwrite result receipts, so verify the original
extracted package before regenerating it.

## Minimal usage

Add `code/` to your Python module path:

```python
from fractions import Fraction
from turnover import TurnoverIndex, RangeAffine

base = TurnoverIndex.build({0: 5, 1: 1, 2: 9, 3: 3, 4: 8}, k=2)
result = base.transaction([
    RangeAffine(2, 5, Fraction(1, 2), -2),
], dense_fallback=True)

print(list(result.version.selected_items()))  # Ordered by key
print(result.entered, result.exited)          # Exact final changes
assert list(base.selected_items()) == [(1, 1), (3, 3)]
```

Exact-clock example under the ideal-bit model:

```python
from exact_sampling import build_weighted, scale_weights

sample = build_weighted({0: 1, 1: 2, 2: 3, 3: 4}, k=2)
changed = scale_weights(sample, 1, 3, Fraction(3, 2))
print([key for key, _ in changed.version.selected_items()])
```

The random-bit comparator uses integer powers of dyadic bounds and no
floating logarithms. It terminates almost surely in the ideal model;
close comparisons and large rational factors can nevertheless be expensive.
Nonzero score translations are unsupported for these clock objects.

## Validation

The recorded run contains 23 passing test methods, 3,240 exhaustive tiny
transactions, 2,500 randomized branching transactions, 7,490 historical
snapshot checks, and 28 counted-work cases. Receipts specify their scope
and the tested source hashes. No Lean/Rocq proof or external peer review
is claimed.
