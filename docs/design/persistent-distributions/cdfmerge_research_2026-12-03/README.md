# CDFMerge

**Constructing persistent Wasserstein medians without scanning the support**

This research package proposes a data structure for constructing exact consensus distributions from a fixed number of related persistent histograms. It includes a paper, proofs, an exact-rational Python implementation, independent reference oracles, tests, and reproducible experiments.

## Main result

Let `n` be the number of fixed ordered coordinates. Suppose `m` input versions descend from a common retained version through `k` total point assignments and interval multiplications. For **fixed m**, CDFMerge constructs their weighted CDF quantile or ordered weighted CDF average using

`O_m(1 + k log(1+n/k))`

exact arithmetic operations and fresh persistent records (constant work at k=0).

The result is an **ordinary immutable weight tree**, directly supporting logarithmic point edits, interval scaling, CDF queries, interval masses and inverse-CDF searches. It contains no deferred aggregation-expression node. At quantile 1/2 it is an exact Wasserstein median; the optimal weighted W1 objective is available in the same construction bound.

The input CDF-median statistic and its Wasserstein interpretation are established. The proposed new contribution is the persistent output construction, stable complete-order certificate, exact corrections at selector-changing atoms, and edit-sensitive time/space analysis. The paper explicitly attributes the scalar/core representation and nearest pairwise-query techniques to RatioBridge and PrefixTransport. See `sources.md` for the prior-art boundary and pinned repository revisions.

## Contents

| File or directory | Contents |
| --- | --- |
| `paper/cdfmerge.pdf` | Complete research paper |
| `paper/cdfmerge.tex` | LaTeX source |
| `paper/experiment_table.tex` | Reproducible measured table |
| `src/cdfmerge.py` | Original persistent data structure and aggregation compiler |
| `tests/dense_oracles.py` | Independent dense CDF, primal transport, and finite-simplex oracles |
| `tests/test_cdfmerge.py` | Exact functional, persistence, objective and complexity checks |
| `experiments/run_experiments.py` | Reproduces CSV/JSON counts and figures |
| `results/` | Test logs, coverage summary, experiment data and build verification |
| `figures/` | PDF/PNG figures, also included by the LaTeX source |
| `research_review.md` | Separate implementation/proof review, not formal certification |
| `sources.md` | Literature attribution and repository revision ledger |
| `example.py` | Minimal executable research example |
| `Makefile` | Test, example, experiment and paper commands |

## Quick example

```python
from fractions import Fraction
from cdfmerge import Arena, cdf_merge, cdf_merge_with_objective

arena = Arena(range(3))
p = arena.build([2, 0, 1])
q = arena.build([1, 2, 0])

# The lower two-input CDF median is uniform. Its middle mass is
# neither input's middle mass: selector changes need an exact correction.
consensus = cdf_merge([p, q])
assert consensus.materialize() == [Fraction(1, 3)] * 3

# The result is immediately editable. Older versions stay valid.
branch = consensus.scale(0, 2, Fraction(3, 2)).set(2, Fraction(1, 2))
assert consensus.total == 1

# Importance weights are normalized in the reported objective.
report = cdf_merge_with_objective([p, q], input_weights=[1, 1])
assert report.wasserstein_objective == Fraction(1, 3)
```

Run the complete three-input example with `python3 example.py` from the package root. When importing manually, add `src` to the Python module path.

## API and conventions

- `Arena(coordinates)` requires strictly increasing exact rational coordinates and fixes the alignment of all versions.
- `arena.build(weights)` accepts nonnegative raw weights. A zero-total version can be stored and edited, but cannot be merged as a distribution.
- `version.scale(lo, hi, factor)` multiplies raw weights on the half-open index interval `[lo, hi)`. Factors may be zero. Scaling the full version preserves its root core and takes constant tree work.
- `version.set(i, weight)` assigns a raw weight. Zeroing a subtree and then assigning into it does not resurrect the other weights.
- `version.total`, `get(i)`, `range_mass(lo,hi)`, `cdf(i)`, `mean()`, `normalized()`, and `select_mass(target)` provide ordinary tree operations. `select_mass` returns the first atom whose raw cumulative mass strictly exceeds a target in `[0,total)`.
- `cdf_merge(versions, input_weights=..., quantile=...)` uses importance weights attached to input identities. It normalizes every input distribution and uses the lower weighted quantile convention. Levels 0 and 1 select the minimum/maximum CDF among positive-importance inputs.
- `cdf_merge(versions, rank_weights=...)` uses nonnegative weights on **ascending CDF ranks**, normalized to sum one. This implements order statistics and trimmed CDF means. Rank weights and input weights are mutually exclusive modes.
- `cdf_merge_with_objective(...)` supports quantiles. It returns the output version and the minimum normalized pinball loss. At level 1/2, `wasserstein_objective` is twice that loss. This objective shortcut is not applied to OWA.
- Pass `stats=Stats()` to count tree work and fresh cores. The counters are not wall-clock benchmarks or bit-operation counts.

Every scalar must be an integer or `Fraction`; floating-point inputs are rejected to keep the ordering certificate exact. The code uses only the Python standard library.

## What was verified

The delivered suite passed **13 test methods with zero failures and errors**. Its reproducible coverage summary records:

| Check | Count |
| --- | ---: |
| Exact deterministic fixtures | 17 |
| Random operations on branching histories | 720 |
| Quantile / OWA merges in those histories | 203 / 114 |
| Merges consuming earlier merge outputs | 215 |
| Edits to earlier merge outputs | 162 |
| Independently checked exact objectives | 223 |
| Exhaustive small-simplex optima | 15 |
| Independent structural audits | 986 |
| Historical-version preservation checks | 2,880 |
| Exact mass-selection checks | 3,740 |
| Chained OWA merge generations | 80 |

The tests include both failure-prone shortcuts: copying a selected input atom instead of differencing aggregate CDFs, and assuming that an unchanged endpoint median identity certifies the interior. A separate implementation review found no defect in its reviewed snapshot and reports additional exact probes. None of this is a machine-checked formal proof; the paper contains the mathematical proof.

Reproduce the tests:

```bash
python3 -m unittest discover -s tests -v
python3 tests/dense_oracles.py
```

## Explicit asymptotic example

Let `n=3L`, with L divisible by 30, and start from all-one weights. On three consecutive length-L blocks, set constant raw atom weights:

| Input | Block 1 | Block 2 | Block 3 |
| --- | ---: | ---: | ---: |
| A | 5 | 1 | 4 |
| B | 3 | 4 | 3 |
| C | 2 | 6 | 2 |

At most nine range multiplications construct all inputs. Their median differs from A on `44L/15` atoms, B on `L/6`, and C on `29L/10`: a linear number relative to every input. Nevertheless its persistent construction takes O(log n) work and additional space.

Measured on the delivered implementation:

| n | Merge node visits | Fresh cores | Atoms different from B |
| ---: | ---: | ---: | ---: |
| 90 | 53 | 26 | 5 |
| 1,440 | 85 | 42 | 80 |
| 23,040 | 117 | 58 | 1,280 |
| 92,160 | 133 | 66 | 5,120 |

On coordinates `0,...,n-1`, the exact equally weighted minimum W1 objective is `229n/5400`. The experiments verify this identity and the dense-change counts. Initial construction and dense verification are excluded from the reported merge counters. The comparison counts dense output cells, not the runtime of an optimized numerical implementation.

```bash
python3 experiments/run_experiments.py
```

Matplotlib is optional and used only to regenerate figures. Use `--no-plots` for standard-library-only numeric experiments, or `--max-power 6` for a shorter fixed-edit family. `results/experiments.json` records the Python version and deterministic seed.

## Build the paper

With a conventional LaTeX installation:

```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error cdfmerge.tex
pdflatex -interaction=nonstopmode -halt-on-error cdfmerge.tex
```

Tectonic is an alternative: `tectonic cdfmerge.tex`. The delivered PDF is compiled from this exact source. All figure PDFs and table sources are included, so rebuilding the paper does not require rerunning experiments.

## Material limitations

The time theorem fixes the input count m and counts exact arithmetic operations. Rational bit lengths can grow substantially under repeated normalization and aggregation; tree depth and arithmetic precision are separate costs. The paper gives a variable-m bound rather than hiding that dependence.

The ancestry parameter k counts actual point/range-multiplication histories from a shared root. It does not mean final Hamming distance, and arbitrary previous merge calls cannot each be counted as one such edit. Any merged result is nonetheless a valid ordinary version and can serve as a new common ancestor.

The support is fixed, ordered and one-dimensional. Independently built equal versions may require linear traversal. Dense output enumeration is linear. Median aggregation is not associative, and only the level-1/2 weighted quantile is claimed to minimize the stated W1-median objective. The reference implementation is a research artifact, not a production-quality multi-language Durable7 integration.
