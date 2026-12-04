# CDFBridge

**Exact transport and stochastic orders between persistent distributions**

Research package prepared for Vladimir Reshetnikov, December 3, 2026.

The complete paper is in `paper/cdfbridge.tex` and `paper/cdfbridge.pdf`.
This package includes a standard-library Python reference implementation,
independent exact validation, reproducible structural operation counts, and
publication figures.

## Result

CDFBridge represents nonnegative weights on one fixed ordered support
`x[0] < ... < x[n-1]`. Old versions remain available for both reads and edits.

| Operation | Worst-case arithmetic / structural work |
|---|---:|
| Build a support and initial version | O(n) |
| Fork or multiply every weight | O(1) |
| Assign one weight | O(log(n+1)) |
| Multiply all weights in an index interval | O(log(n+1)) |
| Read one weight, a prefix mass, or an interval mass | O(log(n+1)) |
| Read total mass | O(1) |
| Compare two versions k edits from a common ancestor, counting both branches | O(1 + k log(1+n/k)) |
| Compare arbitrary versions without useful sharing | O(n) |

The k=0 expression is interpreted as O(1). Global scaling contributes no
interior edit boundaries and is free in the sharper boundary-sensitive
comparison bound. The algorithm does not receive or traverse an edit log.

One comparison returns exact:

- one-dimensional Wasserstein-1 distance;
- Kolmogorov–Smirnov distance;
- total variation;
- squared L2 discrepancy between cumulative distribution functions;
- CDF minimum and maximum difference;
- integrated-CDF minimum and maximum difference;
- mean difference and extrema of stop-loss differences over every real threshold;
- first-order stochastic, increasing-convex, and convex order in both directions.

The comparison retains a constant-size scalar report, uses a logarithmic
working stack, and creates no persistent cores. Point and interval updates
retain O(log(n+1)) new records. All complexity bounds count exact arithmetic
operations; rational numerator/denominator bit growth is a separate cost.

## Why it helps

One interval reweighting may change every normalized probability. A direct
exact CDF scan still reads n coordinates. CDFBridge compares such versions
in O(log(n+1)) structural work; an aligned prefix rescaling is an especially
simple O(1) example.

The representation extends RatioBridge's separation of immutable bodies
from scalar handles. Each subtree also stores gap-weighted local-prefix
moments. On a proportional shared subtree the cumulative mass difference
is monotone, so it crosses zero at most once. Most subtrees integrate from
their summaries. Only strict crossing blocks need refinement.

The main proof shows that O(k) disjoint blocks need these refinements.
Summing their logarithmic sizes preserves O(1+k log(1+n/k)); charging every
frontier block a separate logarithmic search would be too weak.

The paper also proves an elementary representation separation: an exact
pair query on a mass-only persistent sum tree can need Omega(n) weight-field
probes even after one aligned prefix scale. CDFBridge needs three aligned
node visits for that family. This lower bound explicitly excludes trees
with spatial moments or auxiliary comparison indexes. It is not a lower
bound for all measured trees or all transport data structures.

## Quick start

From the archive root:

```python
import sys
from fractions import Fraction
sys.path.insert(0, "src")
from cdfbridge import Arena, compare

support = Arena([0, 1, 3, 4, 7, 8, 10, 14])
original = support.build([1, 2, 3, 4, 3, 2, 4, 1])
scenario = original.scale(2, 6, 2)
report = compare(original, scenario)

assert report.wasserstein1 == Fraction(23, 40)
assert report.kolmogorov_smirnov == Fraction(3, 32)
assert report.maximum_stop_loss_difference == Fraction(17, 40)
assert original.total == 20
assert scenario.total == 32

# A new branch from an old version; original and scenario stay valid.
another = original.assign(4, 0).scale(0, 3, Fraction(3, 2))
other_report = compare(scenario, another)
```

All scalar inputs must be integers or `fractions.Fraction`; inexact floats
are deliberately rejected. Weights and scale factors must be nonnegative.
Coordinates may be negative and have unequal rational gaps.

### Version operations

| Method | Meaning |
|---|---|
| `Arena(coordinates)` | Bind a fixed strictly increasing support and shared leaf identities. |
| `arena.build(weights)` | Build a version; independent builds within one arena can be compared. |
| `version.fork()` | Return the same immutable version. |
| `version.assign(i, w)` | Set raw weight i to w. |
| `version.scale(lo, hi, c)` | Multiply raw weights in the half-open index interval [lo, hi). |
| `version.global_scale(c)` | Multiply every weight, preserving root-body identity. |
| `version.value(i)` | Read a raw weight. |
| `version.prefix_mass(hi)` | Sum raw weights in [0, hi). |
| `version.range_mass(lo, hi)` | Sum raw weights in [lo, hi). |
| `version.total` | Read total raw weight. |
| `version.weights()` | Materialize raw weights in O(n); not used by fast comparisons. |
| `compare(p, q)` | Normalize logically and compare positive-total versions from the same arena. |

Zero scaling is supported. A zero-total version can be edited into a
positive-total version, but cannot be compared as a probability law.
Comparisons across different arena objects are rejected, even if the
coordinates happen to be equal; the current prototype requires a shared
alignment contract.

### Comparison report

The fields `wasserstein1`, `kolmogorov_smirnov`, `total_variation`,
`cdf_squared_l2`, `signed_cdf_area`, `minimum_cdf_difference`,
`maximum_cdf_difference`, `minimum_integrated_cdf_difference`, and
`maximum_integrated_cdf_difference` are exact fractions.

`mean_p_minus_q` equals the difference of means.
`minimum_stop_loss_difference` and `maximum_stop_loss_difference` are the
extrema of `E_P[(X-t)+] - E_Q[(Y-t)+]` over every real t.

Order flags follow the usual direction convention:

- `p_stochastically_le_q`: P's random variable is stochastically no larger;
  equivalently F_P >= F_Q.
- `p_increasing_convex_le_q`: every increasing convex expectation under P
  is at most the corresponding expectation under Q.
- `p_convex_le_q`: every convex expectation under P is at most the
  corresponding expectation under Q; this also requires equal means.
- Swapping p and q gives the corresponding reverse flags.

`report.work` records synchronization visits, terminal blocks, strict
crossing blocks, crossing visits, and maximum depth. The sum of
synchronization and crossing visits deliberately counts a crossing root
twice. These are structural counters, not processor-instruction counts or
elapsed-time measurements.

## Verification and experiments

The delivered main suite passed **15 tests and 5,310 exact pair comparisons**.
The independent audit passed **5,162 exact pair comparisons**, with its
own dense CDF oracle and direct hinge-payoff stop-loss oracle. Together
they exercise **1,750 randomized branching edits**. The independent audit
also checked **1,183 zero-total rejections**, and the main suite replayed
the same old version **100 times**.

Covered cases include singleton support, non-power-of-two sizes, unequal
rational gaps, zero-mass spans with nonzero cumulative carry, scaling by
zero and later restoration, independent equal builds, atomic CDF sign
changes, and retained-version immutability. The implementation's own
`eager_compare` is not used by the independent audit.

Selected reproducible structural counts:

| n | Dense coordinates | Global scale | Aligned prefix | One unaligned interval | Eight branching interval edits |
|---:|---:|---:|---:|---:|---:|
| 256 | 256 | 1 | 3 | 40 | 118 |
| 1,024 | 1,024 | 1 | 3 | 52 | 168 |
| 4,096 | 4,096 | 1 | 3 | 64 | 242 |
| 16,384 | 16,384 | 1 | 3 | 76 | 304 |
| 65,536 | 65,536 | 1 | 3 | 88 | 376 |

The raw experiment also includes a three-edit example with a strict
crossing inside an unchanged large subtree, a k sweep through 1,024 point
edits, and independent equal builds. The latter require 2n-1 synchronized
visits and expose the intended linear fallback. No wall-clock performance
claim is inferred from these counts.

Run the existing artifacts:

```sh
python tests/test_cdfbridge.py
python tests/independent_audit.py
python experiments/operation_counts.py
python src/cdfbridge.py
```

Regenerate the paper figures and PDF:

```sh
python experiments/make_figures.py
tectonic paper/cdfbridge.tex
```

The implementation, tests, and structural-count experiments require only
Python 3.10 or later. Figure generation requires Matplotlib. The PDF was
built with Tectonic 0.17.0; the LaTeX source can also be compiled from its
`paper` directory with a normal LaTeX installation. The checked environment
used Python 3.12.16 and Matplotlib 3.10.8.

`python reproduce.py` reruns validation, structural experiments, and figure
generation, and refreshes the receipts. Add `--pdf` to compile the paper.
This is deterministic in values and structural counts; PDF metadata and
runtime durations need not be byte-identical across rebuilds.

## Package map

| Path | Contents |
|---|---|
| `paper/cdfbridge.tex`, `paper/cdfbridge.pdf` | Complete paper, mathematical proofs, scope, references. |
| `paper/figures/` | PDF and PNG figures. |
| `src/cdfbridge.py` | Exact immutable reference structure and eager reference routine. |
| `tests/test_cdfbridge.py` | Main exhaustive, branching, and adversarial suite. |
| `tests/independent_audit.py` | Independent exact oracle and review. |
| `experiments/operation_counts.py` | Deterministic asymptotic-behavior probes. |
| `experiments/operation_counts.csv`, `.json` | Raw observed counts and exact metric values. |
| `experiments/make_figures.py` | Rebuild figures, tables, and worked-example receipt. |
| `results/` | Validation receipts, exact worked example, generated tables, build metadata. |
| `notes/proof_review.md` | Independent mathematical and implementation audit. |
| `SOURCES.md` | Pinned repository sources and primary prior-art references. |
| `reproduce.py` | End-to-end reproduction driver. |
| `MANIFEST.sha256` | Integrity hashes for delivered files. |

## What is proposed, reused, and limited

This is an ordered extension of RatioBridge, not a new claim for path
copying, scalar lazy propagation, the one-dimensional transport identity,
dynamic KS by itself, or classical stochastic-order characterizations.
The contribution is the cumulative comparison interface, its spatial
moments, and the proof that crossing searches preserve the edit-sensitive
bound. Primary-source review did not locate the same combination, but
does not certify worldwide priority or universal optimality.

The support is fixed; coordinate insertion, arbitrary permutation,
range addition, and confluent merging are not covered. All weights are
nonnegative. Arbitrarily unrelated versions may take linear comparison
time. Bounds are not solely in the final number of unequal coordinates:
edits that cancel need not recreate old core identities. The implementation
returns values and order decisions, not location witnesses.

The degree-two output is squared CDF L2 discrepancy, **not Wasserstein-2**.
The paper proves a fixed-degree prefix-moment extension; degrees beyond
two are not implemented. The structure computes exact distribution
statistics, not calibrated hypothesis tests. The mathematical proofs are
human-readable and are not mechanized in Lean or Rocq.

The prototype has not been integrated into Durable7 or published to
ProveIt. It is self-contained and suitable for review and further
implementation work.
