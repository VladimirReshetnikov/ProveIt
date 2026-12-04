# RefreshTree

**Drift-Sensitive Maintenance of Independent Sample Pools**  
Research package prepared for Vladimir Reshetnikov, December 3, 2026.

RefreshTree maintains a labelled pool of independent weighted samples through
point assignments and interval weight scalings. Refresh returns an immutable
new pool and an explicit list of changed sample IDs. It indexes realized
occurrences so that it can skip retained samples without inspecting each one.

## Main result

For `n` possible keys, `M` labelled sample slots, a proportional-run pair
certificate with `r` runs and construction work `F`, and `K` actual changes,
the deterministic tree work is

```
O(F + r log(M+1) + K (log(n+1) + log(M+1)) + 1).
```

There are at most `r + K` bounded-geometric calls. The included exact series
sampler has constant expected arithmetic work per call, with bit costs
depending on rational operand sizes. New persistent pool storage is
`O(1 + K log(M+1))` nodes, plus `K` explicit change records. The transient
random sampler's space is separate.

If the source pool is iid `P` conditional on the chosen source/target pair,
refresh produces iid `Q` and `K ~ Binomial(M, TV(P,Q))`. Therefore
`E[K] = M TV(P,Q)`, the smallest possible expected number of changed labels.
Updates and selection of historical parents must preserve that conditional
law; choosing a target after inspecting the same samples can violate it.
Different persistent pool versions are intentionally correlated.

For `b` point/range edits on the two branches after a common ancestor,
RatioBridge supplies `F = O(1 + b log(1+n/b))` and `r <= 2b+1`. The case
`b=0` costs constant construction work. The new contribution is the indexed
batch-maintenance interface and its joint bound, not maximal coupling,
geometric skipping, persistence, or sample maintenance in isolation.

## Read the paper

- `paper/refreshtree.pdf`: complete paper with proofs, comparisons,
  experiments, restrictions, and further research questions.
- `paper/refreshtree.tex`: main LaTeX source.
- `paper/validation.tex` and `paper/benchmark_table.tex`: reproducible
  verification and experiment material used by the paper.
- `figures/`: plot files used by the paper.
- `CLAIMS.md`: precise scope of the claims.

## Run the prototype

The core implementation and tests require only Python 3.10+ and its standard
library. Plot regeneration additionally uses Matplotlib. From this directory:

```bash
python3 -m unittest discover -s code -p 'test_*.py' -v
python3 code/demo.py
python3 code/benchmark.py
```

Minimal use:

```python
from fractions import Fraction
from random import Random
from ratio_bridge import WeightTree
from refreshtree import RefreshTree, Stats

rng = Random(20261203)
p = WeightTree([1] * 1024).initial
pool = RefreshTree.from_distribution(p, 10000, rng)
q = p.scale(0, 512, Fraction(5001, 4999))
stats = Stats()
new_pool, changes = pool.refresh(q, rng, stats=stats)
assert pool.size == new_pool.size == 10000
# The old pool remains readable. Only returned labels changed.
for slot, old_key, new_key in changes:
    assert pool.get(slot) == old_key
    assert new_pool.get(slot) == new_key
```

Run this example with `code/` on `PYTHONPATH`, or use `code/demo.py`.
`from_values` indexes an explicit array and checks support; it does not
certify that caller-provided values were iid. `audit()` and `to_list()` scan
the pool deliberately and are not part of the sparse refresh operation.

## Implementation map

| File | Role |
|---|---|
| `code/refreshtree.py` | New persistent occurrence AVL, label array, refresh, counters |
| `code/series_random.py` | Default exact geometric sampler using a rational specialization of Bringmann–Friedrich |
| `code/exact_random.py` | Independent exact sampler using certified dyadic intervals |
| `code/ratio_bridge.py` | Unmodified, attributed distribution-pair backend from ProveIt |
| `code/test_*.py` | Exact finite-law checks, structural/persistence tests, sampler checks |
| `code/benchmark.py` | Reproducible operation-count experiments |
| `code/demo.py` | Small executable API demonstration |
| `artifacts/` | Test log, machine-readable observations, checksums, environment metadata |
| `research/` | Source comparisons and independent proof/implementation reviews |

The prototype uses exact rational probabilities. It does not use floating
point to decide sampling outcomes. Python's seeded pseudorandom generator
makes experiments reproducible; the mathematical proofs assume independent
unbiased random bits. The independent alternate sampler is available through
the `gap_sampler` argument.

## Rebuild the PDF

```bash
cd paper
tectonic -X compile refreshtree.tex
```

On a normal TeX Live installation, `latexmk -pdf refreshtree.tex` also works.
The generated figures and tables are included, so rebuilding the paper does
not require rerunning the benchmarks. `make test`, `make benchmark`, and
`make paper` are also available.

## Interpretation and limits

The speedup concerns structured distribution changes and an already indexed
pool. Initial pool construction and storage are linear or greater in `M`.
Unrelated distributions can require a linear scan of the key universe to
construct their pair certificate. Large total variation forces many sample
changes. Arbitrary-precision arithmetic is exact, but growing numerators and
denominators have a real cost. No production performance or formal-verification
claim is made. The targeted novelty search did not locate this complete
interface; it does not establish worldwide historical priority.

The package credits the strongest located predecessors, including indexed
coupled resampling, weighted reservoir maintenance, dynamic subset sampling,
exact geometric generation, and RatioBridge's explicit batch-refresh research
question. See the paper and `research/prior_art.md`.

## License and provenance

New prototype code is supplied under the MIT No Attribution license in
`LICENSE`. The unchanged RatioBridge backend has its original attribution,
license, pinned repository reference, and checksum in `code/VENDOR.md` and
`code/LICENSE.third-party`. The paper and research notes are provided for the
requested research use; the source references identify external work.
