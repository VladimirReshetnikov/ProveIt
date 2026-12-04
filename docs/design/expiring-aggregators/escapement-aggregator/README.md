# Escapement aggregation

Expiring aggregation over a commutative monoid on a clock that advances in ticks:
values enter with an expiry fixed at insertion, and a query returns the sum of the
values still alive.

For order k and horizon W (the longest lifetime, in ticks) the Escapement performs at most

    (2k + 1) N + (tau_k(W) + 2) T

monoid operations for N insertions and T ticks, with any number of queries.
tau_1(W) = 2 ceil(log2 W); tau_2(W) <= 4 log* W + 12 (at most 20 for W <= 2^64); each
further order iterates the previous row.  With k of the order of the inverse Ackermann
function both terms are O(alpha(W)), which matches the lower bound.  The paper also shows
that a non-commutative monoid forces n log n operations.

The structure extends the Hourglass (`ProveIt/docs/design/hourglass-aggregator`).  It
improves the bound, not the measured counts: see section 5 of the paper.

## Use

```python
import sys; sys.path.insert(0, "src")
from escapement import Escapement

agg = Escapement(max, horizon=1 << 16, order=2)
agg.insert(7, expiry=10)      # alive while now < 10
agg.insert(3, expiry=4)
agg.query()                   # 7
agg.advance(4); agg.query()   # 7
agg.advance(10); agg.query()  # None (no live value)
```

`op` must be commutative and associative.  No identity element is needed.  Lifetimes longer
than the horizon are accepted and are handled by an Hourglass over epochs.

## Check

    python3 tests/test_escapement.py      # about 1 minute
    python3 tests/mutation_check.py       # 22 seeded defects, all caught
    python3 experiments/run_experiments.py # about 1 minute; rewrites experiments/results/*.csv
    python3 experiments/make_tables.py    # rewrites paper/tab_*.tex
    cd paper && pdflatex escapement.tex && pdflatex escapement.tex

## Files

- `paper/escapement.tex`, `paper/escapement.pdf`: the paper; `paper/tab_*.tex` are generated.
- `src/escapement.py`: reference implementation and the functions `tick_bound`, `row_bound`,
  `block_size`, `value_bound`, `depth`.
- `src/hourglass.py`, `src/baselines.py`: from the Hourglass package (the Hourglass serves
  lifetimes beyond the horizon and is a comparison in the experiments).
- `tests/test_escapement.py`, `tests/mutation_check.py`.
- `experiments/run_experiments.py`, `experiments/make_tables.py`, `experiments/results/*.csv`.
- `notes/catalog-review.md`: notes on the Hexagon catalogue and on recent changes in
  `docs/design`.
- `LICENSE`: MIT No Attribution.

## Limits

- Amortized bounds; a block start or a tick that ends several blocks does a burst of work.
- A cost per tick.  On a sparse clock use the Hourglass.
- The horizon is fixed at construction.
- Commutative monoids only; no withdrawal before expiry.
- Operation counts were measured, running time was not.
