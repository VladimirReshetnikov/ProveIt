# GaugeChain

**Persistent transition sequences with polynomial frame changes.**

GaugeChain stores an editable sequence of matrices `A[0], ..., A[n-1]`. It
supports the bulk operation

```text
A[i] <- inverse(H(i)) * A[i] * H(i + 1)
```

without visiting the individual factors. `H(t)` is upper unitriangular, and
its `(a,b)` entry has polynomial degree at most `r*(b-a)`. This family is
closed under noncommuting composition, inversion, and shifts of the local
origin. For dimension 3 and degree parameter 1, only seven variable
coefficients are needed, regardless of the number of successive actions.

The complete paper is [paper/gauge_chain.pdf](paper/gauge_chain.pdf), with
editable source [paper/gauge_chain.tex](paper/gauge_chain.tex).

## Proven bounds

For fixed dimension and degree parameter, counting exact ring operations:

| Operation | Worst-case time | New rope nodes |
| --- | --- | --- |
| Keep an old version, length, whole product | O(1) | O(1) handle |
| Whole-sequence frame action | O(1) | O(1) |
| Interval frame action | O(log(n+2)) | O(log(n+2)) |
| Point lookup, interval product | O(log(n+2)) | 0 |
| Replace, insert, delete | O(log(n+2)) | O(log(n+2)) |
| Split, concatenate, splice by a constant number of these | O(log(n+2)) | O(log(n+2)) |
| Enumerate all factors | O(n) | Output storage |

Queries can allocate temporary matrix/frame values and use a logarithmic
stack. They create no rope nodes. Both operands of concatenation remain
usable; concatenating a version with itself is supported. Matrices may be
singular, and arithmetic requires no division. These are per-operation
bounds, including under arbitrary persistent branching.

The asymptotic improvement concerns the specified bulk action: a representation
that materializes every changed factor can require linear work, even when
the total product remains unchanged. GaugeChain applies the same operation
to a whole version in constant structural work, or to a range in logarithmic
work. This is not a claim of a universal lower bound or a fastest general
matrix-product data structure. The paper identifies the classical ingredients
and the precise prior-art boundary.

## Run

Python 3.10 or newer is sufficient for the core library, examples, and tests.
There are no third-party Python dependencies in those components.

```bash
python3 src/demo.py
python3 examples/affine_drift.py
python3 scripts/run_validation.py
python3 scripts/probe_complexity.py
```

Run these commands from the `GaugeChain` directory. To regenerate the figures
and paper, use a Python environment with Matplotlib and a TeX installation
containing `pdflatex`, `lmodern`, `microtype`, `booktabs`, and the other ordinary
packages named in the source:

```bash
python3 scripts/render_results.py
python3 scripts/build_paper.py
```

The archive already contains the compiled paper, figures, CSV data, and
validation receipts, so plotting and TeX are optional for using the data
structure. Reproduction requires no network access once these dependencies
are installed.

## Minimal example

```python
import sys
sys.path.insert(0, "src")
from gauge_chain import Context, GaugeChain

ctx = Context(m=3, r=1, modulus=1_000_003)
a = ctx.matrix([[1, 2, 0], [0, 0, 0], [3, 1, 4]])  # singular is fine
v0 = GaugeChain.from_matrices(ctx, [a, a, a])
h = ctx.gauge({
    (0, 1): (2, 1),       # 2 + t
    (1, 2): (1, 3),       # 1 + 3t
    (0, 2): (4, 0, 2),    # 4 + 2t^2
})
v1 = v0.gauge(h)
left, right = v1.split(1)
v2 = right.concat(left)
answer = v2.range_product(0, 2)
assert v0.get(0) == a     # the old version is unchanged
v2.validate()
```

## API and semantics

`Context(m=3, r=1, modulus=1_000_003)` fixes one algebra. Use `modulus=None`
for integers, or any positive modulus for a residue ring; primality is not
required. `ctx.matrix(rows)` checks dimensions and normalizes entries.
`ctx.gauge(mapping)` accepts strict-upper matrix coordinates mapped to
polynomial coefficients in ascending degree. Missing entries are zero.
The diagonal is always one.

`Gauge.evaluate(t)`, `Gauge.shift(s)`, `Gauge.inverse()`, and
`Gauge.compose(after)` provide the frame algebra. **Composition order is
chronological:** `h.compose(k)` is the pointwise matrix product `h*k` and
represents applying `h` first, then `k` to a chain.

Build a chain with `GaugeChain.empty(ctx)` or
`GaugeChain.from_matrices(ctx, factors)`. Operations are:

- `len(v)`, `v.height`, `v.product`
- `v.get(i)` or `v[i]`; `v.range_product(l, u)`
- `v.gauge(h)`; `v.range_gauge(l, u, h)`
- `v.split(k)`; `v.concat(other)`
- `v.replace(i, matrix)`; `v.insert(i, matrix)`; `v.delete(i)`
- `iter(v)`; `v.to_list()`
- `v.validate()`; `v.storage_stats()` for diagnostics

All intervals are half open. An interval action uses coordinates **starting
at zero in the selected interval**. A transformation is evaluated in its
application-time coordinates: later insertion, slicing, or concatenation
preserves the previously transformed values. A new transformation uses the
new version's coordinates. The same `Context` object must be used for
versions and frames that will be combined.

`ctx.reset_stats()` resets instrumentation and `ctx.stats.snapshot()` returns
counts. Validation itself performs algebra and changes counters, so measure
an operation before calling `validate()`.

The mathematical tag has seven variable slots in the default case. The
generic implementation's `coefficient_count` and `tag_capacity` also count
the three fixed diagonal units, so their capacity is ten. It strips trailing
zero coefficients. It does not keep an action-history list.

## Artifact layout

| Path | Contents |
| --- | --- |
| `paper/gauge_chain.tex`, `paper/gauge_chain.pdf` | Full proof, comparisons, applications, experiments, references |
| `src/gauge_chain.py` | Exact generic implementation with deterministic persistent AVL balancing |
| `src/demo.py` | Core operations, singular factors, branching, compact self-concatenation |
| `examples/affine_drift.py` | Exact worked example of polynomial state-frame drift and a reset |
| `tests/independent_validation.py` | Independent eager-list and dense-algebra oracle |
| `tests/graded_moments.py` | Algebra-only checks of the optional graded-moment extension |
| `scripts/probe_complexity.py` | Structural counts and eager comparator |
| `scripts/render_results.py` | Rebuilds plots and paper result tables from measured data |
| `scripts/run_validation.py` | Runs and records validation and examples |
| `scripts/build_paper.py` | Two-pass LaTeX compilation with error checks |
| `artifacts/` | Exact CSV/JSON results and validation log |
| `research/` | Source audit, proof notes, independent review |

## Scope

The core is fully implemented and tested. The paper additionally proves a
finite graded-moment augmentation and a reverse-and-adjoint extension. The
former has a separate algebra check; neither is an extra core API method.
Ordinary reversal is not supported. Arbitrary frame functions, arbitrary
polynomial multipliers, and automatic gauge fitting are outside the interface.

The arithmetic bounds are not bit-complexity or numerical-stability claims.
Exact integer operands may grow. Logical lengths used with Python's `len`
must fit its platform size limit. Matrices and frames are immutable; mutable
instrumentation is not a concurrent statistics facility.

This is a research prototype, not a formally verified library or a port into
all Durable7 languages. The proposal and explicit-representation separation
are proved in the paper. A targeted literature review did not establish
world-first priority of the complete combination.
