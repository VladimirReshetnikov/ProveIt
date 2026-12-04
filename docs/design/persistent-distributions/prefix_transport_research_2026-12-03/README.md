# PrefixTransport

**Exact distribution geometry from shared persistent prefixes.**

Prepared for Vladimir Reshetnikov, 3 December 2026.

Read `paper.pdf`; its main LaTeX source is `paper.tex`. This package contains
the complete paper, an exact rational reference implementation, independent
checks, structural experiments, figures, and a source/provenance record.

## Main result

Maintain nonnegative weights at `n` fixed, strictly increasing coordinates.
Any retained version can be edited. Point assignment and interval
multiplication take **O(log(n+1)) worst-case time and fresh space**;
forking, totals, and whole-vector multiplication take **O(1)**.

For two positive-total versions obtained through **k point assignments or
range multiplications in total from a common version**, one query computes
the following exactly in

```text
O(1 + k log(1 + n/k))
```

arithmetic operations (O(1) at k=0, and O(n) when k>=n):

- Wasserstein-1 transport cost.
- Kolmogorov–Smirnov distance.
- Squared CDF L2 distance, integrated over the coordinate line.
- Squared energy distance, twice the preceding quantity.
- Signed CDF integral, equal to the difference of means.
- Expected absolute difference of independent draws from the two versions.
- An optional optimal Kantorovich dual potential in O(min(n,k+1)) slope runs.

The comparison needs neither the common ancestor nor the history log. Its
intrinsic cost is determined by actual structural sharing and by crossing
searches in disjoint shared blocks. The theorem is unconditional.

## Why it helps

One interval scale can change a linear number of normalized probabilities.
The new comparison still uses a small shared-node traversal. On a shared
proportional block the CDF difference is `c + alpha * local_prefix`. It is
monotone. Cached prefix moments evaluate constant-sign transport and squared
CDF loss; a strict zero crossing needs just one tree descent. A global
sign-change argument keeps all descents within the stated bound.

The comparison baseline is the **Theta(n) exact scan on an already sorted
common support**, without charging for sorting. The improvement is
asymptotic when k=o(n). This is a scoped proposed construction, not a claim
of established publication priority or universal optimality. The paper
acknowledges incremental KS, ScaleSampleTree, RatioBridge, and cactus
transport sensitivity and explains their different interfaces.

## Quick example

```python
from fractions import Fraction as Q
from prefix_transport import PrefixTransport

index = PrefixTransport(range(8))
base = index.build([1] * 8)
a = index.scale(index.scale(base, 0, 2, 2), 6, 8, 2)
b = index.scale(base, 2, 6, 2)
answer = index.compare(a, b)

assert answer.w1 == Q(2, 3)
assert answer.ks == Q(1, 6)
assert answer.cdf_l2 == Q(1, 12)
assert answer.energy_squared == Q(1, 6)
assert index.values(base) == (1,) * 8  # The ancestor remains intact.
```

Run `python3 code/example.py` from this directory, or add `code/` to the
Python import path. Detailed API documentation is in `code/README.md`.

## Reproduce

Python 3.10+ and its standard library suffice for all exact checks and
structural experiments:

```sh
python3 reproduce.py
```

This runs the test suite, example, and large experiments and writes
`results/reproduction.log`, JSON reports, CSV measurements, and
`results_section.tex`. The delivered run has **15 passing tests**:
1,515 exact oracle comparisons, 1,516 dual-certificate checks, 2,400 edits
from retained versions, 282 invariant checks, and 4,881 prefix/range-mass
checks. A further 19 large experiment comparisons pass independent scans
and certificate checks.

Regenerating the already included figures requires Matplotlib and NumPy:

```sh
python3 reproduce.py --figures
```

Rebuild the paper with a standard TeX Live installation:

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The convenience option `python3 reproduce.py --figures --pdf` runs both.

## Structural measurement

Three broad interval edits changed **all 65,536 normalized probabilities**
in the largest dense experiment. The query used **119 synchronized visits
and 27 crossing-evaluator visits**, a total of **146 counted visits**,
and emitted **two dual slope runs**. The direct scan processes 65,535 gaps.
These are structural counts, not elapsed-time or hardware speedup claims.

The negative control is equally important: separately built identical
positive arrays of length 1,024 used 2,047 synchronized visits. Numerical
equality is exact, but does not by itself provide a shared-node certificate.

## Scope

- Coordinates are fixed. Weights are atomic masses at those coordinates.
- Inputs use exact integers or `Fraction`; arithmetic bit costs are additional
  to the theorem's structural operation counts.
- Zero weights and zero-total containers are allowed. Normalized comparisons
  require two positive totals.
- Same-position `copy_range` is implemented in O(log n), but an arbitrary
  unrelated source copy does **not** count as one edit in the k-history
  theorem. The general structural-frontier bound remains valid.
- The certificate is a compact optimal dual potential, not a materialized
  transport plan. Expanding a plan or all leaf values can require linear work.
- The generic higher-degree, piecewise-polynomial, and pooled-reference
  extensions are proved in the paper but are not exposed as generic APIs.
- This is a reference implementation, with no proof-assistant verification
  claim and no production Durable7 port.

## Files

| Path | Contents |
|---|---|
| `paper.tex`, `references.tex`, `results_section.tex`, `paper.pdf` | Complete paper and compiled PDF |
| `code/prefix_transport.py` | Immutable core, exact queries, scan oracle, dual verifier |
| `code/test_prefix_transport.py`, `code/example.py` | Exact checks and worked example |
| `code/experiments.py`, `code/make_figures.py`, `reproduce.py` | Reproduction and plotting |
| `results/` | Executed reports, CSV data, and transcript |
| `figures/` | Vector PDF and PNG figures |
| `verification/` | Independent proof/claim reviews and final resolutions |
| `CLAIMS.md` | Precise guarantee and implementation boundary |
| `SOURCES.md`, `sources.json` | Bibliography and pinned repository provenance |
| `SHA256SUMS` | Integrity hashes for package files |

No remote repository changes were made for this standalone delivery.
