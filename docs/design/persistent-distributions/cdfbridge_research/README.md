# CDFBridge

**Exact transport, stochastic order, and compact certificates between persistent distributions.**

Research draft prepared for Vladimir Reshetnikov, December 3, 2026.

Read **[the paper](paper/cdfbridge.pdf)** for the complete construction, proofs,
prior-art comparison, assumptions, and further research questions. Its LaTeX
source is `paper/cdfbridge.tex`; generated numerical text is in
`paper/validation.tex`.

## Main result

The structure stores nonnegative rational weights on fixed ordered coordinates.
Point assignment and interval multiplication create persistent versions in
O(log(n+1)) exact arithmetic/tree operations; a fork or global multiplication
costs O(1). For two versions descended from a common ancestor through k edits
in total, a comparison costs

```
O(1 + k log(1+n/k)), with O(1) at k=0.
```

It computes exact Wasserstein-1 distance, Kolmogorov distance, the integrated
squared CDF difference, first stochastic/convex/increasing-convex orders, and
a compact optimal transport potential with O(min(n,k+1)) affine pieces.
The potential supplies exact lower bounds for other pairs, even unrelated ones.

The design extends **RatioBridge**'s scalar/core sharing with geometric prefix
moments and zero-crossing refinement. Classical CDF transport formulas,
stochastic orders, dynamic KS, and persistence are explicitly credited. The
novelty claim concerns this operation bundle and its boundary-sensitive
comparison theorem. It is not a universal best-known dynamic-transport claim.

## Quick example

Run from this archive root:

```python
import sys
sys.path.insert(0, "code")
from cdfbridge import Arena, compare

arena = Arena(range(8))
p = arena.build(range(1, 9))
q = p.scale_interval(2, 6, 2)
index = compare(p, q)

assert str(index.w1) == "10/27"
assert str(index.ks) == "5/36"
assert str(index.cramer_squared) == "11/324"
assert index.w1_lower_bound(p, q) == index.w1
assert p.materialize() == tuple(range(1, 9))
```

Numbers are `int` or `fractions.Fraction`; floats are rejected. The property
`cramer_squared` means the integrated squared CDF difference, **not** Wasserstein-2
and **not** the usual empirical Cramér–von Mises statistic. Compare requires
versions belonging to the same `Arena` object. Forking means retaining another
reference to an immutable version; no `fork()` call is required.

## Reproduction

Python 3.10 or later is required. The structure and correctness suite need only
the standard library. Figure generation additionally needs Matplotlib; paper
compilation needs Tectonic or a working pdfLaTeX installation. Generated PDF
figures are included so that compiling the paper does not require Matplotlib.

```text
python3 reproduce.py
```

This runs the validation suite, regenerates the 95 workload rows and example,
regenerates the figures and validation insert, and compiles the paper. Options:

```text
python3 reproduce.py --skip-paper
python3 reproduce.py --skip-benchmarks --skip-figures
python3 tests/test_cdfbridge.py
python3 experiments/operation_counts.py
python3 scripts/make_figures.py
```

For LaTeX alone:

```text
cd paper
tectonic cdfbridge.tex
```

Alternatively run `pdflatex -interaction=nonstopmode -halt-on-error cdfbridge.tex`
twice in the `paper` directory.

## Recorded validation

The delivered run passed all 9 test methods:

| Check | Count |
| --- | ---: |
| Exact pair comparisons against a dense oracle | 2,497 |
| Individual spatial gap checks | 21,224 |
| Random branching updates | 800 |
| Historical version materializations rechecked | 1,608 |
| Additional unrelated-version certificate checks | 100 |
| Failures / errors | 0 / 0 |

For one interval edit, comparison visits grow from 39 at n=256 to 87 at
n=65,536. Both cases retain two potential pieces. These are measured structural
counts, not wall-clock speedups. Raw CSV/JSON and the validation transcript are
included under `experiments/`.

## Files

| Path | Purpose |
| --- | --- |
| `paper/cdfbridge.tex`, `paper/cdfbridge.pdf` | Complete paper and editable source |
| `paper/validation.tex` | Generated measured-results section |
| `code/cdfbridge.py`, `code/README.md` | Reference implementation and API |
| `tests/test_cdfbridge.py` | Independent dense-oracle and persistence checks |
| `experiments/operation_counts.py` | Reproducible structural measurements |
| `experiments/*.json`, `*.csv`, `*.txt` | Exact recorded results and transcripts |
| `scripts/make_figures.py`, `figures/` | Figure generation and PDF/PNG figures |
| `research/source_ledger.md` | Primary-source audit and model comparisons |
| `research/proof_audit.md` | Detailed proof review and corner cases |
| `reproduce.py` | End-to-end reproduction entry point |
| `MANIFEST.sha256` | Checksums of the delivered files |

## Limits

Coordinates are fixed and shared. Multipliers and weights are nonnegative.
Arbitrary unrelated versions can require linear comparison work. Semantic
equality, or a history of edits that cancel, does not by itself restore pointer
sharing. Rational bit lengths can grow: the proven bounds count exact arithmetic
operations and tree work, not constant-time arbitrary-precision arithmetic.
The prototype is standalone and has not been ported to or merged into Durable7.
The proofs are conventional mathematical proofs, supported by executable tests;
there is no Lean/Rocq formal-verification claim.

## Source snapshots

- Durable7: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.
- ProveIt: `0e684a2eb31dc5b1a17d55cbdcc00ba60ce1cbcf`.

Full source URLs and prior-art distinctions are recorded in the paper and ledger.
