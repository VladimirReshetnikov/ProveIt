# LikelihoodDAG

**Reusable likelihood-threshold queries and exact residual sampling on persistent distributions.**

Prepared for Vladimir Reshetnikov, December 3, 2026.

## Main result

Compile two distributions' distinct normalized comparison states once. Let `S` be the number of reachable states, `T <= S` the terminal-state count, and `n = 2**H` the coordinate universe.

| Operation | Structural / exact-arithmetic bound |
| --- | --- |
| Compile the pair, including reverse sampling tables | `O(S log(S+1))` with comparison dictionaries |
| Additional retained pair records | `O(S)` |
| Query `H(t) = sum_i max(P[i]-t*Q[i],0)` | `O(log(T+1))` |
| Draw coordinate with probability `max(P[i]-t*Q[i],0)/H(t)` | `O(log(T+1) + H)` |
| Point assignment or interval scaling | `O(H+1)` exact interning calls |
| Fork / global scaling | `O(1)` |
| Point value or interval mass | `O(H+1)` |

Sampling counts exact Bernoulli and uniform-integer draws as primitives. Integer bit costs are additional. The Python implementation uses exact `Fraction` keys and ordinary dictionaries; it does not implement the balanced dictionaries used for the deterministic lookup theorem.

If the pair has `r` proportional contiguous pieces, then `S = O(1 + r log(1+n/r))`. Repeated states can be much smaller than those pieces. Alternating raw arrays `[1,2,1,2,...]` and `[2,1,2,1,...]` have `n` contiguous likelihood runs but exactly `H+2` comparison states and two terminals.

Measured examples:

| Logical coordinates | States | Labelled edges | Terminals |
| ---: | ---: | ---: | ---: |
| 4,096 | 14 | 24 | 2 |
| 1,073,741,824 | 32 | 60 | 2 |
| 68,719,476,736 | 38 | 72 | 2 |
| 1,152,921,504,606,846,976 | 62 | 120 | 2 |

These are compressed inputs built by repetition, not explicitly read arrays. The large contiguous-traversal counts are analytic comparators, not timed executions.

## Contribution and prior work

The proposal is a particular persistent distribution-pair index: normalized pair-state compilation, a terminal likelihood spectrum, reusable reverse occurrence tables, and a threshold-selection directory. It answers new thresholds without constructing a separate residual array.

Weighted decision diagrams, normalized Apply caching, likelihood spectra, alias sampling, reverse conditional flow, and compilation reused for sampling are established. The paper credits them. The scoped improvement is in the combined interface and its complexity in `S`, especially relative to coordinate scanning and the supplied RatioBridge's contiguous occurrence representation. We do not claim worldwide priority or superiority to all decision-diagram algorithms.

See `SOURCE_REVIEW.md` for the boundary and `paper/likelihooddag.pdf` for proofs.

## Contents

- `paper/likelihooddag.tex`, `paper/likelihooddag.pdf`: complete paper.
- `paper/figures/`: standalone PDF/PNG figures.
- `src/likelihooddag.py`: exact implementation, using only the Python standard library.
- `tests/test_likelihooddag.py`: exhaustive small-model, persistence, and alias checks.
- `tests/test_execution_law.py`: symbolic execution of the real sampler's random choices.
- `scripts/verify.py`: validation gate and additional breakpoint audit.
- `scripts/run_experiments.py`: structural experiments and optional figures.
- `scripts/build_paper.py`: compile with Tectonic or latexmk.
- `scripts/example.py`: executable quick start.
- `results/`: CSV data, JSON summaries, and the observed test log.
- `SOURCE_REVIEW.md`, `VALIDATION.md`: prior work and verification details.
- `SHA256SUMS.txt`: delivered-file hashes, excluding the manifest itself.

## Reproduce

Python 3.10 or newer is sufficient for the implementation and tests. No third-party package is required for them.

From the archive root:

```bash
python3 scripts/example.py
python3 scripts/verify.py
python3 scripts/run_experiments.py
python3 scripts/build_paper.py
```

Plot regeneration additionally uses `matplotlib`. Without it, exact CSV/JSON/TeX results are still generated. Delivered figures are included.

The paper builder prefers Tectonic, otherwise `latexmk -pdf`. The supplied PDF was compiled successfully with Tectonic. A complete LaTeX installation with the listed source packages can also compile it from `paper/`.

## Example

```python
from fractions import Fraction
from random import Random
from src.likelihooddag import Arena, LikelihoodIndex

arena = Arena()
p = arena.repeat(arena.build([1, 2]), 29)
q = arena.repeat(arena.build([2, 1]), 29)
pair = LikelihoodIndex(p, q)  # Raw roots normalized separately.
assert pair.h(1) == Fraction(1, 3)
assert pair.stats["states"] == 32

coordinate = pair.sample(1, Random(17))
assert 0 <= coordinate < 2**30 and coordinate % 2 == 1

new_p = arena.assign(p, 17, Fraction(7, 3))
another_pair = LikelihoodIndex(new_p, q)
assert pair.h(1) == Fraction(1, 3)  # Old pair remains valid.
```

## API

### Arena

- `build(values)`: length is a positive power of two; weights are nonnegative.
- `leaf(value=1)`, `zero(height)`, `uniform(height,value=1)`.
- `join(left,right)`: equal-height blocks in the same arena.
- `repeat(weight,levels)`: double the block `levels` times.
- `scale(weight,factor)`: nonnegative whole-array scale.
- `scale_range(weight,lo,hi,factor)`: half-open index interval.
- `assign(weight,index,value)`.
- `get(weight,index)`, `range_mass(weight,lo,hi)`.

A non-power-of-two universe can be padded with zeros; callers must preserve padding on updates. Handles expose `core`, `height`, `total`, and `length`. Forking retains another reference. Pair inputs need the same arena and height. Independently built proportional arrays in one arena share their core; foreign arena IDs are never interchangeable.

### Pair index

- `LikelihoodIndex(p,q)`: each raw root must have positive total.
- `h(t=1)`: exact threshold mass.
- `sample(t=1,rng=None)`: original coordinate from the normalized positive residual.
- `stats`: state/edge/terminal counts and other diagnostics.
- `last_sample`: diagnostic counts from the latest draw.

An empty residual raises `ValueError`. Thresholds are nonnegative. The default RNG is `random.SystemRandom`; examples use seeded `random.Random`. The mathematical law assumes unbiased primitive draws.

Marginal sampling is `pair.sample(0)`. A marginal-only index is `LikelihoodIndex(p,p)`, which has one state.

Homogeneous aggregation and Bayes-risk formulas are proved extensions. The minimal prototype exposes the central two threshold methods; the derived operations are not additional named public methods.

## Practical limits

1. `S` can be linear in `n`, and can be exponential in source DAG size because relative-mass parameters differ.
2. Sharing depends on conditional structure and coordinate order.
3. A small interval frontier can retain fewer records.
4. Rational bit lengths grow. `max_fraction_bits` covers selected stored pair scalars, excluding source scalars, temporaries, and later query parameters.
5. Exact random primitives use variable fair-bit counts. There is no candidate-coordinate rejection loop proportional to `1/H(t)`.
6. The arena is append-only, with no reclamation or concurrent mutation.
7. Python recursion limits exceptionally tall compressed inputs. Universes through `2**60` at modest height were tested.
8. `last_sample` is mutable diagnostic state; represented arrays and compiled probabilities are unchanged.
9. This is a research reference, not a nine-language Durable7 port or proof-assistant development.

## Verification outcome

The delivered gate passed **15 test methods**, including **289 exhaustive distribution pairs**, **160 branching edits**, and symbolic execution of actual sampler control flow. An additional audit checked **80 rational pairs at 1,027 breakpoint/interior thresholds**, including **943 positive residual probability laws**.

An unrelated `n=4096` fixture produced all **8,191** comparison-tree states. This lack of compression is reported alongside the favorable examples.

