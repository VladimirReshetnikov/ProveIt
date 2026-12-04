# Dynamic Hamming shells

Read **hamming_shells.pdf** for the algorithms and proofs. Its source is **hamming_shells.tex**. All Python files use the standard library. Run the examples and tests from the directory containing this file with Python 3.10 or later.

## Try a radial update

```python
from epoch_index import EpochRadialIndex

cube = EpochRadialIndex(3)
cube.add_profile(0b000, [0, 2, 0, 0])   # Add 2 at each point one bit from 000
cube.add_point(0b111, 3)
assert cube.histogram(0b011) == [0, 7, 0, 2]
assert cube.weight(0b111) == 3
```

A profile entry is weight **per vertex** at that distance. A histogram entry is **total weight** at that distance. Signed integer and Fraction inputs are supported. Each update and each read can choose a fresh center. For the example, the three vertices one step from 011 carry weights 2, 2 and 3.

## Maintain the pair-distance distribution

```python
from pair_distribution import PairDistribution

pairs = PairDistribution(3)
pairs.add_profile(0, [0, 2, 0, 0])
pairs.add_point(7, 3)
assert pairs.ordered_pairs() == (21, 0, 60, 0)
assert pairs.ordered_pairs_at(2) == 60
```

This distribution counts ordered pairs and includes each point paired with itself. Its sum is the square of the total mass.

## Reproduce the results

```sh
python3 -B -m unittest discover -v
tectonic hamming_shells.tex
```

A full TeX Live installation can also compile the source with two runs of `pdflatex hamming_shells.tex`. The archived verification log records the suite used for this release.

| File | Purpose |
| --- | --- |
| tensor_transform.py | Six-bit rank-one and residual factors, balanced orientation, implicit enumeration and deterministic trie storage of intermediate cells |
| radial_index.py | Exact polynomial interpolation, Hamming shell intersection numbers, shared profile channels, and the balanced coordinate-split comparator |
| epoch_index.py | Primary index with the six-bit transform by default, a deterministic work schedule, and incremental epoch rebuilding |
| pair_distribution.py | Constant-time access to one entry in the global ordered-pair distribution |
| hole_repair.py | Deterministic finite repair certificate over the prime field of order 65,537 |
| test_*.py | Differential and identity checks, including interrupted rebuilds, partial last blocks, special interpolation nodes, and translated copies |

The primary index chooses its epoch length from the update list bound. Supply `epoch_length` to explore cache rotations or `backend=SplitDistanceTransform` (imported from `radial_index`) for the comparison implementation. The code implements the binary interface. The paper proves the fixed-larger-alphabet extension separately.

## Interpretation

The operation exponent is measured in the Boolean universe size, N = 2^d. The comparison is with an explicit square-root index for the same update and query. The table in the paper counts scalar transform cells. Wall-clock time also includes the profile channels, exact arithmetic, memory management and cache rebuilding. The Python program provides a reproducible reference for these operations.

The six-bit parameter comes from the circuit work of Alman, Guan and Padaki. Separate contributions in the paper include lifting it to translated radial updates with near-linear space and a finite interpolation theorem for repairing missing endpoints of invariant transforms. The ProveIt web catalog supplies the assumption used for the fixed-linear-cell lower bound. Full references and the precise comparison with earlier repair theorems appear in the paper.
