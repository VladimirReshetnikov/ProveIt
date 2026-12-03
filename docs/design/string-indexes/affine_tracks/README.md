# Affine equivalence in editable point sequences

The ten-page paper is in `affine_tracks.pdf`. Its standalone LaTeX source is `affine_tracks.tex`.

## Run the example

With Python 3.10 or newer, run the following from this directory. All Python code uses the standard library.

```sh
python example.py
```

The example changes the coordinate frame of a 16-point trajectory over the field of 101 elements and corrupts two correspondences. The original persistent version remains available. The static registration query recovers the original offsets 3 and 12.

## Implementations

| File | Operations |
| --- | --- |
| `affine_rope.py` | Persistent coordinates and exact code symbols, split, concatenation, subrope, replace, invertible affine range update and affine LCP. Intervals are zero-based and half-open. |
| `static_index.py` | A deterministic suffix-array and range-minimum index over encoded tracks. Affine longest common extension uses at most dimension plus two raw extension queries. |
| `applications.py` | Minimum affine segmentation and a conflict-certificate algorithm for discarding at most k aligned outliers. |
| `robust.py` | Basis sampling and partial-map verification on persistent tracks. |
| `frozen_consensus.py` | Static bounded-outlier queries on arbitrary aligned windows. Prepares its own coordinate summaries and frozen extension index. |

Callers use one common positive dimension and prime modulus. Python performs exact modular arithmetic. The cost analysis counts word operations on fixed-dimensional data. The reference AVL rope has logarithmic structural edits. Its whole-handle LCP scans the two token streams. The theorem's constant-time dynamic LCP uses the published Gawrychowski–Karczmarz–Kociumaka–Łącki–Sankowski backend. The frozen index implements the deterministic static LCE and bounded-outlier algorithms from the paper.

## Reproduce the checks

```sh
python verify.py
python check_static.py
python verify_applications.py
python check_robust.py
python check_frozen_consensus.py
python check_distance.py
python benchmark.py
```

Keep assertions enabled. `verification.txt` records the checks and example output. `benchmark.txt` gives one timing run for positive, scalar, finite-field matches. The scripts include independent affine-group enumeration, homogeneous row-space comparison, literal code reconstruction, range-minimum and suffix-sorting checks, branching version histories, bounded-outlier verification, and breadth-first search on the orbit edit graph. The group enumeration checks cover particular small dimensions and fields. The general guarantees follow from the proofs.

## Rebuild the paper

Use a LaTeX distribution with pdfLaTeX, Latin Modern, microtype, amsmath, amsthm, amssymb, titlesec, fancyhdr, geometry, booktabs, array, tabularx, xcolor and hyperref.

```sh
pdflatex -halt-on-error affine_tracks.tex
pdflatex -halt-on-error affine_tracks.tex
```

The bibliography and link targets are embedded in the source. The paper identifies the catalog input for the near-linear distance-estimation corollary.
