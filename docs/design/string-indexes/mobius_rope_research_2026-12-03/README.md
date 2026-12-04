# MöbiusRope

**Exact projective matching with three-token boundary repair**

Research prepared for Vladimir Reshetnikov, December 3, 2026.

## Start here

- Paper: **paper/mobius_rope.pdf**
- Complete LaTeX source: **paper/mobius_rope.tex**, with **paper/evaluation.tex**
- Exact fast static index: **code/static_index.py**
- Persistent editing prototype: **code/rope.py**
- Reproduce all correctness checks: **python3 code/verify_all.py**

The archive is self-contained for reading and rebuilding the paper. Python
correctness checks and benchmarks use the standard library. Regenerating the
figure requires Matplotlib; prebuilt PDF and PNG figures are included.

## The design

Two sequences match projectively when one invertible fractional-linear map

    x -> (a*x + b)/(c*x + d)

takes every source value to its aligned target. Coordinates are projective
points, so infinity and denominator-zero images are supported.

The encoding stores the three most recently seen distinct values. A token is
a repeat rank, a fresh-value marker, or a cross ratio. Only the first
appearances of the first three distinct values of the right operand can
change at a concatenation. The exact number of changes is

    r(A) + r(B) - r(AB),  r(X) = min(3, number of distinct values in X).

The repair locations may be far apart. The paper proves completeness of the
encoding, the exact repair identity, a persistent compiler, a frozen index
with at most three ordinary LCE calls per query, and registration applications.

The nearest predecessor is ProveIt's affine_tracks manuscript. Its recent-frame
architecture and explicit projective-extension question are credited. This
work treats the projective line. Cross ratios, moving frames, suffix arrays,
RMQ, dynamic-string indexing, and bounded-violation search are established
ingredients. The novelty claim concerns the proposed encoding and reductions;
the literature review does not certify worldwide priority.

The construction is uniform in field cardinality. A fixed small finite field
also permits enumeration of its constant-size projective group. This design
avoids that field-size-dependent enumeration and extends to infinite fields
in the exact algebraic model.

## Proven theory versus executable implementation

| Component | Delivered behavior | Complexity status |
|---|---|---|
| projective.py | Exact rational/prime-field algebra, encoding, witnesses, independent direct oracle, complete small-group enumeration | Semantic and algebraic reference |
| rope.py | Immutable AVL versions; split/join/splice, arbitrary forks, interval projectivities, reversal, forward/reverse repair | Logarithmic editing implemented; exact token LCP scans in the worst case |
| static_index.py | Deterministic suffix array, Kasai LCP, linear-space blocked RMQ, slice reset, LCE, witness recovery | Implements actual O(n log n) build, O(n) words, O(1) frozen queries |
| registration.py | Fixed-map LCP, small failure certificates, bounded-outlier search, persistent original-index tracking | Polynomial state bound implemented; runtime inherits the prototype's scan-based LCP |

**The O(1) dynamic whole-version comparison and O(log H) dynamic slice-query
bounds require the exact persistent-string backend of Gawrychowski et al.,
Optimal Dynamic Strings (SODA 2018). That backend is not implemented here.**
The paper supplies its interface and the reduction. Randomness in that
theoretical backend affects running time, not answer correctness.

The frozen index is exact, deterministic, and independent of that backend.
No fingerprints or floating-point arithmetic are used for matching.

## Main theoretical bounds

The model counts exact unit-cost field operations and word operations.
Field representation and symbol-ordering assumptions are explicit in the
paper. Rational bit complexity includes coefficient growth.

| Operation | Bound |
|---|---|
| Core persistent edits, split/join, splice | O(log H), with the dynamic backend's high-probability runtime guarantee |
| Interval projectivity or reversal | O(log H), same qualification |
| Whole projectivity or reversal | O(1) |
| Whole projective equivalence/LCP and witness | O(1), using the theoretical backend |
| Dynamic arbitrary-offset projective LCE | O(log H), same qualification |
| Frozen arbitrary-offset projective LCE | O(1) deterministic after O(n log n) build and O(n) words |
| Minimum partition into s aligned projective pieces | O((s+1) log H) dynamic; O(s+1) frozen |
| At most k aligned outliers under one projectivity | O((k+1)^4 log H), using the theoretical backend |

H includes maximum expanded length, total explicit input, and the operation
history. Composite-query work is charged to its generated core operations.
The joint lower bound concerns the maximum of split, concatenate, and equality
in a growing-field cell-probe model.

## Small example

From the top-level directory:

    python3 code/demo.py

Python API example:

    import sys
    sys.path.insert(0, "code")
    from projective import PrimeField, transform
    from rope import MobiusRope
    from static_index import StaticProjectiveLCE

    field = PrimeField(101)
    data = (None, 0, 1, 2, 2, 0, 7)  # None is infinity.
    matrix = (2, 1, 1, 1)
    image = transform(data, matrix, field)
    arena = MobiusRope(field)
    original = arena.make(data)
    recalibrated = arena.act(original, matrix)
    assert arena.equal(original, recalibrated)
    assert arena.values(original) == data
    frozen = StaticProjectiveLCE([data, image], field)
    length, recovered = frozen.matching_prefix(0, 0, 1, 0)
    assert length == len(data)
    assert transform(data, recovered, field) == image

## Reproduce validation and measurements

Python 3.10 or newer is required; recorded runs used Python 3.12.

    python3 code/verify_all.py
    python3 code/benchmark_updates.py
    python3 code/benchmark_static.py --output-dir results
    python3 code/generate_report.py

The verification script runs sequentially and writes logs. Registration is
the slowest suite because it compares decisions with the whole projective group.

Recorded checks include 4,013 exhaustive words, 55,965 exact seam-count cases,
116,281 frozen comparisons against all projectivities of the small field,
25,000 contextual finite-field and 4,489 rational slice comparisons,
402,240 RMQ checks, 2,400 static witnesses, 1,600 branching rope operations,
44,529 bounded-outlier decisions, and 16,859 infeasibility certificates.

Timings concern the frozen Python index and an independent direct Python
verifier. Build cost is included. They are workload demonstrations, not
production performance claims or measurements of the unimplemented backend.

## Rebuild the PDF

With a standard LaTeX installation, from the paper directory:

    latexmk -pdf -interaction=nonstopmode -halt-on-error mobius_rope.tex

Alternatively:

    tectonic mobius_rope.tex

The supplied PDF was built with Tectonic using cached standard LaTeX resources.
The source uses no custom local fonts. Regenerate evaluation.tex only when
incorporating new measurements.

## Contents

- paper/: manuscript, evaluation section, compiled PDF.
- code/: implementation, independent oracles, tests, demo, reproduction scripts.
- results/: recorded case counts, timings, CSV files, validation summary.
- figures/: exported benchmark figure in PDF and PNG.
- notes/: pinned repository review and independent proof/prior-art notes.
- verification/: static-index and compiler review.
- SHA256SUMS.txt: file checksums, excluding the checksum file itself.

No changes were made to the referenced GitHub repositories.
