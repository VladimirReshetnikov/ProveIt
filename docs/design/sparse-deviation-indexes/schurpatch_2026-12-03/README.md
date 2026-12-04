# SchurPatch

**Exact persistent covariance and resistance queries after sparse local edits.**

Read [the paper](paper/schurpatch.pdf) or [its LaTeX source](paper/schurpatch.tex).

SchurPatch preprocesses a fixed symmetric positive-definite matrix whose
off-diagonal nonzero pattern is a connected tree. Each retained version can
have additional couplings and other local changes. Let **k count the currently
different unordered matrix entries**, rather than historical edits.

| Operation or resource | Worst-case arithmetic/word bound |
|---|---:|
| Assign one symmetric entry, or atomically change a symmetric block on up to two vertices | O((k+1)^2) |
| Query any inverse/covariance entry | O(log(k+2)) |
| Query a covariance contrast or transfer contrast | O(log(k+2)) |
| Read determinant; retain/fork a version | O(1) |
| New storage per effective accepted edit | O((k+1)^2) |
| Shared baseline preprocessing and storage | O(n log(n+1)) |

The generic core has at most 4k+1 vertices. A covariance query reads at most
four entries of its dense inverse; a contrast reads at most sixteen.
Restorations remove current deviations, and updates may start from any
retained historical version.

## Applications

The electrical adapter represents a connected graph as L + e_root e_root^T.
For **q current conductance deviations from a positive weighted tree**, it gives
O((q+1)^2) edits and O(log(q+2)) exact effective resistance, voltage, and
specified-edge-current queries. Baseline-tree edges can be deleted when the
remaining graph stays connected. The weighted spanning-tree enumerator is an
O(1) read. An uncommitted single-edge experiment takes O(log(q+2)).

The generic interface supports covariance scenarios for Gaussian tree
models with additional pairwise couplings. Mixed-sign baseline couplings,
non-diagonally-dominant SPD baselines, and singular or indefinite update blocks
are allowed when the complete resulting matrix is SPD.

## Precise improvement and research status

The proved improvement is over **specified comparator implementations**:

- Explicitly updating an n-by-n inverse takes Theta(n^2) work and version space.
  SchurPatch uses O((k+1)^2), with logarithmic rather than constant query time.
- Explicit dense Woodbury evaluation takes Theta(k^2) query work in the regime
  with Theta(k) deviation coordinates, while retaining quadratic update work.
  SchurPatch's two-coordinate boundary readout reduces that query to O(log(k+2)).

The paper credits established tree elimination, Gaussian conditional structure,
Schur complements, inverse updates, LCA algorithms, and persistence. The proposed
contribution is the combined fully persistent, current-support contract. A
focused literature search did not locate that same contract; this does not
establish first-in-literature priority or optimality.

Full proofs, an independently implemented exact test oracle, and a separate
model-assisted proof review are included. This artifact has not undergone
external peer review or proof-assistant formalization.

## Quick start

Python 3.10 or newer; the core, tests, and counting experiment use only the
standard library. From this directory:

    python3 examples.py
    python3 tests/test_schurpatch.py --json results/test_results.json
    python3 experiments/operation_counts.py

Add src to PYTHONPATH to use it elsewhere:

    from fractions import Fraction
    from schurpatch import ElectricalVersion

    base = ElectricalVersion.from_tree(
        9, [(i, i + 1, 1) for i in range(8)])
    scenario = base.with_conductance(0, 8, 1)

    assert base.resistance(0, 8) == 8
    assert scenario.resistance(0, 8) == Fraction(8, 9)
    assert scenario.spanning_tree_weight == 9
    assert scenario.restore_edge(0, 8).index.k == 0

For generic SPD matrices:

    from fractions import Fraction
    from schurpatch import TreePrecision

    prior = TreePrecision(
        diagonal=[2, 3, 2],
        edges=[(0, 1, -1), (1, 2, -1)],
    ).empty()
    observed = prior.add_block([2], [[4]])
    coupled = observed.add_block([0, 2], [[1, -1], [-1, 1]])

    assert prior.covariance(0, 2) == Fraction(1, 8)
    assert coupled.covariance(0, 2) == Fraction(1, 12)
    assert coupled.determinant == 48

An invalid update raises NotPositiveDefinite without modifying its source.

## Exactness and scope

Default arithmetic is fractions.Fraction. Supply integers, Fraction instances,
or exact strings such as "0.1" when decimal exactness matters. A Python float
is converted to its exact binary value.

The theorem counts exact arithmetic operations. It does not promise fixed-size
numerators/denominators or constant bit cost. Optional exact=False is
experimental: baseline products may overflow/underflow and inverse updates
may lose accuracy. The baseline object is shared and must be read-only.

The baseline tree and vertex set are fixed. A single current version's space
differs from the sum of all retained versions. For only tree-preserving changes,
more specialized dynamic-tree inference can have faster updates.

## Verification

The supplied results/test_results.json records:

- 12 test groups passed.
- 9,560 inverse entries and 9,560 covariance contrasts matched independent
  dense calculations.
- 495 bilinear contrasts and 165 determinants matched.
- 119 accepted and 18 rejected updates were checked.
- 21 historical snapshots were rechecked.
- 50 electrical networks were checked by spanning-tree enumeration.
- 125 hypothetical resistance results were checked.

The operation-count CSV includes both disjoint and overlapping shortcuts,
baseline sizes 256 through 16,384, and up to 32 changed edges. These are
structural experiments, not optimized production throughput claims.

## Build the paper

Prebuilt figures and the compiled PDF are included. To regenerate plots
(optional, requires Matplotlib):

    python3 experiments/make_figures.py

Compile with either:

    cd paper
    tectonic schurpatch.tex

or, with a complete conventional LaTeX installation:

    cd paper
    latexmk -pdf -interaction=nonstopmode -halt-on-error schurpatch.tex

The delivered PDF was compiled with Tectonic and visually reviewed.

## Contents

- paper/: LaTeX, PDF, bibliography, plot assets.
- src/schurpatch.py: exact reference implementation.
- tests/: independent dense and enumerative verification.
- experiments/: reproducible count and plot scripts.
- results/: observed test reports and CSV data.
- docs/related_work.md: checked primary sources and novelty boundary.
- docs/proof_review.md: separate model-assisted mathematical/code review.
- docs/source_provenance.md: pinned repository inputs and scope.
- examples.py: exact electrical and Gaussian examples.

