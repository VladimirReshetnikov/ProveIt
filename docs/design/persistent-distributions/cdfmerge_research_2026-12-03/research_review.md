# CDFMerge: independent research and implementation review

This is an independent reasoning and executable review, **not a formal proof
certification or a guarantee of research priority**. The reviewed implementation
was `src/cdfmerge.py`, SHA-256
`146da88de6c22c1705729e17e7d8ca344484508d6b8a79d9552b5f3ada9a23ed`.

## Findings

No correctness defect was found in the reviewed implementation. Its ordinary
immutable core/scale representation is closed under merging, and its optional
quantile objective uses the correct local prefix integral. The two potential
shortcuts described below would be incorrect; the current code explicitly
avoids both.

### 1. A switch atom needs a CDF difference

At a leaf, the correct output mass is
`G(outgoing CDF vector) - G(incoming CDF vector)`. Reusing the atom of the
input selected at the outgoing endpoint can give the wrong answer.

For example, for three equally weighted inputs, consider incoming CDF values
`(1/10, 1/5, 3/10)` and outgoing values `(2/5, 1/4, 7/20)`. The median
CDF jumps from `1/5` to `7/20`, so its atom has mass `3/20`. The input
selected at the outgoing endpoint has an atom of only `1/20`.
`rec` computes the aggregate difference explicitly before returning a leaf.

### 2. Matching selected identities at the endpoints is insufficient

On a common core with local prefix parameter `H` in `[0,1]`, let the three
CDF paths be

```
L0(H) = 2/5 + H/5
L1(H) = 3/10 + H/2
L2(H) = 1/2.
```

The median is `L0` at both endpoints. At `H=2/5`, the values are
`(12/25, 1/2, 1/2)`, and the median is `1/2`, rather than `L0=12/25`.
All slopes are nonnegative and the paths stay in `[0,1]`.

The implementation instead requires equality of the **complete** endpoint
permutations, sorted by `(CDF value, fixed input index)`. For every pair of
paths, their difference is affine in `H`. Agreement of their weak order at
both endpoints implies agreement throughout the interval. The fixed index
rule makes ties deterministic, including equality plateaus. Thus the selected
quantile input, or the OWA coefficient vector, is valid throughout an accepted
block.

## Representation and normalization

The root of each positive-total input is normalized by changing its scalar.
Its immutable core identity is preserved. At a common block, zero-mass input
handles can safely be ignored when choosing the common core: their effective
profile and slope are zero. Their entering CDF values still participate in the
ordering and objective.

For a stable common block, the output scale is the selected input scale for a
quantile, or the rank-weighted sum of input scales for an OWA. For a recursive
block, `_join` constructs an ordinary core with exact mass and first spatial
moment. No symbolic merge expression remains in the output. Subsequent point
assignments, range multiplications, prefix queries, and mass selection therefore
use the same ordinary tree operations as on built versions.

The arena has strictly increasing coordinates and position-specific unit
leaves. Padded positions have zero effective mass. These details are necessary
for the geometry cache and for the final zero-length gap.

## Optional quantile objective

Let a node cover coordinates with indices `[l,r)`. Set
`x_right = x[min(r,n-1)]`, and let `M` and `Q` be the common core's mass
and first spatial moment. If `H_i` is its inclusive local prefix mass after
coordinate `i`, then

```
sum_i (x[i+1]-x[i]) H_i = x_right M - Q,
```

where the final gap is zero and the sum is restricted to this node's gaps.
This follows by reversing the sum: each atom at `x[t]` contributes its mass
times `x_right-x[t]`. Negative or nonuniform coordinates do not alter the
identity.

For a stable quantile selection `s`, each difference from the selected CDF is
`(C_j-C_s) + (a_j-a_s)H`. Its sign is fixed by the complete order. Hence the
weighted pinball loss is an affine function `A+B H`, and its block integral
is exactly `A (x_right-x[l]) + B (x_right M-Q)`. The implementation computes
these two coefficients directly. It uses outgoing CDFs for leaf gaps, as
required by the right-continuous atomic CDF convention.

If every input profile in a block has zero mass, entering CDFs may still differ.
The implementation retains the constant loss over that block. The slope is
zero even if the arbitrarily chosen zero-scaled source core has nonzero raw
mass. This prevents a silent loss of objective contributions on empty regions.

Reported importance weights are normalized to sum to one. At quantile `1/2`,
twice the reported pinball objective is the weighted sum of W1 distances to
the result. The optional objective is deliberately unavailable for OWA:
an OWA value can cross an individual input CDF inside a block even when the
inputs' mutual order is fixed, so the quantile sign argument would not apply.

## Complexity scope

For a fixed number of inputs, the edit-sensitive bound requires that the
inputs descend from a common ancestor by the counted point assignments and
range multiplications. It is not valid to charge an arbitrary previous merge
as a single such edit. A merged result may itself serve as the common ancestor
for subsequent counted edits. Independently of ancestry, correctness and
ordinary persistent closure still hold.

There are O(k) edit-boundary cells. Within each non-singleton cell every input
profile is a scalar multiple of the ancestor profile, so each pairwise CDF
order changes at most once; assigned singleton cells contribute at most one
change per pair as well. For fixed input count this gives O(k) order-change
leaves. A shared but unstable node contains one of those changes; a structurally
unshared node is charged to an edit boundary path. The union of these paths
gives the claimed entropy-style `O(1+k log(1+n/k))` traversal bound, saturated
by the full tree size. Exact rational arithmetic costs are separate from this
arithmetic-operation bound.

## Independent executable probes

A separate dense CDF oracle was used for 1,400 exact cases: 1,120 quantile
constructions with objective evaluation and 280 OWA constructions. Parameters
included sizes `1,2,3,5,8,17,33`; input counts `1,2,3,5`; quantiles
`0,1/7,1/2,1`; zero importance weights; scale-by-zero; point assignments;
and nonuniform negative rational coordinates. The resulting masses and the
pinball objective matched the dense oracle exactly. Quantile results also
passed point assignment and whole-range scaling checks while their original
versions remained unchanged. Structural validation passed for every output.

An additional explicit empty-middle-block example on coordinates
`[0,2,3,7,8,11,20,23]`, with inputs concentrated at the left endpoint, the
right endpoint, and equally at both endpoints, produced the exact weighted
W1-median objective `23/3`. The traversal accepted two shared blocks, testing
objective accumulation where local input masses are all zero.

These probes provide evidence for the implementation; they do not substitute
for the mathematical invariants and complexity arguments.

## Attribution and novelty boundary

CDF aggregation and Wasserstein medians are established objects. Relevant
primary references include Carlier, Chenchene, and Eichinger,
[Wasserstein medians](https://arxiv.org/abs/2307.01765), and Hora et al.,
[Median Aggregation of Distribution Functions](https://doi.org/10.1287/deca.2013.0282).
OWA is the classical operator of
[Yager (1988)](https://doi.org/10.1109/21.87068).

The ProveIt comparison was pinned to commit
`66fe37293e7e88c4d796ef02a70e00e779012e0d`.
[RatioBridge](https://github.com/VladimirReshetnikov/ProveIt/blob/66fe37293e7e88c4d796ef02a70e00e779012e0d/docs/design/persistent-distributions/RatioBridge_2026-12-03/paper/ratio_bridge.tex)
supplies the scalar/core representation and sharing-sensitive edit framework.
[PrefixTransport](https://github.com/VladimirReshetnikov/ProveIt/blob/66fe37293e7e88c4d796ef02a70e00e779012e0d/docs/design/persistent-distributions/prefix_transport_research_2026-12-03/paper.tex)
already gives pairwise CDF functionals, prefix-moment integration, and
crossing-sensitive bounds. Those components are prior work.

The contribution under review is construction of a new normalized persistent
distribution by multi-input CDF order aggregation, with explicit switch-atom
repair and an output of the ordinary editable representation. The search and
comparison support this bounded claim; they do not establish universal novelty
over all unpublished work or all data-structure models.
