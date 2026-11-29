# Woods Hole: audit of the degree-functional / finite-transfer shortcut

Snapshot: `cb598e155abe988e665222b7865f30f2c10bebef`.

## Verdict

The consumer really is weaker than the current theorem: Woods Hole only requires a linear form which sends every Hodge–Tate image of a point class to one. A direct construction of that form is novel relative to all 16 current proposal packages and the inherited exclusion inventory inspected in this review. **The existing transfer machinery does not by itself supply the required normalization on individual point classes. This is a conditional research direction, not a demonstrated shortening.**

## Exact consumer and source budget

In `src/Lib/Cohomology/WoodsHole.lean:240–243`, the proof obtains

```
∃ φ : Module.Dual k (PairH (freeAb XW)),
  ∀ z ∈ Set.range (pointClass d), φ (hodgeTateMap d z) = 1
```

from `Module.exists_dual_forall_apply_eq_one (linearIndepOn_hodgeTateMap_pointClass h_proj)`.
The remainder uses only this conclusion. Distinct **point classes**, rather than all geometric points, are asserted independent.

Current complete-file sizes are: `LinearIndependence.lean` 646 lines; `NoetherNormalization.lean` 813; `ProjectiveSpace.lean` 613; `ProjectiveNonvanishing.lean` 952. These are **not** a justified deletion budget: a finite-projection transfer construction would reuse substantial parts of the latter three, and a new local normalization theorem would add code. The only external consumer of `linearIndepOn_hodgeTateMap_pointClass` found is Woods Hole. Its current supporting chain is otherwise internal to the four PointClass files.

## What already works formally

`Etale/RelativeChains.lean:239`, `exists_transfer_map`, takes maps `t_g:W→O` over `π:O→P` and produces

```
m : Z[W] → Q,  l : Q → Z[P],  ν : Q → Z[O],
m l = Z[W→P],  m ν = Σ_g Z[t_g],  ν Z[π] = |G| l.
```

It also proves `l` a cohomological equivalence under the cover-density and tuple-permutation-density hypotheses. Hence on cohomology a genuine transfer can be defined by

\[
\operatorname{Tr}_{\pi}=H(l)^{-1}\circ H(\nu),\qquad
\operatorname{Tr}_{\pi}\circ\pi^*=|G|\operatorname{id}.
\]

The normalized version is a left inverse of pullback. The absence of a named pushforward definition is therefore superficial.

`PointClass/ProjectiveSpace.lean:534–612` already verifies these hypotheses for a Noether normalization of one component, after restriction to `PadicTest` with coefficients `genericCoeff`. It obtains the finite group and homogeneous Galois hull from `IsNoetherNormalization.exists_galois_closure`, defines the conjugate-point cover and proves density on the reduced absolutely integrally closed generic test rings. It currently consumes the relation only through `injective_H_map_of_comp_eq_nsmul`.

`PadicComparison/HodgeTate/Map.lean:693–725` gives another useful ingredient: `PairRestrictBijective` makes `restrictToPairs` injective in each degree, and `exists_hodgeTateMap_eq` lifts `λ_h(x)` uniquely to generic cohomology in degree `q+h`. Thus each `λ_d(pointClass d z)` has a unique generic lift `η_z` in degree `2d`. Transporting a generic transfer to this homogeneous part of `PairH` is not the obstacle.

## The indispensable missing lemma

A workable degree construction needs a statement such as

\[
\operatorname{Tr}_{\pi}(\eta_z)=r\,\eta_{\pi(z)}
\]

for individual point classes, with the same known nonzero scalar `r` (accounting for repetitions in the Galois-hull tuple). Equivalently it needs a local transfer on relative classes which sends the normalized local symbol at a point to the normalized symbol at its image.

The existing relation controls only the pullback of a **whole fiber sum**:

\[
\pi^*\eta_Q=\sum_{y\in\pi^{-1}(Q)}\eta_y,
\qquad
\operatorname{Tr}_{\pi}(\sum_y\eta_y)=|G|\eta_Q.
\]

Neither this nor nonvanishing of all individual classes determines the separate summands. For a minimal linear-algebra model, take `u₁=1`, `u₂=2` in the one-dimensional vector space `k`, and pull back the base generator to `u₁+u₂=3`. Pullback is injective and has a left inverse, but no linear form sends both `u₁` and `u₂` to `1`. For a two-dimensional variant, a left inverse of the diagonal map can have arbitrarily unequal values on the two coordinate generators. These examples do not refute the geometric statement; they refute the proposed purely formal inference from the existing transfer identities.

The current proof resolves exactly this difficulty by selecting one component through a generic chart, arranging a finite reduced fiber whose classes all agree, and removing the finitely many other classes appearing in a relation. `exists_map_separating_class` performs the removal explicitly. Its final use is elementary linear independence. Merely exposing `Tr` does not replace this geometry.

## Why λ-naturality cannot just be applied to the transfer

`hodgeTateMap_map` at `HodgeTate/Map.lean:437` applies to natural transformations of abelian functors on **all `CommAlg k`**. The normalization transfer above is constructed only **after restriction to `PadicTest` via `genericOver`**. It is not given by a map of the original Hodge functors.

Trying to lift its tuple-cover argument directly to square-zero Hodge test rings encounters a real ramification obstruction. The finite map `x=t²` has roots on the reduced algebraically closed test fields used by the generic transfer. In `k[ε]/(ε²)`, the point `x=ε` has no root: the square of `a+bε` is `a²+2abε`, and `a²=0` forces `a=0`, so its ε coefficient is zero. Localizing this local Artinian ring does not repair the failure. Thus the generic cover-density argument does not automatically apply on Hodge tests or pair thickenings.

`PairRestrictBijective` can transport the cohomological map afterwards, but it supplies no statement relating the transported transfer to the local-symbol definition of point classes.

## Concrete research program, if retained as a conditional proposal

1. Prove a relative version of the tuple transfer compatible with the open complement of a finite target support.
2. On an étale neighborhood of each relevant fiber, prove compatibility with the local symbols defining `IsPointSum`; deduce the individual point-class formula above, including Galois tuple repetitions.
3. Construct a finite projection with the required local conditions for the relevant finite set, or supply a component decomposition and normalized componentwise transfer. A single-component Noether normalization already exists, but it does not alone define a common degree form for all point classes.
4. Use projective-space nonvanishing to choose a functional on the target class, compose with the transfer, and extend the resulting form from the span of point-class images to `PairH`.
5. Only after implementing steps 1–3 compare retained source plus new infrastructure against the existing 646-line argument. A multi-thousand-line saving should not be claimed from a list of dependency file sizes.

The duality files `PadicComparison/Duality/LineIntegration.lean` and `GoodPairs.lean` do not close the gap: their integration belongs to torsion-coefficient compared theories and finite Leray–Hirsch arguments. The missing bridge is compatibility with the custom Hodge–Tate map and normalized point symbols. The source itself describes the current result as being proved "without duality or a trace map".

## Novelty scope

No Woods Hole, point-class degree, augmentation, relative cycle-transfer, or Hodge–Tate point trace proposal occurs in the inspected current proposal TeX/Markdown corpus or inherited mechanism inventory. This makes the research target additional, but does not establish that implementing it will shorten the proof.
