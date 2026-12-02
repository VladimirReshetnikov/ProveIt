# Formal verification plan

## Status and intended theorem boundary

**No Lean formalization of the new results in this archive has been completed.** No Lean source file is supplied or represented as compiled. This document is a concrete implementation roadmap for the mathematical proofs in `paper.tex`. The accompanying Python programs are finite exact-arithmetic checks; they are not kernel-checked proofs of the general theorems.

The proposed development has two independent parts:

1. **Rank frontiers, conditional on two explicit repository inputs.** Derive the asymmetric three-factor frontier, restricted-cut hierarchy, unequal-dimension family, two-type rectangular frontier, and finite bounds from Euclidean spectral prices (EP) and integral shifted crossing (SC).
2. **Cancellation inequalities, independent of those inputs.** Prove the multiplicative bound and the sharp affine refinement using finite-dimensional real or complex linear algebra and finite probability arrays alone.

The endpoint should distinguish these parts in theorem types. Prefer explicit hypotheses or structures representing EP and SC to global axioms. A completed conditional development would prove “EP and SC imply the stated frontier”; it would not, by itself, certify EP or SC. The cancellation theorems should have no dependency on either structure.

Before implementation, select and pin one Lean/Mathlib revision after examining the relevant dependency projects. The module names below are **proposed organizational names**, not existing verified APIs or files. Availability of particular Mathlib lemmas has not been checked in this task.

## 1. Finite coordinate foundation

Suggested modules: `Crossing/Coordinates`, `Crossing/PartialTranspose`, `Crossing/RankFactorization`.

### Indexing and partial transpose

Use a finite factor index set and positive natural dimensions. A row index is a dependent tuple with one coordinate in `Fin (d i)` for each factor. Matrices have this same finite index set for their rows and columns. For a subset of factors, partial transpose swaps the corresponding row and column coordinates.

Prove entrywise, without assumptions about the characteristic:

- Partial transpose is an involution and is linear.
- Two partial transposes compose by symmetric difference of their factor sets.
- Transposing every factor is ordinary matrix transpose.
- Complementary cuts differ by ordinary transpose and therefore have equal preferred ranks.
- Every full diagonal position is fixed individually, and the off-diagonal positions are permuted among themselves.
- The identity matrix is fixed.
- Reindexing, restriction to coordinate subsets, and tensor products have the expected entry formulas.

For three factors, explicitly match the four sign representatives in the paper with the ordinary cut and the three singleton partial transposes. Prove the endpoint exchanges used to move an omitted type to the distinguished position. Avoid identifying two cuts merely because their sign lists look similar: provide the actual index equivalence and, when necessary, the full transpose.

### Rank-index certificates

Use finite rank factorizations as the interface between matrices and tensor networks. A certificate of width `r` consists of arrays `L` and `R` with

\[
T(x_C,x_{C^c})=\sum_{z<r}L(x_C,z)R(z,x_{C^c}).
\]

Over a field, prove that such a certificate implies flattening rank at most `r`, and conversely that a matrix of rank at most `r` admits a certificate after zero padding. Include the zero-width case separately.

These certificates should be retained during upper-bound constructions. It is insufficient to discard an integral factorization and later choose an unrelated factorization over a field if the final claim is to specialize over every characteristic.

## 2. The two imported interfaces

Suggested modules: `Crossing/Inputs/EuclideanPrices` and `Crossing/Inputs/IntegralShiftedCrossing`.

### EP: compatible Euclidean spectral prices

The interface must state all properties actually used in Sections 2–6 of the paper:

- Spectral-point monotonicity under local linear restrictions, multiplicativity on tensor products, and subadditivity on ordinary sums.
- The exact price of an identity wire between two Euclidean sites.
- Additivity of prices for independent wires.
- Compatibility when auxiliary sites with trivial output are inserted or removed.
- A common normalization by the mean width of the fixed output-site set.
- The exact exponential sum inequality, not merely a maximum-plus estimate.

The primary source labels are `thm:main` in `build/intro.tex`, together with the spectral-price definitions in `build/prices.tex`, at the pinned OpenAI commit recorded in the paper. An adapter must compare the precise source theorem with this interface. It must not silently assume that a theorem in a TeX manuscript has already been exposed as a callable Lean theorem.

Zero tensors need explicit treatment. One may use spectral-point values directly, or give the zero tensor price negative infinity. Do not use Lean's totalized `Real.log 0` as if it were negative infinity. In rank logarithms, keep the paper's `max 1 r` convention and explain why the artificial contribution for a zero piece only weakens an upper bound.

### SC: integral shifted crossing

The source interface should return finite dimensions, integral tensors, and **integral rank-index factorizations** for every admissible fixed pair of positive input rates and every strict interior shift. It should also state the quantified asymptotic dimension and factor-width bounds.

The primary labels are `thm:crossing` in `build/curvature.tex` and its construction in `build/crossing-appendix.tex`. The interface must preserve the exact identity before any field specialization. It must not import the desired asymmetric three-factor frontier as an assumption.

Keep the strict source parameter range. In particular, a zero output exponent at an endpoint is not supplied by the interior crossing theorem. The paper handles the zero and full-rank boundary cases by separate trivial allocations and explicit fusion choices; a formalization must do the same.

### Specialization over every field

Map each integral coefficient through the canonical integer-to-field homomorphism. Prove that entry permutations, finite sums, matrix products, coordinate restrictions, and tensor products commute with this map. An integral factorization of width `r` then specializes to one of width `r`, so rank cannot exceed the certified width.

This route introduces no division by an integer that might vanish modulo a prime. It is stronger and clearer than arguing from a floating-point rank computation or from a factorization whose coefficients are only rational. The real geometric sites and real exponent bounds are metadata; they are not coefficients of the tensor identity.

## 3. Exact dimensions, asymptotics, and fusion

Suggested modules: `Crossing/Asymptotics`, `Crossing/Padding`, `Crossing/Fusion`.

### Quantified exponent budgets

Use the definition from the paper: for every positive real `epsilon`, all sufficiently large natural dimensions admit a decomposition with each natural rank, cast to the reals, at most the corresponding real power. This avoids treating informal `o(1)` notation as a primitive.

Basic lemmas should establish:

- Eventual positivity of dimensions and logarithms, working with `N >= 2`.
- Monotonicity in rank exponent budgets.
- Equivalence between the epsilon formulation and a suitably chosen sequence with vanishing exponent slack, if that alternate formulation is used.
- A fixed finite number of multiplicative constants does not change an exponent.
- The minimum largest rank and minimum total rank have the same exponent when the number of types is fixed.
- The relevant natural-valued minima exist, since a full-rank identity allocation is always available.

### Padding and restriction

Formalize the order of quantifiers in Lemma `lem:padding`. First fix the desired final slack. Enlarge the source input rates by a fixed small amount, invoke SC at those fixed rates, and then take the dimension sufficiently large. Only afterwards may one diagonalize over a sequence of requested slacks.

The source dimensions must be proved eventually larger than the prescribed integer dimensions. Coordinate restriction then preserves the identity tensor and cannot increase any certified factor width. In a finite composition, choose all surpluses before the eventual dimension threshold. Do not substitute a dimension-dependent rate directly into a theorem proved only for fixed rates.

### Fusion

Prove `lem:fusion` by expanding finite sums. Regard the existing cut factorization as the local image of an identity wire on its rank index. Tensor with the next identity wire, apply the two-wire identity, and compose the local factors.

Track both resulting cuts separately. The same maps that preserve a total number of terms need not preserve an asserted individual allocation unless their sides are recorded. The formal certificate should include cut labels, factor widths, coefficient ring, and the exact tensor equality.

## 4. Lower bounds and the algebraic border

Suggested modules: `Crossing/Geometry/TwoHub`, `Crossing/Geometry/VectorObstruction`, `Crossing/Border`.

### Two-hub inequality

For a fixed sign cut, prove the Euclidean norm estimate, the spoke-price estimate, and minimization of the resulting quadratic in the hub displacement. Verify that the selected hubs lie in the convex hull of the original terminals. This is what permits the same output mean-width normalization to be used throughout the exact sum inequality.

Then prove the finite soft inequality of `lem:hubs` and its asymptotic consequence `cor:vector`. In the asymptotic argument the terminal directions and the strict gap are fixed before the dimension tends to infinity. Each price deficit grows linearly in the logarithm of the dimension, while the finite number of alternatives remains fixed.

### Border closure: prove it rather than assume continuity

The fixed-format closure lemma is a substantial intermediate theorem. Its formalization should proceed in this order:

1. Fix an algebraically closed coefficient field, a finite tensor format, a set of tensors, and a uniform spectral-point upper bound.
2. For a positive integer `h`, prove that every linear functional on the tensor-power space vanishing on all `U` tensor-powered `h` times gives a homogeneous coordinate polynomial of degree `h`.
3. By Zariski closure, that polynomial also vanishes at the proposed limiting tensor.
4. Use finite-dimensional separation by linear functionals to infer membership of its tensor power in the span of the original powers.
5. Bound this span's dimension by the number of degree-`h` monomials in the original format's coordinate dimension, namely the appropriate binomial coefficient.
6. Express the tensor power as a sum of at most that many scalar multiples. Absorb nonzero scalars into local maps, and use spectral subadditivity and multiplicativity.
7. Take `h`th roots and let `h` tend to infinity with the format fixed. Handle a zero upper bound separately if the proof divides by it.

The monomial-count argument must work in positive characteristic. Use coordinate monomials directly; do not divide by factorials or use an identification with symmetric powers that presupposes characteristic zero.

After this lemma is established, apply it at **each fixed dimension and fixed integer rank allocation**. Only then pass to the large-dimension exponent statement. The auxiliary power parameter and the original dimension must not be interchanged without justification. For total-rank budgets, prove that there are finitely many allocations and that closure commutes with finite unions.

No analytic continuity of a spectral point is needed or should be inserted as an unproved hypothesis. Algebraic border membership is also distinct from approximation at fixed total-variation error.

## 5. Main theorem dependency order

Suggested modules: `Crossing/Frontier/ThreeFactor`, `Crossing/Frontier/Restricted`, `Crossing/Frontier/TwoFactor`, `Crossing/FiniteBounds`.

| Manuscript result | Finite or geometric core | Other dependencies |
|---|---|---|
| Three-factor necessity | Positive definiteness of the equicorrelation Gram matrix; its four signed lengths; nonempty parameter interval | EP, vector obstruction, border closure |
| Three-factor sufficiency | Two successive asymmetric crossings; three quadratic rate identities; exact orientation bookkeeping | SC, fusion, padding, integral specialization |
| Omitted-type optimum | Separate construction at distinguished exponent zero; lower bound with that type absent | Three-factor arguments |
| One-to-four-type hierarchy | Endpoint permutations; grouping two agreeing wire sets; comparison of maximum and sum | Two-factor frontier and three-factor result |
| Two-equal-rate restricted formula | Quadratic identity for the auxiliary rate; three weighted vector lengths; matching two-stage fusion | EP, SC, padding, closure |
| Rectangular two-type frontier | An open interval for the mutual angle; full-rank alternatives; shifted-crossing circle | EP, SC, padding, closure |
| Finite hexagon and finite square bounds | Explicit Euclidean distances, mean widths, and quadratic optimization | EP, hub inequality, closure |

Most displayed polynomial identities can be verified by rewriting and ring normalization once their nonnegative square-root conditions have been proved. The square roots, strict interval endpoints, and existential Gram realizations require genuine ordered-field and Euclidean arguments; automation should not hide their hypotheses.

In particular, handle the main frontier's cases `alpha=0`, `0<alpha<3`, and `alpha>=3` separately. For the rectangular frontier, retain both full-rank alternatives. Dropping those alternatives would give a false statement for unequal dimensions.

## 6. Independent cancellation development

Suggested modules: `Crossing/Cancellation/FiniteLaws`, `Crossing/Cancellation/DiagonalMass`, `Crossing/Cancellation/Product`, `Crossing/Cancellation/Affine`.

### Finite probability arrays

It is enough to use nonnegative arrays on a finite set with total sum one. Define total variation by half the finite sum of absolute differences. Prove the overlap identity and the event-mass bound directly. This avoids unnecessary integration or probability-measure infrastructure.

Define entrywise negative mass separately from spectral negativity. Prove the identity between total absolute constituent mass and `1+2 eta` for real pieces whose sum is a probability array. For complex pieces, retain total absolute constituent mass as a separate parameter.

### Diagonal-mass inequality

Formalize the self-contained Schur-normalization proof in Section 7:

- Absolute row and column sums, with zero-denominator terms explicitly omitted or assigned zero.
- Operator-norm contraction of the normalized matrix by weighted Cauchy–Schwarz.
- Multiplication by diagonal unit phases to make the diagonal entries nonnegative.
- The trace bound by rank times operator norm.
- The two final Cauchy–Schwarz estimates.

A useful alternative to relying on a ready-made singular-value theorem for the trace bound is to choose an orthonormal basis of the image, extend it to the whole space, and compute the trace in that basis. The complementary diagonal terms vanish because the operator's image is orthogonal to those basis vectors. Each remaining term is bounded by the operator norm. This supplies the required rank factor using finite-dimensional inner-product linear algebra.

Credit Fan–Hoffman and the cited Lavi discussion in documentation. The interface should nevertheless expose an actual proved lemma, not a new axiom carrying that name.

### Product bound and nonuniform variant

For every selected partial transpose, prove preservation of the diagonal and entrywise absolute norm. Apply the diagonal-mass lemma term by term, then Cauchy–Schwarz across the terms, and finally the probability-overlap identity. The result is

\[
R\kappa\ge D(1-\delta)^2.
\]

For real pieces, substitute `kappa=1+2 eta`. The exact nonuniform target version follows with the squared sum of square roots of its diagonal probabilities in place of `D`. These proofs should import neither EP nor SC. Before dividing by the rank budget in a corollary, prove it is positive from the total output mass one.

### Affine refinement

Construct the orthogonal projection onto the right kernel, prove its trace is the nullity, and bound off-diagonal entries by one half. An economical proof of the latter uses the quadratic forms at `(e_i+e_j)/sqrt 2` and `(e_i-e_j)/sqrt 2`, both lying between zero and one.

Prove the capped-weight rearrangement lemma needed for the positive diagonal tail: weights in `[0,1]` totaling `D-r` give a weighted sum at least the sum of the `D-r` smallest entries. Then select the largest `r` positive diagonal positions in each piece and bound their union's size. The event-mass form of total variation completes the proof.

The equality examples should be formalized separately. The dense-grid sharpness assertion additionally requires a short approximation lemma for nonnegative integer block counts; verifying two isolated examples only proves separate coefficient sharpness.

## 7. Small certificates and the role of the supplied checks

Suggested module: `Crossing/Examples/TwoByTwo`.

The appendix's integral identity is a useful first end-to-end milestone. Write the swap, the two coordinate projectors, and the two rank-one factors explicitly. In particular, `I_4-S` is the outer product of `(0,1,-1,0)` with itself, while the partial transpose of `S` is the outer product of `(1,0,0,1)` with itself. These nonzero vectors give rank one over every field, including characteristic two. No division by two is needed. The three-factor preferred ranks are then `1,1,2`.

The normalization by eight belongs only to the real cancellation example. Do not transfer that normalized statement to characteristic two. The unnormalized integral identity is the one that specializes to every field.

The current scripts check the following finite data exactly:

| Check | Recorded count or scope |
|---|---|
| Ellipse fusion parameter identities | 125 rational parameter checks |
| Unequal-rate parameter identities | 100 rational parameter checks |
| Correlation/sign-length identities | 59 rational parameter checks |
| Small three-factor identity | Ranks `1,1,2` over the rationals and fields of orders `2,3,5,7,11` |
| Small three-factor cancellation equality | `D=8`, `R=4`, `kappa=2`, `eta=1/2` |
| Sharp affine block constructions | 73 examples |
| Diagonal-tail inequality | 432 signed low-rank examples |
| Multipartite partial-transpose invariances | 240 checks |
| Multipartite probability-array inequalities | 120 examples |

These counts describe the supplied JSON results, not numbers of formalized theorems. The scripts use rational arithmetic and exact finite-field elimination; they do not test arbitrary real parameters, every field, or asymptotic statements. Their proper role is regression testing and supplying small certificates to translate into Lean. Successful tests do not establish historical novelty.

## 8. Completion criteria and reporting

A completed first milestone could consist of the coordinate library, symbolic small identities, and unconditional cancellation theorems. A second milestone could prove the entire frontier development conditional on explicit EP and SC structures. A final integration milestone would replace those structures with verified source adapters, if the exact source theorems and their dependencies are available in Lean.

For every milestone:

- Pin the toolchain and dependencies, and document the precise theorem statements checked.
- Build from a clean checkout with no admitted proofs in implementation modules.
- Inspect the assumptions of the main theorem declarations; distinguish standard foundational axioms from the deliberate EP/SC hypotheses.
- Keep border results and finite-error probability results as different declarations with different assumptions.
- Preserve integral factorization certificates through the upper constructions.
- Report conditional and unconditional results separately.

The present archive reaches none of these Lean milestones. It provides complete mathematical arguments, exact finite checks, and this implementation plan, with the two imported mathematical inputs identified explicitly.
