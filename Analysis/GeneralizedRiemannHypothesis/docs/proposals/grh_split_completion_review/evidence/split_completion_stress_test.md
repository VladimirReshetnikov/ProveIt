# Independent stress test: scalar completion in the Kisin construction

Reviewed snapshot: `250b88588f2c0baa9d32559c474f2b5b1b8dec33`.

## Verdict

The explicit completed scalar-ring construction is mathematically valid. The most economical version does **not** prove an orthonormal restricted-product basis theorem. It uses the one scalar retraction already available as `Chart.coord₀_coe`, together with functoriality of tensor products and principal adic completion. This avoids flatness, exactness of completion, finite-generation hypotheses on the rings as modules, and topological-basis API development. The ideal of completion is principal, hence finitely generated; that fact is used for intrinsic adic completeness and approximation and should not be silently generalized to arbitrary ideals.

The important limitation is size: the centralizer infrastructure is a relatively small part of the current proof. The proposed replacement does not remove the Frobenius contraction and uniform denominator arguments in `PeriodMatrixBasis.lean`. A claim of substantial total-project line reduction is unsupported until the replacement has been implemented and counted.

## An abstract theorem that suffices

Let `S → A` be a homomorphism of commutative rings, let `p,E ∈ S`, and suppose there is an S-linear map `q : A → S` with `q(1)=1`. Put

```
C = S[T]/(pT-E),
D = A ⊗_S C,
C_hat = p-adic completion of C,
M = p-adic completion of D,
B = M[1/p].
```

Assume `M` is p-torsion-free and p-adically complete and separated, and use its embedded image as a distinguished lattice in `B`. For the specified principal completion, completeness and separatedness follow from the finitely generated ideal theorem recorded below; in the application they are already known for `Amax`. The map `q ⊗ 1 : D → C` is C-linear and splits the coefficient map `C → D`. Functoriality of completion therefore gives maps

```
i : C_hat → M,
pi : M → C_hat,
pi ∘ i = identity.
```

In particular, `i` is injective: **this is a split injection argument, not an exactness theorem for completion**. It also shows that `C_hat` is p-torsion-free. Localizing gives an injection `C_hat[1/p] → B` and a `C_hat[1/p]`-linear retraction `pi_B` with `pi_B(1)=1`.

### Principal-completion hypothesis and the scalar action

The pinned Mathlib file `Mathlib/RingTheory/AdicCompletion/Completeness.lean` proves `AdicCompletion.pow_smul_top_eq_ker_eval` at line 151 with the hypothesis `I.FG`, and `AdicCompletion.isAdicComplete` at line 181 with the same hypothesis. The ambient hypotheses are a commutative ring and an arbitrary module, with no Noetherian or finite-module assumption. Both declarations cite Stacks 05GG. Since `(p)` is principal, they apply here. The repository's own `Lib/General/Algebra/AdicCompletion.lean` specializes them as `New.Adic.pow_dvd_iff_evalₐ_eq_zero`, `New.Adic.exists_approx` and `New.Adic.isAdicComplete` (approximately lines 345–378). Thus the needed equality `ker(eval_n)=p^n C_hat` and approximation modulo intrinsic powers of p are available at this exact snapshot. The argument must not be presented as a statement about unrestricted ideal completions without the finite-generation condition.

There is also a precise scalar-action compatibility to check in Lean. The completion of D as a C-module and its ring completion use the same quotient system:

```
(p^n C) D = p^n D.
```

At the n-th stage, `q ⊗ 1` induces

```
q_n : D/p^n D → C/p^n C.
```

This map is `C/p^n C`-linear, and the coefficient inclusion `i_n` satisfies `q_n ∘ i_n = identity`. The transition maps respect all these structures. Taking inverse limits gives the split maps, and the module action of `C_hat` is exactly multiplication by its ring image: both are coordinatewise multiplication by `i_n(c_n)`. Consequently the completion of `q ⊗ 1` is linear for the ring scalar action used in the bicommutant argument. This finite-stage verification avoids assuming that the module and ring completion types, or their scalar-tower instances, are definitionally equal in Lean. A transport lemma or the corresponding completion comparison is part of the implementation cost.

Let `End_int,S(B)` be the S-linear endomorphisms of B that preserve M. Their scalar multiplication centralizer is exactly the image of `C_hat[1/p]` in B.

### Proof of the centralizer assertion

Let `G` be one such endomorphism and `t` the image of T in M. Since `pt=E`, for every `x ∈ B` we have

```
p G(tx) = G(ptx) = G(Ex) = E G(x) = p t G(x).
```

The element p is invertible in B, so `G(tx)=tG(x)`. Together with S-linearity, this proves C-linearity. On M, G preserves every `p^n M`, so it is p-adically continuous. For `c ∈ C_hat`, choose `c_n ∈ C` congruent to c modulo `p^n`; the identity `G(c_n x)=c_n G(x)` passes to the limit. Thus G is `C_hat`-linear on M and `C_hat[1/p]`-linear on B after localization. Hence the proposed scalar ring lies in the centralizer.

Conversely, if multiplication by `y ∈ B` commutes with every member of `End_int,S(B)`, it commutes with the endomorphism `i_B ∘ pi_B`. Applying this equality to 1 gives

```
y = y (i_B pi_B)(1) = (i_B pi_B)(y),
```

so y belongs to the scalar image. This proves equality.

## Extension of arbitrary maps

For each S-linear `f : A → A`, the map `f ⊗ 1 : D → D` is C-linear. Complete it, and then invert p. The resulting B-endomorphism is scalar-linear over `C_hat[1/p]`, preserves M, and agrees with f on A. Uniqueness follows because D is dense in M and p can be inverted in B.

In particular, all coordinate maps extend by one common functor. Compatibility with composition and identity follows from `AdicCompletion.map_comp` and `AdicCompletion.map_id`. No graph saturation is necessary. The scalar retraction is the special case of extending `A → S → A` induced by q.

## Application to the source

- `S = c.S`, `A = Ainf`, `q = c.coord₀`. The stored property `coord₀_coe` gives `q(1)=1`.
- `E = c.E`, and `c.associated_E_xi` gives a unit `u ∈ Ainf` with `E=u ξ` (choose the corresponding orientation).
- `D` is canonically `Ainf[T]/(pT-E)`. Sending T to `u X` identifies this quotient with `Ainf[X]/(pX-ξ)`. Its p-adic completion is literally `Amax`, defined at `CrystallineRings.lean:60`.
- `Amax.p_mem_nonZeroDivisors` supplies p-torsion-freeness. The existing injection `Amax → BPlus` identifies the distinguished lattice with `amaxImage`.
- Therefore the abstract centralizer is exactly the existing `Chart.bicommutant`.

One should state all completion constructions before localization. **The intrinsic `(p)`-adic completion of `BPlus` is zero, since p is a unit.** The relevant topology on BPlus is the lattice topology inherited from Amax, not the ideal-adic topology of BPlus as a ring.

## Saturation and explicit subrings

If one prefers the embedded subring `R=S[E/p] ⊂ Amax`, it is already p-saturated in Amax. To see this, write an element of R as `a/p^N` with `a ∈ (p,E)^N S`. If `a/p^(N+1) ∈ Amax`, the source divisibility theorem gives `a ∈ (p,E)^(N+1) Ainf`. Applying q contracts this to `(p,E)^(N+1) S`, so the divided element is again in R. Thus the extra p-saturation in the proposed definition is unnecessary.

The quotient presentation C is still better for formalization, because it avoids this saturation proof entirely. Its split embedding after completion is enough.

## What the change would and would not replace

The most direct replacement targets:

1. `exists_extendToBPlus`, currently extending a saturated graph and then localizing;
2. `smul_extendToBPlus_mem_bicommutant`, currently a double-density commutator argument;
3. scalar membership / linearity / relative-division closure, now immediate from the retraction and scalar action;
4. uniqueness and map-composition compatibility, now functorial completion statements.

Keep `eventually_approx_sum_extendedCoord` unless a separate, reusable basis theorem is desired. Its current proof is short, and the exact finite approximation is sufficient for all consumers. A full restricted-product identification is stronger than the proof needs.

The following still require their current mathematical content:

- uniform p-denominators in `IsPeriodMatrix.exists_pow_mul_mem_amaxImage`;
- Frobenius preimages and `exists_AinfToBPlus_eq_pow_mul` via the contraction lemma;
- the final `(p,ξ)`-adic approximation and δ-divisibility step;
- extraction of finite minors / frames in `PeriodMatrixFrame`;
- the nontrivial Galois fixed-element approximation input;
- z-divisibility and Weierstrass properties.

The ring presentation alone proves none of those facts.

## Continuity argument with all denominators explicit

For the centralizer inclusion, fix `G : B →_S B` preserving M and first take `x ∈ M` and `c ∈ C_hat`. For every n choose `c_n ∈ C` with `c-c_n ∈ p^n C_hat`. Write

```
H = G(i(c)x) - i(c)G(x).
```

Since G is C-linear, this is also

```
G((i(c)-i(c_n))x) - (i(c)-i(c_n))G(x).
```

Both terms lie in `p^n M`: x and G(x) are integral, `i(c)-i(c_n)` belongs to `p^n M`, and G preserves `p^n M` because it preserves M and commutes with multiplication by the natural integer `p^n`. Thus H lies in every `p^n M`, and p-adic separatedness of M gives H=0. This argument does not require a topology on B or a choice of a convergent sequence beyond the standard approximation property of completion.

There is an even weaker sufficient formulation, avoiding any appeal to intrinsic adic completeness of `C_hat`: construct `i : C_hat → M` from the compatible maps `C/p^n C → M/p^n M` and the known identification `M ≅ lim M/p^n M`. Choose `c_n` merely as a representative of c's n-th quotient component. The construction itself gives `i(c)-i(c_n) ∈ p^n M`, which is the only approximation statement the displayed argument uses. This is a suitable conservative implementation route if comparison of completion topologies would otherwise add proof work.

For arbitrary `x ∈ B`, choose k such that `p^k x ∈ M`. Multiply the desired identity by `p^k` and apply the integral case to `p^k x`; cancel the unit `p^k` in B. Finally, for an arbitrary scalar `c ∈ C_hat[1/p]`, choose l such that `p^l c ∈ C_hat`, multiply the desired identity by `p^l`, and cancel again. Hence the passage to all scalars and all arguments is justified with no boundedness assumption beyond `G(M) ⊆ M`.

## Audit of additional reuse

An exhaustive textual search found two callers of `exists_adic_extension`: the saturated-graph extension in Bicommutant and the construction of the coordinate forms in `Lift.exists_adicBasis` (`Lib/General/Algebra/AdicCompletion.lean:571`). The second use starts from a dense free module whose completion can have a kernel; it is not a split scalar-extension problem. The generic extension lemma must remain.

`Lib/PadicComparison/Completion.lean` already obtains extensions via `AdicCompletion.map` and `IsCompletionBijective.linearMap_comp_bijective`. Its derived-completion and comparison arguments are not duplicate instances of the proposed split scalar construction. There is no identified extra deletion there.

The additive density statement `eq_zero_of_map_ainfToBPlus_eq_zero` is still a useful small lemma. In particular, the existing `smul_extendToBPlus_mem_bicommutant` permits an arbitrary `m ∈ FrobGal`, which need not preserve S. It must not be replaced by a claim that every such m is semilinear over the new scalar ring. With π available, its proof reduces to applying the additive density statement to

```
(identity - i_B pi_B) ∘ m ∘ extend(f).
```

This map preserves the integral lattice and kills Ainf under the lemma's exact hypothesis; hence it is zero. Alternatively, because the general `smul_extendToBPlus_mem_bicommutant` only has two internal callers (ordinary coordinate images and Frobenius), the implementation may replace those callers directly and delete the overly general statement. The Frobenius compatibility lemma in `PeriodMatrixBasis.lean:224` can keep its current short density proof; building generic semilinear tensor-completion machinery only for that application is unlikely to save lines.

The scalar-evaluation lemma in `RadiusLemma.lean:174` is already a short proof from finite power-series truncations and z-adic separatedness. Its statement permits arbitrary `N>0` and arbitrary algebraic evaluation maps. Replacing it with p-adic convergence would require stronger hypotheses on N or continuity, so it is not a free consequence of the new p-adic coefficient ring. Its current proof should be retained.

Thus the scoped savings are in the Bicommutant construction itself; no additional meaningful net deletion has been verified.

## Line-count and novelty cautions

For `Bicommutant.lean`, ignoring blank lines and Lean comments:

| Interval | Physical lines | Code lines | Description |
|---|---:|---:|---|
| 87–365 | 279 | 187 | Scalar definition, extension, centralizer, coordinates, Frobenius |
| 106–181 | 76 | 63 | Saturated-graph extension |
| 214–260 | 47 | 34 | Density and scalar-membership arguments |
| 310–342 | 33 | 28 | Eventual finite coordinate expansion |
| 371–437 | 67 | 49 | Decomposition and z-divisibility |

These are gross target counts, not net deletions. The tensor quotient identification, unit rescaling, completion scalar towers, and localization compatibility all have implementation cost. Mathlib already provides `Algebra.TensorProduct.tensorQuotientEquiv`, `AdicCompletion.map`, `map_comp`, `map_of`, and `congr`; the repository already uses the localized-module map API.

There is no overlap with a prior proposal found by `proposal_audit`. However, the current `PeriodMatrixBasis.lean` docstring for `exists_spanning_matrix` already describes `c.bicommutant` as the closure of `S[E/p]` with p inverted. The proposal should therefore be framed as replacing the *formal construction and proof architecture* by a split tensor-completion argument, not as discovering the underlying scalar ring.

## A minor basis-detail correction

`exists_adicBasis_coord_eq_self` constructs a basis containing 1, but the chosen `Chart.adicBasis` only stores the weaker proposition that one coordinate is the identity on S. It does not expose the equality `b_oneIndex=1`. The split-completion construction needs only `q(1)=1`, so this detail causes no problem. A proposed theorem asserting that the currently chosen basis contains 1 would require strengthening the stored existence witness.
