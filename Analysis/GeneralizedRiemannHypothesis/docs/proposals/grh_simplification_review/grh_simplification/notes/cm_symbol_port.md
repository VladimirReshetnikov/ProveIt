# CFT source adapter blueprint

Status: interface and proof plan, not a compiled Lean module. The checked mathematical argument is in `cft_direct_symbol.md`/`.tex`. No placeholders are included in any claimed certified Lean artifact.

## Placement

Work inside `New.Cohomology`, after the retained finite norm/sign helpers in `CMSplittingCharacters.lean`. Move or retain the private `ofReal_div_norm_eq_of_sign` before the new proof, and keep `val_fst_apply_ne_zero` in scope for the later splitting-character existence section. The source already imports all required arithmetic inputs.

## First prove the sign-pattern version

The natural source-level statement, before choosing the two-valued sign, is:

```lean
-- Proposed declaration interface; proof described below.
lemma upsilon_finBaseChange_eq_prod_sign
    {E : Type} [Field E] [CMType E] [Algebra E Ω] [SplittingChar E]
    {χ : QZChar Gal(Ω/maximalRealSubfield E)}
    [IsProGalois (ker χ) E Ω]
    {b : (𝔸f (maximalRealSubfield E))ˣ}
    {s : InfinitePlace E → ℤˣ}
    (hs : abelianLift χ (artinMap Gal(Ω/maximalRealSubfield E) b) = 1 ↔
      ∏ w : InfinitePlace E, s w = 1) :
    (υ.val (finIdeleIncl
      (b.map (finAdeleIncl (maximalRealSubfield E) E).toMonoidHom)) : ℂ) =
      ∏ w : InfinitePlace E, ((s w : ℤ) : ℂ)
```

This is a proposed signature, not a definition accepted by Lean by itself. The proof has four adapters:

1. Destructure `exists_sign_eq_principalIdele_mul_adeleNorm hs` into `a`, `z`, the sign condition, and `b = principalIdele a * z.map (adeleNorm F E)`.
2. Lift `a : Fˣ` to `aE : Eˣ` using the subfield inclusion. For each `w`, its image `Φ w aE` is real because `a` is in the maximal real subfield. Apply `ofReal_div_norm_eq_of_sign` to the real part, and `ComplexOrder.pos_iff` to the sign inequality. The existing `mk_Φ` simp lemma matches the indices. This yields
   `∏ w, Φ w aE / ‖Φ w aE‖ = ∏ w, ((s w : ℤ) : ℂ)`.
3. Apply `upsilon_eq_prod_mul_of_v_eq` with `x = aE.map toAdele.toMonoidHom` and `y = principalIdele aE`. Equality of finite valuations is definitional. Rewrite its left side using `upsilon_toAdele`; multiply by the sign product, whose square is 1.
4. Rewrite the finite base change using `map_finAdeleIncl_principalIdele_mul_adeleNorm`. The identity `finIdeleIncl (star z) = star (finIdeleIncl z)` follows directly by `Units.ext` and the product definition of `finIdeleIncl`. Map the product through υ and use `υ_star` and `mul_inv_cancel` to cancel the norm factor.

The critical point is Step 3: apply the existing principal-idele phase formula. Do not reconstruct a full idele from positive square roots, and do not invoke any of the nine declarations scheduled for removal.

## Package the general formula

Define `finiteCMArtinSign χ b : ℂ` by the test that the finite Artin value is 1, returning 1 or -1. For the value 1 choose `s = 1`; for -1 choose `s = Pi.mulSingle Classical.ofNonempty (-1)`. These are the same sign-pattern choices already used at source lines 268–272. `simp` proves the sign-product condition in either branch. The sign-pattern lemma then gives

```lean
(υ.val (finIdeleIncl
  (b.map (finAdeleIncl (maximalRealSubfield E) E).toMonoidHom)) : ℂ) =
  finiteCMArtinSign χ b
```

No conversion from Q/Z to the unit circle is required. The index-two theorem identifies this test with the usual quadratic character; the value formula itself only needs the stated kernel test.

## Local consumer

Rewrite `upsilon_locFullIdele_eq_neg_one_of_star_eq` as follows:

1. Introduce `F := maximalRealSubfield E`, and use `algebraize [Ω.fieldEmb E]` if an embedding into Ω is not already installed, matching the current proof.
2. Obtain χ via `exists_char_isProGalois_ker` and x via `exists_abelianLift_artinAt_ne_one hw`.
3. Set `b := locIdele (w.below F) x` and `t := b.map (finAdeleIncl F E).toMonoidHom`. The new formula, `artinMap_locIdele`, and the nontrivial local-symbol hypothesis give `(υ.val (finIdeleIncl t) : ℂ) = -1`.
4. Reuse the exact support argument currently in `exists_quadraticIdeleChar_eq_neg_one`, lines 378–387. The uniqueness of a place above `w.below F` follows from `exists_gal_comap_eq`, the two-element Galois induction, and `hw`.
5. Retain the existing lines 570–581: identify the value at an arbitrary uniformizer with `υ.atUniformizer w`, derive its square is 1 from `upsilon_atUniformizer_mul_star`, and exclude the value 1 using the supported idele t and `upsilon_eq_atUniformizer_zpow`.

## Preserve the genuine shared code

The finite norm decomposition is also used by `GlobalRoot`; the sign-adjusted norm-one relation is also used by `ChangingSigns`. The positivity of a CM-type product for a principal-times-norm relation is used to construct a splitting character. None can be deleted or reproved using the new formula without losing a consumer or introducing a circular existence argument.

## Acceptance checks

After the new proof is elaborated, remove the nine old declarations enumerated in `cft_source_audit.json`, retaining the two small private helpers. Rebuild this module and its local uniformizer consumers, then the theorem dependency closure. Verify that the two public local theorem statements are unchanged. Record the actual added/removed code counts only after this integration. The current artifact gives a 219 physical / 175 code-line gross old surface, not a net-saving estimate.
