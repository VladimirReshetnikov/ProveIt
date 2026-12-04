import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative

/-!
# Extracting one factor from the original monic residue fold

The prefixes agree until the scaled factor. After its position,
the complete packed prefix carries the same left factor at every step.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicFoldScale

open_ipra exports
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector productFold subst_productFold product_fold_zero product_fold_succ)

set_option autoImplicit false
set_option maxHeartbeats 610000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem product_congr (q T D : PTm k) {A A' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D A' B' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q, .eqRefl T, .eqRefl D, ha, hb]

private def scaledPrefix (q T D K p i A B : PTm k) : Fm PTm k :=
  (le i p ⟶ A ≐ B) ⋏ (lt p i ⟶ A ≐ productVector q T D K B)

ipra_subst scaledPrefix [subst_le, subst_lt, subst_productVector]

/-- Pull a factor out of the unique live slot at which it occurs,
using exactly the actual generated monic multiplication tensor. -/
theorem monic_raw_product_fold_one_factor_scale (f g : PTm 2) (q D F S U N p K x y : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] lt p N) :
    let tensor := monicProductWord q D F
    let P := rawPacketFromTensor q D tensor S
    let q₀ := modulus P
    let T := productTable P tensor
    let D₀ := width P
    (Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (((var 0 ≐ Syn.shift p) ⟶ inst2 f (var 0) (Syn.shift x) ≐
        productVector (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) (Syn.shift K) (inst2 g (var 0) (Syn.shift y))) ⋏
        (neg (var 0 ≐ Syn.shift p) ⟶ inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))))) →
    (Γ ⊢[PRAAx] productFold f q₀ T D₀ U N x ≐
      productVector q₀ T D₀ K (productFold g q₀ T D₀ U N y)) := by
  intro tensor P q₀ T D₀ factors
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let tensor' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' tensor' S'
  let q₀' := modulus P'
  let T' := productTable P' tensor'
  let D₀' := width P'
  let U' := Syn.shift U
  let p' := Syn.shift p
  let K' := Syn.shift K
  let x' := Syn.shift x
  let y' := Syn.shift y
  let i : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := scaledPrefix (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) K' p' i
    (productFold f (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) U' i x')
    (productFold g (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) U' i y')
  have atN : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (by exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩) ?_ ?_
    · have base : Γ ⊢[PRAAx] scaledPrefix q₀ T D₀ K p zero (productFold f q₀ T D₀ U zero x)
        (productFold g q₀ T D₀ U zero y) :=
        .andI (.impI ((product_fold_zero f q₀ T D₀ U x).eqTrans (product_fold_zero g q₀ T D₀ U y).eqSymm))
          (.impI (lt_irrefl p _ (lt_of_lt_of_le Prf.hyp0 (zero_le p))))
      simpa only [I, i, U', p', K', x', y', subst_scaledPrefix, subst_productFold,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
      let A := productFold f q₀' T' D₀' U' i x'
      let B := productFold g q₀' T' D₀' U' i y'
      let a := inst2 f i x'
      let b := inst2 g i y'
      let mul := productVector q₀' T' D₀'
      have old : Δ ⊢[PRAAx] scaledPrefix q₀' T' D₀' K' p' i A B := by
        simpa only [Δ, I, A, B, i, Syn.shift, q₀, T, D₀, P, tensor, q₀', T', D₀', P', tensor', q', D', F', S',
          modulus, width, subst_productTable, subst_rawPacketFromTensor, subst_monicProductWord, subst_sndT,
          subst_fstT] using (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      have next : Δ ⊢[PRAAx] ((i ≐ p') ⟶ a ≐ mul K' b) ⋏
          (neg (i ≐ p') ⟶ a ≐ b) := by
        have eq := factors.allOpen.wk.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N))
        simpa only [Δ, i, p', a, b, mul, K', x', y', Syn.shift, q₀, T, D₀, P, tensor, q₀', T', D₀', P', tensor',
          q', D', F', S', modulus, width, subst_productTable, subst_rawPacketFromTensor, subst_monicProductWord,
          subst_sndT, subst_fstT] using eq
      have hq' : Δ ⊢[PRAAx] le two q' := (shift_two_le hq).wk.wk
      have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk.wk
      have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
        simpa only [Δ, F', q', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk.wk
      have left := product_fold_succ (Γ := Δ) f q₀' T' D₀' U' i x'
      have right := product_fold_succ (Γ := Δ) g q₀' T' D₀' U' i y'
      have assoc (X Y Z : PTm (k+1)) : Δ ⊢[PRAAx] mul (mul X Y) Z ≐ mul X (mul Y Z) :=
        monic_raw_residue_tensor_assoc q' D' F' S' X Y Z hq' hD' hF'
      have comm (X Y : PTm (k+1)) : Δ ⊢[PRAAx] mul X Y ≐ mul Y X :=
        monic_raw_product_vector_comm q' D' F' S' X Y (le_trans le_one_two hq') hD'
      have step : Δ ⊢[PRAAx] scaledPrefix q₀' T' D₀' K' p' (succ i)
          (productFold f q₀' T' D₀' U' (succ i) x') (productFold g q₀' T' D₀' U' (succ i) y') := by
        refine .andI (.impI ?_) (.impI ?_)
        · have before : le (succ i) p' :: Δ ⊢[PRAAx] lt i p' := Prf.hyp0
          exact left.wk.eqTrans ((product_congr q₀' T' D₀' (old.andE₁.wk.impE (le_of_lt before))
            (next.andE₂.wk.impE (Common.ne_of_lt before))).eqTrans right.wk.eqSymm)
        · have le : lt p' (succ i) :: Δ ⊢[PRAAx] le p' i := Common.le_of_lt_succ Prf.hyp0
          refine .orE (lt_or_eq_of_le le) ?_ ?_
          · let Λ := lt p' i :: lt p' (succ i) :: Δ
            have past : Λ ⊢[PRAAx] lt p' i := Prf.hyp0
            have eq := product_congr q₀' T' D₀' (old.andE₂.wk.wk.impE past)
              (next.andE₂.wk.wk.impE (Order.ne_symm (Common.ne_of_lt past)))
            exact left.wk.wk.eqTrans (eq.eqTrans ((assoc K' B b).wk.wk.eqTrans
              (product_congr q₀' T' D₀' (.eqRefl K') right.wk.wk.eqSymm)))
          · let Λ := (p' ≐ i) :: lt p' (succ i) :: Δ
            have hit : Λ ⊢[PRAAx] p' ≐ i := Prf.hyp0
            have eq := product_congr q₀' T' D₀' (old.andE₁.wk.wk.impE (le_congr hit (.eqRefl p') (le_refl p')))
              (next.andE₁.wk.wk.impE hit.eqSymm)
            exact left.wk.wk.eqTrans (eq.eqTrans ((assoc B K' b).wk.wk.eqSymm.eqTrans
              ((product_congr q₀' T' D₀' (comm B K').wk.wk (.eqRefl b)).eqTrans
                ((assoc K' B b).wk.wk.eqTrans (product_congr q₀' T' D₀' (.eqRefl K') right.wk.wk.eqSymm)))))
      have shifted : Δ ⊢[PRAAx] scaledPrefix (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) K' p' (succ i)
          (productFold f (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) U' (succ i) x')
          (productFold g (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) U' (succ i) y') := by
        simpa only [Syn.shift, q₀, T, D₀, P, tensor, q₀', T', D₀', P', tensor', q', D', F', S',
          modulus, width, subst_productTable, subst_rawPacketFromTensor, subst_monicProductWord, subst_sndT,
          subst_fstT] using step
      simpa only [I, i, U', p', K', x', y', subst_scaledPrefix, subst_productFold, subst_repl_shift,
        Syn.subst_var, Syn.repl_zero] using shifted
  have result : Γ ⊢[PRAAx] scaledPrefix q₀ T D₀ K p N (productFold f q₀ T D₀ U N x)
      (productFold g q₀ T D₀ U N y) := by
    simpa only [I, i, U', p', K', x', y', subst_scaledPrefix, subst_productFold,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atN
  exact result.andE₂.impE hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicFoldScale
