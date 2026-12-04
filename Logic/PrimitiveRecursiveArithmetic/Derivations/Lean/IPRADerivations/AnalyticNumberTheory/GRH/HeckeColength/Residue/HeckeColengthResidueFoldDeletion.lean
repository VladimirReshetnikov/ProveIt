import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueFoldExchange
import IPRADerivations.Foundations.RuntimePermutationDeletion

/-!
# Delete one live factor of the original monic residue fold

Deleting a column skips one literal factor index. The two prefixes
agree until that position, where the single removed factor is pulled
to the left and stays there throughout the remaining fold.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueFoldDeletion

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot subst_slot slot_before slot_after)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector productFold subst_productFold product_fold_congr_bounded product_fold_succ)

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem product_congr (q T D : PTm k) {A A' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D A' B' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q, .eqRefl T, .eqRefl D, ha, hb]

private theorem fold_length_congr (f : PTm 2) (q T D U x : PTm k) {i j : PTm k}
    (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] productFold f q T D U i x ≐ productFold f q T D U j x := by
  ipra_congr (productFold f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl q, .eqRefl T, .eqRefl D, .eqRefl U, h, .eqRefl x]

/-- If the smaller factor body reads the same larger body while skipping
one live position, the complete original residue product is the removed
factor times the actual smaller fold. -/
theorem monic_raw_product_fold_remove (f g : PTm 2) (q D F S U m p x y : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] le p m)
    (values : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (slot (Syn.shift p) (var 0)) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    Γ ⊢[PRAAx] productFold f q₀ T D₀ U (succ m) x ≐
      productVector q₀ T D₀ (inst2 f p x) (productFold g q₀ T D₀ U m y) := by
  intro C P q₀ T D₀
  let mul := productVector q₀ T D₀
  let A := inst2 f p x
  have beforeCut : Γ ⊢[PRAAx] productFold f q₀ T D₀ U p x ≐ productFold g q₀ T D₀ U p y := by
    refine product_fold_congr_bounded f g q₀ T D₀ U p x y (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift p) :: Γ.map Fm.shift
    have live : Δ ⊢[PRAAx] lt (var 0) (Syn.shift p) := Prf.hyp0
    have agrees := values.allOpen.wk.impE (lt_of_lt_of_le live (Order.shift_le hp).wk)
    exact (congrInst2 f (slot_before (Syn.shift p) (var 0) live).eqSymm (.eqRefl _)).eqTrans agrees
  have cut : Γ ⊢[PRAAx] productFold f q₀ T D₀ U (succ p) x ≐ mul A (productFold g q₀ T D₀ U p y) :=
    (product_fold_succ f q₀ T D₀ U p x).eqTrans
      ((product_congr q₀ T D₀ beforeCut (.eqRefl A)).eqTrans
        (monic_raw_product_vector_comm q D F S (productFold g q₀ T D₀ U p y) A (le_trans le_one_two hq) hD))
  let q₀' := Syn.shift q₀
  let T' := Syn.shift T
  let D₀' := Syn.shift D₀
  let U' := Syn.shift U
  let A' := Syn.shift A
  let p' := Syn.shift p
  let x' := Syn.shift x
  let y' := Syn.shift y
  let i : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := le p' i ⟶ productFold f q₀' T' D₀' U' (succ i) x' ≐
    productVector q₀' T' D₀' A' (productFold g q₀' T' D₀' U' i y')
  have atEnd : Γ ⊢[PRAAx] I.subst (Syn.inst m) := by
    refine qfIndUpTo m ⟨trivial, trivial⟩ ?_ ?_
    · have base : Γ ⊢[PRAAx] le p zero ⟶ productFold f q₀ T D₀ U (succ zero) x ≐
          mul A (productFold g q₀ T D₀ U zero y) := by
        refine .impI ?_
        have atZero : le p zero :: Γ ⊢[PRAAx] p ≐ zero := le_antisymm Prf.hyp0 (zero_le p)
        exact (fold_length_congr f q₀ T D₀ U x (congrSucc atZero.eqSymm)).eqTrans (cut.wk.eqTrans
          (product_congr q₀ T D₀ (.eqRefl A) (fold_length_congr g q₀ T D₀ U y atZero)))
      simpa only [I, q₀', T', D₀', U', A', p', x', y', i, mul, Fm.subst_imp, Fm.subst_eq, subst_le,
        subst_productFold, subst_productVector, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt i (Syn.shift m) :: I :: Γ.map Fm.shift
      have advance : Δ ⊢[PRAAx] le p' (succ i) ⟶ productFold f q₀' T' D₀' U' (succ (succ i)) x' ≐
          productVector q₀' T' D₀' A' (productFold g q₀' T' D₀' U' (succ i) y') := by
        refine .impI (.orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_)
        · let Λ := lt p' (succ i) :: le p' (succ i) :: Δ
          let B := productFold g q₀' T' D₀' U' i y'
          let b := inst2 g i y'
          have reached : Λ ⊢[PRAAx] le p' i := Common.le_of_lt_succ Prf.hyp0
          have old := (Prf.hyp0.wk.wk.wk : Λ ⊢[PRAAx] I).impE reached
          have live : Λ ⊢[PRAAx] lt i (Syn.shift m) := Prf.hyp0.wk.wk
          have next : Λ ⊢[PRAAx] inst2 f (succ i) x' ≐ b :=
            (congrInst2 f (slot_after p' i reached).eqSymm (.eqRefl x')).eqTrans (values.allOpen.wk.wk.wk.wk.impE live)
          let q' := Syn.shift q
          let D' := Syn.shift D
          let F' := Syn.shift F
          let S' := Syn.shift S
          have hq' : Λ ⊢[PRAAx] le two q' := (shift_two_le hq).wk.wk.wk.wk
          have hD' : Λ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk.wk.wk.wk
          have hF' : Λ ⊢[PRAAx] lt F' (pw q' D') := by
            simpa only [Λ, F', q', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk.wk.wk.wk
          have assoc : Λ ⊢[PRAAx] productVector q₀' T' D₀' (productVector q₀' T' D₀' A' B) b ≐
              productVector q₀' T' D₀' A' (productVector q₀' T' D₀' B b) := by
            simpa only [q₀', T', D₀', q₀, T, D₀, P, C, q', D', F', S', Syn.shift, modulus, width,
              subst_rawPacketFromTensor, subst_monicProductWord, subst_productTable, subst_fstT, subst_sndT] using
              monic_raw_residue_tensor_assoc q' D' F' S' A' B b hq' hD' hF'
          exact (product_fold_succ f q₀' T' D₀' U' (succ i) x').eqTrans
            ((product_congr q₀' T' D₀' old next).eqTrans (assoc.eqTrans (product_congr q₀' T' D₀' (.eqRefl A')
              (product_fold_succ g q₀' T' D₀' U' i y').eqSymm)))
        · let Λ := (p' ≐ succ i) :: le p' (succ i) :: Δ
          have h : Λ ⊢[PRAAx] p' ≐ succ i := Prf.hyp0
          have atCut : Λ ⊢[PRAAx] productFold f q₀' T' D₀' U' (succ p') x' ≐
              productVector q₀' T' D₀' A' (productFold g q₀' T' D₀' U' p' y') := by
            simpa only [Λ, q₀', T', D₀', U', A', p', x', y', Syn.shift, subst_productFold, subst_productVector,
              mul, ConciseIPRA.PTm.subst_succ] using (Order.shift_eq cut).wk.wk.wk.wk
          exact (fold_length_congr f q₀' T' D₀' U' x' (congrSucc h.eqSymm)).eqTrans
            (atCut.eqTrans (product_congr q₀' T' D₀' (.eqRefl A') (fold_length_congr g q₀' T' D₀' U' y' h)))
      simpa only [Δ, I, q₀', T', D₀', U', A', p', x', y', i, Fm.subst_imp, Fm.subst_eq, subst_le,
        subst_productFold, subst_productVector, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift] using advance
  have finish : Γ ⊢[PRAAx] le p m ⟶ productFold f q₀ T D₀ U (succ m) x ≐
      mul A (productFold g q₀ T D₀ U m y) := by
    simpa only [I, q₀', T', D₀', U', A', p', x', y', i, mul, Fm.subst_imp, Fm.subst_eq, subst_le,
      subst_productFold, subst_productVector, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using atEnd
  exact finish.impE hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueFoldDeletion
