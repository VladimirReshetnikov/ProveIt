import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative
import IPRADerivations.Foundations.RuntimeAdjacentPermutationSwap

/-!
# Adjacent factor exchange in the literal residue fold

Before the exchange the prefixes agree. Only the two selected steps
need the ring identities. All later steps preserve the equality of
the complete fold states.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueFoldExchange

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (tau sumSwapBody sum_swap_body_at tau_before tau_left tau_right tau_after)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector productFold subst_productFold product_fold_zero product_fold_succ)

set_option autoImplicit false
set_option maxHeartbeats 570000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem product_congr (q T D : PTm k) {A A' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D A' B' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q, .eqRefl T, .eqRefl D, ha, hb]

private theorem fold_length_congr (f : PTm 2) (q T D U x : PTm k) {M N : PTm k}
    (h : Γ ⊢[PRAAx] M ≐ N) :
    Γ ⊢[PRAAx] productFold f q T D U M x ≐ productFold f q T D U N x := by
  ipra_congr (productFold f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl q, .eqRefl T, .eqRefl D, .eqRefl U, h, .eqRefl x]

/-- Equal prefix states stay equal across the remaining steps when
the two literal bodies agree at every remaining factor index. -/
theorem product_fold_congr_from (f g : PTm 2) (q T D U I N x y : PTm k)
    (hIN : Γ ⊢[PRAAx] le I N)
    (prefixEq : Γ ⊢[PRAAx] productFold f q T D U I x ≐ productFold g q T D U I y)
    (factors : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift I) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] productFold f q T D U N x ≐ productFold g q T D U N y := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let I' := Syn.shift I
  let x' := Syn.shift x
  let y' := Syn.shift y
  let i : PTm (k+1) := var 0
  let P : Fm PTm (k+1) := le I' i ⟶ productFold f q' T' D' U' i x' ≐ productFold g q' T' D' U' i y'
  have atEnd : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (by exact ⟨trivial, trivial⟩) ?_ ?_
    · have base : Γ ⊢[PRAAx] le I zero ⟶ productFold f q T D U zero x ≐ productFold g q T D U zero y :=
        .impI ((product_fold_zero f q T D U x).eqTrans (product_fold_zero g q T D U y).eqSymm)
      simpa only [P, i, q', T', D', U', I', x', y', Fm.subst_imp, Fm.subst_eq, subst_le, subst_productFold,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt i (Syn.shift N) :: P :: Γ.map Fm.shift
      have advance : Δ ⊢[PRAAx] le I' (succ i) ⟶
          productFold f q' T' D' U' (succ i) x' ≐ productFold g q' T' D' U' (succ i) y' := by
        refine .impI (.orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_)
        · let Λ := lt I' (succ i) :: le I' (succ i) :: Δ
          have reached : Λ ⊢[PRAAx] le I' i := Common.le_of_lt_succ Prf.hyp0
          have old : Λ ⊢[PRAAx] productFold f q' T' D' U' i x' ≐ productFold g q' T' D' U' i y' :=
            (Prf.hyp0.wk.wk.wk : Λ ⊢[PRAAx] P).impE reached
          have live : Λ ⊢[PRAAx] lt i (Syn.shift N) := Prf.hyp0.wk.wk
          have next := (factors.allOpen.wk.wk.wk.wk.impE live).impE reached
          exact (product_fold_succ f q' T' D' U' i x').eqTrans
            ((product_congr q' T' D' old next).eqTrans (product_fold_succ g q' T' D' U' i y').eqSymm)
        · let Λ := (I' ≐ succ i) :: le I' (succ i) :: Δ
          have atCut : Λ ⊢[PRAAx] productFold f q' T' D' U' I' x' ≐ productFold g q' T' D' U' I' y' := by
            simpa only [Λ, Δ, i, q', T', D', U', I', x', y', Fm.shift, Fm.subst_eq, Syn.shift,
              subst_productFold] using prefixEq.shift.wk.wk.wk.wk
          have hit : Λ ⊢[PRAAx] I' ≐ succ i := Prf.hyp0
          exact (fold_length_congr f q' T' D' U' x' hit.eqSymm).eqTrans
            (atCut.eqTrans (fold_length_congr g q' T' D' U' y' hit))
      simpa only [Δ, P, i, q', T', D', U', I', x', y', Fm.subst_imp, Fm.subst_eq, subst_le,
        subst_productFold, subst_repl_shift, Syn.subst_var, Syn.repl_zero] using advance
  have result : Γ ⊢[PRAAx] le I N ⟶ productFold f q T D U N x ≐ productFold g q T D U N y := by
    simpa only [P, i, q', T', D', U', I', x', y', Fm.subst_imp, Fm.subst_eq, subst_le,
      subst_productFold, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atEnd
  exact result.impE hIN

private theorem product_fold_two_steps (f : PTm 2) (q T D U j x : PTm k) :
    Γ ⊢[PRAAx] productFold f q T D U (succ (succ j)) x ≐
      productVector q T D (productVector q T D (productFold f q T D U j x) (inst2 f j x))
        (inst2 f (succ j) x) :=
  (product_fold_succ f q T D U (succ j) x).eqTrans
    (product_congr q T D (product_fold_succ f q T D U j x) (.eqRefl _))

/-- Exchange exactly the adjacent factors of the original body. Only
the displayed two-step exchange needs a multiplication law. -/
theorem product_fold_adjacent_exchange (f : PTm 2) (q T D U N j x : PTm k)
    (hj : Γ ⊢[PRAAx] lt (succ j) N)
    (exchange : Γ ⊢[PRAAx]
      productVector q T D (productVector q T D (productFold f q T D U j x) (inst2 f j x)) (inst2 f (succ j) x) ≐
      productVector q T D (productVector q T D (productFold f q T D U j x) (inst2 f (succ j) x)) (inst2 f j x)) :
    Γ ⊢[PRAAx] productFold f q T D U N x ≐
      productFold (sumSwapBody f) q T D U N (pairT j x) := by
  let g := sumSwapBody f
  let y := pairT j x
  have prefixEq : Γ ⊢[PRAAx] productFold f q T D U j x ≐ productFold g q T D U j y := by
    refine product_fold_congr_from f g q T D U zero j x y (zero_le j)
      ((product_fold_zero f q T D U x).eqTrans (product_fold_zero g q T D U y).eqSymm) (.allI (.impI (.impI ?_)))
    let Δ := le (Syn.shift zero) (var 0) :: lt (var 0) (Syn.shift j) :: Γ.map Fm.shift
    have live : Δ ⊢[PRAAx] lt (var 0) (Syn.shift j) := Prf.hyp0.wk
    have eq := (sum_swap_body_at (Γ := Δ) f (Syn.shift j) (var 0) (Syn.shift x)).eqTrans
      (congrInst2 f (tau_before (Syn.shift j) (var 0) live) (.eqRefl _))
    simpa only [Δ, g, y, Syn.shift, subst_pairT] using eq.eqSymm
  have atLeft : Γ ⊢[PRAAx] inst2 g j y ≐ inst2 f (succ j) x :=
    (sum_swap_body_at f j j x).eqTrans (congrInst2 f (tau_left j) (.eqRefl _))
  have atRight : Γ ⊢[PRAAx] inst2 g (succ j) y ≐ inst2 f j x :=
    (sum_swap_body_at f j (succ j) x).eqTrans (congrInst2 f (tau_right j) (.eqRefl _))
  have ready := (product_fold_two_steps g q T D U j y).eqTrans
    (product_congr q T D (product_congr q T D prefixEq.eqSymm atLeft) atRight)
  have middle := (product_fold_two_steps f q T D U j x).eqTrans (exchange.eqTrans ready.eqSymm)
  refine product_fold_congr_from f g q T D U (succ (succ j)) N x y hj middle (.allI (.impI (.impI ?_)))
  let Δ := le (Syn.shift (succ (succ j))) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have past : Δ ⊢[PRAAx] le (succ (succ (Syn.shift j))) (var 0) := by
    simpa only [Δ, Syn.shift, ConciseIPRA.PTm.subst_succ] using
      (Prf.hyp0 : Δ ⊢[PRAAx] le (Syn.shift (succ (succ j))) (var 0))
  have eq := (sum_swap_body_at (Γ := Δ) f (Syn.shift j) (var 0) (Syn.shift x)).eqTrans
    (congrInst2 f (tau_after (Syn.shift j) (var 0) past) (.eqRefl _))
  simpa only [Δ, g, y, Syn.shift, subst_pairT] using eq.eqSymm

/-- The exact generated monic tensor supplies the exchange identity
at distinct adjacent positions of any bounded product fold. -/
theorem monic_raw_product_fold_adjacent (f : PTm 2) (q D F S U N j x : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hj : Γ ⊢[PRAAx] lt (succ j) N) :
    let tensor := monicProductWord q D F
    let P := rawPacketFromTensor q D tensor S
    let q' := modulus P
    let T := productTable P tensor
    let D' := width P
    Γ ⊢[PRAAx] productFold f q' T D' U N x ≐ productFold (sumSwapBody f) q' T D' U N (pairT j x) := by
  let tensor := monicProductWord q D F
  let P := rawPacketFromTensor q D tensor S
  let q' := modulus P
  let T := productTable P tensor
  let D' := width P
  let A := productFold f q' T D' U j x
  let B := inst2 f j x
  let C := inst2 f (succ j) x
  refine product_fold_adjacent_exchange f q' T D' U N j x hj ?_
  exact (monic_raw_residue_tensor_assoc q D F S A B C hq hD hF).eqTrans
    ((product_congr q' T D' (.eqRefl A)
      (monic_raw_product_vector_comm q D F S B C (le_trans le_one_two hq) hD)).eqTrans
        (monic_raw_residue_tensor_assoc q D F S A C B hq hD hF).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueFoldExchange
