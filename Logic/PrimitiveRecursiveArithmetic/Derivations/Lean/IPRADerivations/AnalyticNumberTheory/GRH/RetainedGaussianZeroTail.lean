import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-! Removing a provably zero tail from the original Gaussian finite sum. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianZeroTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFiniteSum (sum generated_prefix_congr)
open GaussianRationalSumSegments
  (partialSum prefix_congr prefix_split segment segmentBody segment_body_at subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def zeroTail (t : PTm 2) (A X x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift X) ⟶ le (Syn.shift A) (var 0) ⟶ inst2 t (var 0) (Syn.shift x) ≐ qzero)

ipra_subst zeroTail [subst_inst2,subst_qzero,Syn.subst_shift,Syn.shift_subst]

/-- A pointwise zero tail may be dropped without changing either the
original finite-sum evaluator or the remaining term positions. -/
theorem sum_without_zero_tail (t : PTm 2) (A X x : PTm n)
    (hA : Γ ⊢[PRAAx] le A X) (hz : Γ ⊢[PRAAx] zeroTail t A X x) :
    Γ ⊢[PRAAx] sum t X x ≐ sum t A x := by
  let R := monus X A
  let Q := sequence t X x
  let y := GaussianRationalSumSegments.data Q A
  have split := (prefix_congr (.eqRefl Q) (eq_add_of_le hA)).eqTrans (prefix_split Q A R R (le_refl _))
  have rows : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual segmentBody (qzero : PTm 2) R y x := by
    refine .allI (.impI ?_)
    simp only [y,Q,R,Syn.shift,subst_data,subst_sequence,LeanProofs.IPRA.PTm.subst_monus]
    let A' := Syn.shift A
    let X' := Syn.shift X
    let x' := Syn.shift x
    let i : PTm (n+1) := var 0
    let j := A'+i
    let Δ := lt i (monus X' A') :: Γ.map Fm.shift
    have hA' := (Order.shift_le hA).wk (ψ := lt i (monus X' A'))
    have hi : Δ ⊢[PRAAx] lt i (monus X' A') := Prf.hyp0
    have hj : Δ ⊢[PRAAx] lt j X' :=
      le_congr (add_succ A' i) (eq_add_of_le hA').eqSymm (add_le_add_left A' hi)
    have hz' : Γ.map Fm.shift ⊢[PRAAx] zeroTail t A' X' x' := by
      simpa only [A',X',x',Fm.shift,Syn.shift,subst_zeroTail] using hz.shift
    have test : Γ.map Fm.shift ⊢[PRAAx] lt j X' ⟶ le A' j ⟶ inst2 t j x' ≐ qzero := by
      ipra_simpa_inst [zeroTail,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_le,subst_inst2,subst_qzero] using hz'.allE j
    have zero := Prf.impE (Prf.impE test.wk hj) (le_add_right A' i)
    have read := (segment_body_at (Γ := Δ) (sequence t X' x') A' i).eqTrans
      ((sequence_decode t (x := x') hj).eqTrans zero)
    simpa only [Δ,A',X',x',i,Syn.shift,inst2,subst_qzero] using read
  have tail : Γ ⊢[PRAAx] partialSum (segment Q A R) R ≐ qzero :=
    (GaussianRationalFiniteSum.sum_congr_bounded segmentBody (qzero : PTm 2) R y x rows).eqTrans
      (GaussianRationalFubini.zero_body_sum R x)
  exact split.eqTrans ((qadd_congr (generated_prefix_congr t X A x A hA (le_refl _)) tail).eqTrans
    (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianZeroTail
