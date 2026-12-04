import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalContractiveHorner
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic

/-! The actual Horner divided difference has a degree-independent derivative error on a contractive disk. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianRationalContractiveDifference

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianEuclideanResidualRadius (coefficientBounds subst_coefficientBounds)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalContractiveHorner (derivative_prefix_bounded)
open GaussianRationalHorner (evaluate horner horner_zero horner_succ positive_product qadd qmul qzero)
open GaussianRationalHornerDerivative (derivativePrefix prefix_zero prefix_succ)
open GaussianRationalMetric (bounded distanceBounded qsub shift_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (product_difference)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_sum)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qsub_congr)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def step : PTm 5 :=
  qadd (qmul (var 1) (var 4)) (horner (var 2) (var 3) (var 0))

def prefixF : PR 4 := recDef qzero step

/-- The mixed Horner prefix uses the same source coefficients at both
points. It requires no division and is defined when the points agree. -/
def dividedPrefix (C z w i : PTm n) : PTm n := PTm.app prefixF ![i,C,z,w]

def dividedValue (C z w : PTm n) : PTm n := dividedPrefix C z w (length C)

ipra_subst dividedPrefix

theorem divided_zero (C z w : PTm n) :
    Γ ⊢[PRAAx] dividedPrefix C z w zero ≐ qzero := by
  simpa [dividedPrefix,prefixF] using (rec_zero_vecCons (Γ := Γ) (qzero : PTm 3) step ![C,z,w])

theorem divided_succ (C z w i : PTm n) :
    Γ ⊢[PRAAx] dividedPrefix C z w (succ i) ≐ qadd (qmul (dividedPrefix C z w i) w) (horner C z i) := by
  simpa [dividedPrefix,prefixF,step] using
    (rec_succ_vecCons (Γ := Γ) (qzero : PTm 3) step i ![C,z,w])

private def increments (C z w i : PTm n) : Fm PTm n :=
  qsub (horner C w i) (horner C z i) ≐ qmul (qsub w z) (dividedPrefix C z w i)

ipra_subst increments

private theorem advance_increment (C z w i : PTm n) (ih : Γ ⊢[PRAAx] increments C z w i) :
    Γ ⊢[PRAAx] increments C z w (succ i) := by
  let p := horner C w i
  let q := horner C z i
  let h := qsub w z
  let d := dividedPrefix C z w i
  have split : Γ ⊢[PRAAx] qsub (qmul p w) (qmul q z) ≐
      qadd (qmul (qmul h d) w) (qmul q h) :=
    (product_difference p q w z).eqTrans (qadd_congr (qmul_congr ih (.eqRefl _)) (.eqRefl _))
  have factor : Γ ⊢[PRAAx] qmul h (qadd (qmul d w) q) ≐ qadd (qmul (qmul h d) w) (qmul q h) :=
    (qmul_add h (qmul d w) q).eqTrans
    (qadd_congr (qmul_associative h d w).eqSymm (qmul_commutative h q))
  exact (qsub_congr (horner_succ C w i) (horner_succ C z i)).eqTrans
    ((sum_difference_cancel_right _ _ (entry C i)).eqTrans (split.eqTrans (factor.eqSymm.eqTrans
      (qmul_congr (.eqRefl _) (divided_succ C z w i).eqSymm))))

theorem horner_increment (C z w i : PTm n) :
    Γ ⊢[PRAAx] qsub (horner C w i) (horner C z i) ≐ qmul (qsub w z) (dividedPrefix C z w i) := by
  let s (t : PTm n) := Syn.shift t
  have h : Γ ⊢[PRAAx] Fm.all (increments (s C) (s z) (s w) (var 0)) := by
    ipra_qfind (by trivial) [subst_increments,s]
    · exact (qsub_congr (horner_zero C w) (horner_zero C z)).eqTrans
        ((qsub_self _).eqTrans ((qmul_zero_right _).eqSymm.eqTrans
          (qmul_congr (.eqRefl _) (divided_zero C z w).eqSymm)))
    · exact advance_increment _ _ _ _ Prf.hyp0
  have result : Γ ⊢[PRAAx] increments C z w i := by
    ipra_simpa_inst [subst_increments,s] using h.allE i
  exact result

theorem value_increment (C z w : PTm n) :
    Γ ⊢[PRAAx] qsub (evaluate C w) (evaluate C z) ≐ qmul (qsub w z) (dividedValue C z w) :=
  horner_increment C z w (length C)

private def errorBound (C z w p M A B i : PTm n) : Fm PTm n :=
  distanceBounded (dividedPrefix C z w i) (derivativePrefix C z i) (M*succ p*succ p*A*succ p) B

ipra_subst errorBound

private theorem advance_error (C z w p M A B i : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hw : Γ ⊢[PRAAx] bounded w p (succ p)) (dzw : Γ ⊢[PRAAx] distanceBounded w z A B)
    (slope : Γ ⊢[PRAAx] bounded (derivativePrefix C z i) (M*succ p*succ p) one)
    (ih : Γ ⊢[PRAAx] errorBound C z w p M A B i) :
    Γ ⊢[PRAAx] errorBound C z w p M A B (succ i) := by
  let V := derivativePrefix C z i
  let W := dividedPrefix C z w i
  let P := succ p
  let K := M*P*P*A*P
  have hP := Common.one_le_succ (Γ := Γ) p
  have dif := (qsub_congr (divided_succ (Γ := Γ) C z w i) (prefix_succ C z i)).eqTrans
    ((sum_difference_cancel_right _ _ (horner C z i)).eqTrans (product_difference W V w z))
  have first := bounded_product (qsub W V) w K B p P hB hP ih hw
  have second := bounded_product V (qsub w z) (M*P*P) one A B (le_refl one) hB slope dzw
  have hd := positive_product _ _ hB hP
  have s := bounded_sum _ _ _ (B*P) _ (one*B) hd (positive_product _ _ (le_refl one) hB) first second
  have hden := positive_product _ _ hd (positive_product _ _ (le_refl one) hB)
  exact bound_congr dif.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ K B hden hB
      (le_of_eq_add (d := zero) (by dsimp only [K,P]; ipra_ring)) s)

theorem divided_derivative_bound (C z w p M A B : PTm n)
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) (hz : Γ ⊢[PRAAx] bounded z p (succ p))
    (hw : Γ ⊢[PRAAx] bounded w p (succ p)) (hB : Γ ⊢[PRAAx] le one B)
    (dzw : Γ ⊢[PRAAx] distanceBounded w z A B) :
    Γ ⊢[PRAAx] distanceBounded (dividedValue C z w) (GaussianRationalHornerDerivative.evaluate C z)
      (M*succ p*succ p*A*succ p) B := by
  let s (t : PTm n) := Syn.shift t
  let i := length C
  have hs : Γ.map Fm.shift ⊢[PRAAx] coefficientBounds (s C) (s M) := by
    simpa only [s,Fm.shift,Syn.shift,subst_coefficientBounds] using hC.shift
  have zs : Γ.map Fm.shift ⊢[PRAAx] bounded (s z) (s p) (succ (s p)) := by
    simpa only [s,Syn.shift,PTm.subst_succ] using shift_bounded hz
  have ws : Γ.map Fm.shift ⊢[PRAAx] bounded (s w) (s p) (succ (s p)) := by
    simpa only [s,Syn.shift,PTm.subst_succ] using shift_bounded hw
  have ds : Γ.map Fm.shift ⊢[PRAAx] distanceBounded (s w) (s z) (s A) (s B) := by
    simpa only [s,Syn.shift,distanceBounded,GaussianRationalMetric.subst_qsub] using shift_bounded dzw
  have ind : Γ ⊢[PRAAx] (errorBound (s C) (s z) (s w) (s p) (s M) (s A) (s B) (var 0)).subst (Syn.inst i) := by
    refine qfIndAtMost (le_refl i) (le_QF _ _) ?_ ?_
    · ipra_ind_simp [subst_errorBound,s,Syn.subst_inst_shift]
      exact bound_congr ((qsub_congr (divided_zero C z w) (prefix_zero C z)).eqTrans (qsub_self _)).eqSymm
        (.eqRefl _) (.eqRefl _) (zero_bounded _ B hB)
    · ipra_ind_simp [subst_errorBound,s,subst_repl_shift,
        show Syn.shift (length C) = length (Syn.shift C) by simp [Syn.shift]]
      refine .impI ?_
      let j : PTm (n+1) := var 0
      let Δ := lt j (length (s C)) :: errorBound (s C) (s z) (s w) (s p) (s M) (s A) (s B) j :: Γ.map Fm.shift
      have live : Δ ⊢[PRAAx] lt j (length (s C)) := Prf.hyp0
      have slope := derivative_prefix_bounded (s C) (s z) (s p) (s M) j zs.wk.wk hs.wk.wk (le_of_lt live)
      have result : Δ ⊢[PRAAx] errorBound (s C) (s z) (s w) (s p) (s M) (s A) (s B) (succ j) :=
        advance_error _ _ _ _ _ _ _ _ (Order.shift_one_le hB).wk.wk ws.wk.wk ds.wk.wk slope Prf.hyp1
      simpa only [Δ,j,i,s,Syn.shift,LeanProofs.IPRA.Foundations.SequenceComposition.subst_length] using result
  have result : Γ ⊢[PRAAx] errorBound C z w p M A B i := by
    ipra_simpa_inst [subst_errorBound,s] using ind
  exact result

end LeanProofs.IPRA.Analysis.GaussianRationalContractiveDifference
