import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorFiniteExponential

/-! # Shorten the Dirichlet cutoff in the shared-clock Taylor fold -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorSharedCutoffTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GeneratedExponentTables (block count subst_block subst_count)
open NonprincipalExponentCoefficient (valueTable subst_valueTable)
open NonprincipalTaylorCoefficientProgram (coefficient)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open GaussianRationalFubini (rowSumBody columnSumBody)
open RetainedTaylorFiniteExponential (cell degree_term interchange)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded bounded shift_bounded_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalReciprocal (power bounded_power bound_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The shared-clock fold uses this single record for each retained row. -/
def data (q b J c p z : PTm n) : PTm n :=
  let T := entry (block q) b
  RetainedTaylorFiniteExponential.data (valueTable (sndT T) q (fstT T) c) p q (anchor J) z

ipra_subst data [RetainedTaylorFiniteExponential.subst_data,subst_entry,subst_block,subst_valueTable]

private theorem one_degree (q b J c p z H L j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hH : Γ ⊢[PRAAx] le one H) (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (columnSumBody cell) j (pairT (H+L) (data q b J c p z)))
      (inst2 (columnSumBody cell) j (pairT H (data q b J c p z)))
      (pw (num 3) (num 8)) H := by
  let T := entry (block q) b
  let V := valueTable (sndT T) q (fstT T) c
  let A := anchor J
  let K := power z j
  let R : PTm n := pw (num 3) (num 8)
  have hK : Γ ⊢[PRAAx] bounded K one one :=
    bound_congr (.eqRefl _) (pw_base_one j) (pw_base_one j) (bounded_power _ _ _ _ (le_refl one) hz)
  have hc : Γ ⊢[PRAAx] distanceBounded (coefficient V (H+L) p q A j) (coefficient V H p q A j) R H :=
    NonprincipalTaylorCutoffTail.retained_cutoff_distance q b H L c p J j hq hb hH
  have hp : Γ ⊢[PRAAx] distanceBounded
      (qmul K (coefficient V (H+L) p q A j)) (qmul K (coefficient V H p q A j)) R H :=
    GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ hH hK hc
  have row_eq (m : PTm n) : Γ ⊢[PRAAx]
      inst2 (columnSumBody cell) j (pairT m (data q b J c p z)) ≐ qmul K (coefficient V m p q A j) :=
    (degree_term V p q A z j m).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _)
  exact distance_congr (row_eq (H+L)).eqSymm (row_eq H).eqSymm (.eqRefl _) (.eqRefl _) hp

/-- The original inverse-square cutoff estimate can be summed over the
whole finite Taylor degree, before comparing the row exponentials with
their named analytic values. -/
theorem shared_cutoff_distance (q b J c p z H L d : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hH : Γ ⊢[PRAAx] le one H) (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowSumBody cell) (H+L) (pairT (succ d) (data q b J c p z)))
      (sum (rowSumBody cell) H (pairT (succ d) (data q b J c p z)))
      (succ d*pw (num 3) (num 8)) H := by
  let x := data q b J c p z
  let f := columnSumBody cell
  let R : PTm n := pw (num 3) (num 8)
  have rows : Γ ⊢[PRAAx] termsDistance f f (succ d) (pairT (H+L) x) (pairT H x) R H := by
    refine .allI (.impI ?_)
    let sh (a : PTm n) := Syn.shift a
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh (succ d)) :: Γ.map Fm.shift
    have qs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
    have bs : Δ ⊢[PRAAx] lt (sh b) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using hb.shift.wk
    have zs : Δ ⊢[PRAAx] bounded (sh z) one one := by
      simpa only [Δ,sh,Syn.shift,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
        (shift_bounded_one hz).wk
    simpa only [Δ,sh,i,R,x,f,Syn.shift,subst_pairT,subst_data,PTm.subst_add,PTm.subst_num,subst_ap2,pw,
      ConciseIPRA.PTm.subst_succ] using
      one_degree (sh q) (sh b) (sh J) (sh c) (sh p) (sh z) (sh H) (sh L) i qs bs (Order.shift_one_le hH).wk zs
  let T := entry (block q) b
  let V := valueTable (sndT T) q (fstT T) c
  exact distance_congr (interchange V p q (anchor J) z (H+L) d) (interchange V p q (anchor J) z H d)
    (.eqRefl _) (.eqRefl _) (sum_distance f f _ _ _ _ _ hH rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorSharedCutoffTail
