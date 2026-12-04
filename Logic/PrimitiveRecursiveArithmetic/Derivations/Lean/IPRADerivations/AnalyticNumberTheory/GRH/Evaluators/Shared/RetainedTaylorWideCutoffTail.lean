import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorWideWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSharedCutoffTail

/-!
# Shorten the original shared-clock Taylor fold beyond the unit disk

At radius anchor minus two and 1/128, each weighted coefficient
retains a uniform inverse-square row bound. Shortening the shared
Dirichlet cutoff therefore has the same error as on the unit disk.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorWideCutoffTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterMeanZeroTable (rowBody row_body_at)
open GaussianPeriodicSums (rowRadius row_radius_at subst_rowRadius)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply sum_canonical)
open GaussianRationalFubini (columnSumBody rowSumBody)
open GaussianRationalHorner (canonical subst_canonical qmul positive_product)
open GaussianRationalMetric (distanceBounded bounded subst_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power bounded_product bound_congr)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (valueTable)
open NonprincipalTaylorCoefficientProgram (coefficient body data body_at)
open NonprincipalTaylorWeightBounds (summand_factor)
open NonprincipalTaylorWideWeight (radiusNumerator scaledWeight scaled_weight_inverse_square)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorFiniteExponential (cell degree_term interchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightedBody : PTm 2 := multiplyBody body

private def weightedData (C p q A j z : PTm n) : PTm n :=
  pairT (power z j) (data C p q A j)

ipra_subst weightedData [NonprincipalTaylorCoefficientProgram.subst_data]

private theorem weighted_at (C p q A j z i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedBody i (weightedData C p q A j z) ≐
      qmul (entry C (rem (succ i) q)) (scaledWeight p A j (succ i) z) := by
  let t := power z j
  let c := entry C (rem (succ i) q)
  let w := NonprincipalTaylorWeightBounds.weight p A j (succ i)
  have read := (multiply_body_at (Γ := Γ) body t i (data C p q A j)).eqTrans
    (qmul_congr (.eqRefl t) ((body_at i C p q A j).eqTrans (summand_factor C p q A j (succ i))))
  exact read.eqTrans ((qmul_associative t c w).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative t c) (.eqRefl w)).eqTrans (qmul_associative c t w)))

/-- Multiplication by the displaced power is inside the row sum. The
cutoff bound keeps the same constant for every finite degree and window. -/
theorem weighted_coefficient_cutoff_distance (C q H L p a j R z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hH : Γ ⊢[PRAAx] le one H)
    (hrows : Γ ⊢[PRAAx] rowRadius rowBody q C R one)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (coefficient C (H+L) p q (succ a+two) j))
      (qmul (power z j) (coefficient C H p q (succ a+two) j)) R H := by
  let A := succ a+two
  let x := weightedData C p q A j z
  have htail : Γ ⊢[PRAAx] rows (offB weightedBody) H R one (pairT H x) := by
    refine .allI ?_
    let Δ := Γ.map Fm.shift
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let m := succ (s H+i)
    let r := rem m (s q)
    have qs : Δ ⊢[PRAAx] s q ≐ succ (pred (s q)) := by
      simpa only [Δ,s,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift
    have hs : Δ ⊢[PRAAx] rowRadius rowBody (s q) (s C) (s R) one := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_rowRadius,one,ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using hrows.shift
    have cs : Δ ⊢[PRAAx] canonical (s z) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_canonical] using hc.shift
    have zs : Δ ⊢[PRAAx] bounded (s z) (radiusNumerator (s a)) (num 128) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_bounded,NonprincipalTaylorWideWeight.subst_radiusNumerator,
        PTm.subst_num] using hz.shift
    have char := row_radius_at rowBody _ _ _ _ r hs (rem_lt' qs m)
    rw [row_body_at] at char
    have hm : Δ ⊢[PRAAx] le one m := Common.one_le_succ _
    have hw := scaled_weight_inverse_square (s p) (s a) (s j) m (s z) hm cs zs
    have read := (offset_at (Γ := Δ) weightedBody (s H) i
      (weightedData (s C) (s p) (s q) (succ (s a)+two) (s j) (s z))).eqTrans
      (weighted_at (s C) (s p) (s q) (succ (s a)+two) (s j) (s z) (s H+i))
    simpa only [Δ,s,i,x,A,m,Syn.shift,subst_pairT,subst_weightedData,PTm.subst_add,two,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      (bound_congr read.eqSymm (Common.mul_one_right _) (.eqRefl _)
        (bounded_product _ _ _ _ _ _ (le_refl one) (positive_product _ _ hm hm) char hw))
  have interval := tail_bound (offB weightedBody) H L R one (pairT H x) hH (le_refl one) htail
  have split :=
    (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) weightedBody H L x) (.eqRefl _)).eqTrans
      (qadd_sub_cancel _ _ (sum_canonical (offB weightedBody) L (pairT H x)))
  have read (m : PTm n) :=
    sum_multiply (Γ := Γ) body (power z j) m (data C p q A j)
  have align := (qsub_congr (read (H+L)).eqSymm (read H).eqSymm).eqTrans split
  exact bound_congr align.eqSymm (.eqRefl _) (one_mul _) interval

def reducedAnchor (J : PTm n) : PTm n := monus (anchor J) (num 3)
def wideRadiusNumerator (J : PTm n) : PTm n := radiusNumerator (reducedAnchor J)

ipra_subst reducedAnchor [QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst wideRadiusNumerator [NonprincipalTaylorWideWeight.subst_radiusNumerator]

theorem anchor_decomposition (J : PTm n) : Γ ⊢[PRAAx] anchor J ≐ succ (reducedAnchor J)+two := by
  have hp : Γ ⊢[PRAAx] le one (J+num 12) :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
  have ha : Γ ⊢[PRAAx] le (pw two (num 10)) (anchor J) :=
    le_congr (Common.mul_one_right _ ) (.eqRefl _)
      (mul_le_mul_left (pw two (num 10)) (pw_one_le hp two))
  have h : Γ ⊢[PRAAx] le (num 3) (anchor J) :=
    le_trans (le_congr (.eqRefl _) (pw_numeral 2 10).eqSymm
      (le_of_eq_add (d := num 1021) (by ipra_ring))) ha
  exact (eq_add_of_le h).eqTrans (by unfold reducedAnchor; ipra_ring)

private theorem one_degree (q b J c p z H L j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hH : Γ ⊢[PRAAx] le one H) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (wideRadiusNumerator J) (num 128)) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (columnSumBody cell) j (pairT (H+L) (RetainedTaylorSharedCutoffTail.data q b J c p z)))
      (inst2 (columnSumBody cell) j (pairT H (RetainedTaylorSharedCutoffTail.data q b J c p z)))
      (pw (num 3) (num 8)) H := by
  let T := entry (block q) b
  let V := valueTable (sndT T) q (fstT T) c
  let A := anchor J
  let a := reducedAnchor J
  let R : PTm n := pw (num 3) (num 8)
  have hrows := CorrectedCharacterAbel.retained_original_radius q b c (Common.one_le_of_pos hq) hb
  have h := weighted_coefficient_cutoff_distance V q H L p a j R z hq hH hrows hc hz
  have read (N : PTm n) :
      Γ ⊢[PRAAx] inst2 (columnSumBody cell) j (pairT N (RetainedTaylorSharedCutoffTail.data q b J c p z)) ≐
        qmul (power z j) (coefficient V N p q (succ a+two) j) := by
    have d : Γ ⊢[PRAAx] coefficient V N p q A j ≐ coefficient V N p q (succ a+two) j := by
      ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,anchor_decomposition J,.eqRefl _]
    exact (degree_term V p q A z j N).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) d))
  exact distance_congr (read (H+L)).eqSymm (read H).eqSymm (.eqRefl _) (.eqRefl _) h

/-- The original finite Taylor fold may be shortened on the disk of
radius anchor minus two and 1/128 with the same dyadic cutoff budget. -/
theorem shared_cutoff_distance (q b J c p z H L d : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hH : Γ ⊢[PRAAx] le one H) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (wideRadiusNumerator J) (num 128)) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowSumBody cell) (H+L) (pairT (succ d) (RetainedTaylorSharedCutoffTail.data q b J c p z)))
      (sum (rowSumBody cell) H (pairT (succ d) (RetainedTaylorSharedCutoffTail.data q b J c p z)))
      (succ d*pw (num 3) (num 8)) H := by
  let x := RetainedTaylorSharedCutoffTail.data q b J c p z
  let f := columnSumBody cell
  let R : PTm n := pw (num 3) (num 8)
  have comparisons : Γ ⊢[PRAAx] termsDistance f f (succ d) (pairT (H+L) x) (pairT H x) R H := by
    refine .allI (.impI ?_)
    let sh (a : PTm n) := Syn.shift a
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh (succ d)) :: Γ.map Fm.shift
    have qs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
    have bs : Δ ⊢[PRAAx] lt (sh b) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,GeneratedExponentTables.subst_count] using hb.shift.wk
    have cs : Δ ⊢[PRAAx] canonical (sh z) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_canonical] using hc.shift.wk
    have zs : Δ ⊢[PRAAx] bounded (sh z) (wideRadiusNumerator (sh J)) (num 128) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,subst_wideRadiusNumerator,PTm.subst_num] using hz.shift.wk
    simpa only [Δ,sh,i,R,x,f,Syn.shift,subst_pairT,RetainedTaylorSharedCutoffTail.subst_data,PTm.subst_add,
      PTm.subst_num,subst_ap2,pw,ConciseIPRA.PTm.subst_succ] using
      one_degree (sh q) (sh b) (sh J) (sh c) (sh p) (sh z) (sh H) (sh L) i qs bs (Order.shift_one_le hH).wk cs zs
  let T := entry (block q) b
  let V := valueTable (sndT T) q (fstT T) c
  exact distance_congr (interchange V p q (anchor J) z (H+L) d) (interchange V p q (anchor J) z H d)
    (.eqRefl _) (.eqRefl _) (sum_distance f f _ _ _ _ _ hH comparisons)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorWideCutoffTail
