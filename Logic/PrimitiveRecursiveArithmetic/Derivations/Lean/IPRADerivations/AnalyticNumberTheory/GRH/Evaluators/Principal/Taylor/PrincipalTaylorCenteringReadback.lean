import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCenteredTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorMeanPoleReadback

/-! Split the exact principal coefficient into its centered periodic
part and its constant rational density, retaining the literal
weighted row and the original positive index. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenteringReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open GaussianRationalHorner (canonical qadd qmul qmul_canonical ofGaussian_canonical)
open GaussianRationalReciprocal (power)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qsub_add_cancel)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalRowElimination (distribute_right)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum sum_multiply sum_add sum_congr_bounded multiplyBody multiply_body_at)
open GaussianDominantPairAlgebra (radiusPoint)
open PrincipalTaylorPoleCorrection (mean subst_mean)
open PrincipalTaylorCommonHead (coefficient_eq unitSample unitTable unit_entry subst_unitTable)
open PrincipalMeanFreeTable (centeredTable centered_entry subst_centeredTable)
open PrincipalTaylorPoleLinear (weightedCoefficient weighted_coefficient_at)
open PrincipalTaylorHarmonicIncrement (input)
open QuarticTaylorCoefficientProgram (negativeLog)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst input [QuarticTaylorCoefficientProgram.subst_negativeLog]
ipra_subst weightedCoefficient [GaussianDominantPairAlgebra.subst_radiusPoint]

def plainData (p A z j : PTm n) : PTm n := pairT (pairT p A) (pairT z j)

def plainBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  weightedCoefficient (fstT x) (sndT x) (fstT y) (succ (var 0)) (sndT y)

def plainCoefficient (N p A z j : PTm n) : PTm n := sum plainBody N (plainData p A z j)

ipra_subst plainData

theorem plain_at (p A z j i : PTm n) :
    Γ ⊢[PRAAx] inst2 plainBody i (plainData p A z j) ≐ weightedCoefficient p A z (succ i) j := by
  have hp : Γ ⊢[PRAAx] fstT (plainData p A z j) ≐ pairT p A := fst_pair _ _
  have hz : Γ ⊢[PRAAx] sndT (plainData p A z j) ≐ pairT z j := snd_pair _ _
  simp only [plainBody,inst2,subst_weightedCoefficient,subst_fstT,subst_sndT,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (weightedCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
    [(congrFst hp).eqTrans (fst_pair _ _),(congrSnd hp).eqTrans (snd_pair _ _),
      (congrFst hz).eqTrans (fst_pair _ _),.eqRefl _,(congrSnd hz).eqTrans (snd_pair _ _)]

private def scaledData (T p q A j z : PTm n) : PTm n :=
  pairT (power z j) (NonprincipalTaylorCoefficientProgram.data T p q A j)

ipra_subst scaledData [NonprincipalTaylorCoefficientProgram.subst_data]

private abbrev scaledBody : PTm 2 := multiplyBody NonprincipalTaylorCoefficientProgram.body

private theorem scaled_at (T p q A z j i : PTm n) :
    Γ ⊢[PRAAx] inst2 scaledBody i (scaledData T p q A j z) ≐
      qmul (entry T (rem (succ i) q)) (weightedCoefficient p A z (succ i) j) := by
  let Z := power z j
  let W := NonprincipalTaylorWeightBounds.weight p A j (succ i)
  let U := entry T (rem (succ i) q)
  have row := (NonprincipalTaylorCoefficientProgram.body_at (Γ := Γ) i T p q A j).eqTrans
    (NonprincipalTaylorWeightBounds.summand_factor T p q A j (succ i))
  have pull : Γ ⊢[PRAAx] qmul Z (qmul U W) ≐ qmul U (qmul Z W) :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))
  exact (multiply_body_at NonprincipalTaylorCoefficientProgram.body Z i _).eqTrans
    ((qmul_congr (.eqRefl _) row).eqTrans (pull.eqTrans
      (qmul_congr (.eqRefl _) (weighted_coefficient_at p A z (succ i) j (Common.one_le_succ i)).eqSymm)))

private theorem center_at (q p A z j i : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] inst2 scaledBody i (scaledData (unitTable q) p q A j z) ≐
      qadd (inst2 scaledBody i (scaledData (centeredTable q) p q A j z))
        (inst2 (multiplyBody plainBody) i (pairT (mean q) (plainData p A z j))) := by
  let U := unitTable q
  let T := centeredTable q
  let M := mean q
  let N := succ i
  let W := weightedCoefficient p A z N j
  let c := unitSample q (rem N q)
  have live : Γ ⊢[PRAAx] lt (rem N q) q := rem_lt' hq N
  have source : Γ ⊢[PRAAx] entry U (rem N q) ≐ c := unit_entry q (rem N q) live
  have centered : Γ ⊢[PRAAx] entry T (rem N q) ≐ GaussianRationalMetric.qsub c M :=
    centered_entry q (rem N q) live
  have closes : Γ ⊢[PRAAx] qadd (GaussianRationalMetric.qsub c M) M ≐ c :=
    (GaussianRationalLinearProduct.qadd_commutative _ _).eqTrans
      (GaussianRationalLinearProduct.add_sub_right M c (ofGaussian_canonical _ _ (le_refl one)))
  have recover : Γ ⊢[PRAAx] entry U (rem N q) ≐ qadd (entry T (rem N q)) M :=
    source.eqTrans (closes.eqSymm.eqTrans (qadd_congr centered.eqSymm (.eqRefl _)))
  have meanRow : Γ ⊢[PRAAx] inst2 (multiplyBody plainBody) i (pairT M (plainData p A z j)) ≐ qmul M W :=
    (multiply_body_at plainBody M i (plainData p A z j)).eqTrans (qmul_congr (.eqRefl _) (plain_at p A z j i))
  exact (scaled_at U p q A z j i).eqTrans
    ((qmul_congr recover (.eqRefl _)).eqTrans ((distribute_right _ _ _).eqTrans
      (qadd_congr (scaled_at T p q A z j i).eqSymm meanRow.eqSymm)))

/-- This is the exact finite decomposition, with no rounding or
asymptotic replacement of the density. -/
theorem decomposition (q N p A z j : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    let Z := power z j
    Γ ⊢[PRAAx] qmul Z (PrincipalTaylorCoefficientProgram.coefficient N p q A j) ≐
      qadd (qmul Z (NonprincipalTaylorCoefficientProgram.coefficient (centeredTable q) N p q A j))
        (qmul (mean q) (plainCoefficient N p A z j)) := by
  let Z := power z j
  let X := scaledData (unitTable q) p q A j z
  let Y := scaledData (centeredTable q) p q A j z
  let W := pairT (mean q) (plainData p A z j)
  let m := multiplyBody plainBody
  let l : PTm 2 := inst2 scaledBody (var 0) (fstT (var 1))
  let r : PTm 2 := inst2 m (var 0) (sndT (var 1))
  let g := GaussianRationalFiniteSum.addBody l r
  let x := pairT Y W
  have left_at {k : ℕ} {Δ : List (Fm PTm k)} (i y w : PTm k) :
      Δ ⊢[PRAAx] inst2 l i (pairT y w) ≐ inst2 scaledBody i y := by
    change Δ ⊢[PRAAx] Syn.subst ![i,pairT y w] l ≐ _
    simp only [l,subst_inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrInst2 scaledBody (.eqRefl _) (fst_pair _ _)
  have right_at {k : ℕ} {Δ : List (Fm PTm k)} (i y w : PTm k) :
      Δ ⊢[PRAAx] inst2 r i (pairT y w) ≐ inst2 m i w := by
    change Δ ⊢[PRAAx] Syn.subst ![i,pairT y w] r ≐ _
    simp only [r,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrInst2 m (.eqRefl _) (snd_pair _ _)
  have left : Γ ⊢[PRAAx] sum l N x ≐ sum scaledBody N Y := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [x,Syn.shift,subst_pairT] using left_at (var 0) (Syn.shift Y) (Syn.shift W)
  have right : Γ ⊢[PRAAx] sum r N x ≐ sum m N W := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [x,Syn.shift,subst_pairT] using right_at (var 0) (Syn.shift Y) (Syn.shift W)
  have reindex : Γ ⊢[PRAAx] sum scaledBody N X ≐ sum g N x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let s (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (s N) :: Γ.map Fm.shift
    have hq' : Δ ⊢[PRAAx] s q ≐ succ (pred (s q)) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
    let ys := scaledData (centeredTable (s q)) (s p) (s q) (s A) (s j) (s z)
    let ws := pairT (mean (s q)) (plainData (s p) (s A) (s z) (s j))
    have read : Δ ⊢[PRAAx] inst2 g i (pairT ys ws) ≐ qadd (inst2 scaledBody i ys) (inst2 m i ws) := by
      simp only [g,GaussianRationalFiniteSum.inst2_addBody]
      exact qadd_congr (left_at i ys ws) (right_at i ys ws)
    simpa only [Δ,s,i,x,X,Y,W,Syn.shift,subst_scaledData,subst_unitTable,subst_centeredTable,subst_mean,
      subst_plainData,subst_pairT,ys,ws] using (center_at (s q) (s p) (s A) (s z) (s j) i hq').eqTrans read.eqSymm
  have split_sums : Γ ⊢[PRAAx] sum scaledBody N X ≐
      qadd (sum scaledBody N Y) (sum m N W) :=
    reindex.eqTrans ((GaussianRationalFiniteSum.sum_add l r N x).eqTrans (qadd_congr left right))
  have center := sum_multiply (Γ := Γ) NonprincipalTaylorCoefficientProgram.body Z N
    (NonprincipalTaylorCoefficientProgram.data (centeredTable q) p q A j)
  have full := sum_multiply (Γ := Γ) NonprincipalTaylorCoefficientProgram.body Z N
    (NonprincipalTaylorCoefficientProgram.data (unitTable q) p q A j)
  have dens := sum_multiply (Γ := Γ) plainBody (mean q) N (plainData p A z j)
  exact (qmul_congr (.eqRefl _) (coefficient_eq q N p A j hq).eqSymm).eqTrans
    (full.eqSymm.eqTrans (split_sums.eqTrans (qadd_congr center dens)))

/-- The difference of the all-ones coefficient folds is exactly their
literal positive-index suffix. -/
theorem plain_cutoff (H L p A z j : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalMetric.qsub (plainCoefficient (H+L) p A z j) (plainCoefficient H p A z j) ≐
      sum (offB plainBody) L (pairT H (plainData p A z j)) :=
  (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split plainBody H L (plainData p A z j)) (.eqRefl _)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel _ _ (GaussianRationalFiniteSum.sum_canonical _ _ _))

theorem plain_cutoff_row (H p A z j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB plainBody) i (pairT H (plainData p A z j)) ≐
      weightedCoefficient p A z (succ (H+i)) j :=
  (GaussianRationalFiniteProduct.offset_at plainBody H i (plainData p A z j)).eqTrans
    (plain_at p A z j (H+i))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenteringReadback
