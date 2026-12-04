import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportWeightedHead
import IPRADerivations.Analysis.Series.ReciprocalSquares.ReciprocalSquareTail

/-! The finite reciprocal-square tail of the prescribed report weights. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportTailWeights

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Signum (sg)
open GaussianCoefficientNameBounds (unit unit_positive)
open RetainedLeftBinWeights (weightNumerator weightDenominator subst_weightDenominator)
open RetainedReportWeightedHead (weightBody weight_body_at)
open Products (fact)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem point (J H j : PTm n) (pos : Γ ⊢[PRAAx] le one j) (above : Γ ⊢[PRAAx] le H j) :
    Γ ⊢[PRAAx] le ((j*j)*weightNumerator J H j) ((num 4*H)*weightDenominator J) := by
  let F := fact (succ J)
  let Q := quo F j
  have bitZero : Γ ⊢[PRAAx] ltBit j H ≐ zero :=
    .orE (lt_bit_cases j H) Prf.hyp0 (le_lt_absurd _ above.wk ((lt_bit_one_iff j H).wk.iffMp Prf.hyp0))
  have bitOne := (congrMonus (.eqRefl one) bitZero).eqTrans (monus_zero one)
  have ne : Γ ⊢[PRAAx] neg (j ≐ zero) :=
    .impI (.impE (Common.ne_of_lt pos).wk Prf.hyp0.eqSymm)
  have atWeight : Γ ⊢[PRAAx] weightNumerator J H j ≐ num 4*H*(Q*Q) := by
    unfold weightNumerator
    exact (congrAdd (congrMul (eqb_of_ne ne) (.eqRefl _)) (congrMul (Common.sg_of_one_le pos)
      (congrAdd (congrMul bitZero (.eqRefl _)) (congrMul bitOne (.eqRefl _))))).eqTrans (by ipra_ring)
  have read : Γ ⊢[PRAAx] (j*j)*weightNumerator J H j ≐ (num 4*H)*((j*Q)*(j*Q)) :=
    (congrMul (.eqRefl (j*j)) atWeight).eqTrans (by ipra_ring)
  exact le_congr read.eqSymm (.eqRefl _)
    (mul_le_mul_left (num 4*H) (sq_le_sq (Division.mul_quo_le (Common.pos_of_one_le pos))))

private def weightF : PR 2 := PTm.toPR weightBody

private theorem weight_call (J H j : PTm n) :
    Γ ⊢[PRAAx] ap2 weightF j (pairT J H) ≐ weightNumerator J H j :=
  (toPR_eq weightBody ![j,pairT J H]).eqTrans (weight_body_at J H j)

/-- Tail of the weight sequence from the original bin `c`, over `r` bins. -/
def tailWeight (J H c r : PTm n) : PTm n :=
  ap2 (sumF (offB weightBody)) r (pairT c (pairT J H))

ipra_subst tailWeight [subst_ap2,subst_pairT]

private theorem tail_as_offset (J H L r : PTm n) :
    Γ ⊢[PRAAx] tailWeight J H (succ L) r ≐ ReciprocalSquareTail.tailSum weightF L r (pairT J H) := by
  let s (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  have all : Γ ⊢[PRAAx] .all (tailWeight (s J) (s H) (succ (s L)) i ≐
      ReciprocalSquareTail.tailSum weightF (s L) i (pairT (s J) (s H))) := by
    ipra_qfind [s,i,subst_tailWeight, ReciprocalSquareTail.subst_tailSum,
      PTm.subst_succ, subst_pairT]
    · exact (sum_zero _ _).eqTrans (ReciprocalSquareTail.tailSum_zero _ _ _).eqSymm
    · let law := tailWeight (s J) (s H) (succ (s L)) i ≐
        ReciprocalSquareTail.tailSum weightF (s L) i (pairT (s J) (s H))
      let Δ := law :: Γ.map Fm.shift
      let j := succ (s L+i)
      have ih : Δ ⊢[PRAAx] law := Prf.hyp0
      have weightRead : Δ ⊢[PRAAx] inst2 (offB weightBody) i (pairT (succ (s L)) (pairT (s J) (s H))) ≐
          ap2 weightF j (pairT (s J) (s H)) :=
        (inst2_offB_pair _ _ _ _).eqTrans
          ((congrInst2 weightBody (succ_add _ _) (.eqRefl _)).eqTrans
            ((weight_body_at _ _ _).eqTrans (weight_call _ _ _).eqSymm))
      exact (sum_succ _ _ _).eqTrans ((congrAdd ih weightRead).eqTrans
        (ReciprocalSquareTail.tailSum_succ _ _ _ _).eqSymm)
  ipra_simpa_inst [s,i,Fm.subst_eq,subst_tailWeight,ReciprocalSquareTail.subst_tailSum,PTm.subst_succ,subst_pairT]
    using all.allE r

/-- A tail starting at `L+1 ≥ H` obeys the literal reciprocal-square bound. -/
theorem tail_weight_majorant (J H L r : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (above : Γ ⊢[PRAAx] le H (succ L)) :
    Γ ⊢[PRAAx] le (L*tailWeight J H (succ L) r) ((num 4*H)*weightDenominator J) := by
  let s (a : PTm n) := Syn.shift a
  let j : PTm (n+1) := succ (s L+var 0)
  let K := (num 4*H)*weightDenominator J
  have majorant : Γ ⊢[PRAAx] ReciprocalSquareTail.majorant weightF one L K (pairT J H) := by
    refine .allI ?_
    have up : Γ.map Fm.shift ⊢[PRAAx] le (s H) (succ (s L)) := by
      simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_succ] using above.shift
    have hj : Γ.map Fm.shift ⊢[PRAAx] le (s H) j :=
      le_trans up (Order.succ_le_succ (le_add_right (s L) (var 0)))
    have cap := point (s J) (s H) j (Common.one_le_succ _) hj
    have cast := (congrMul (Γ := Γ.map Fm.shift) (congrMul (one_mul j) (.eqRefl j)) (weight_call (s J) (s H) j))
    have out := le_congr cast.eqSymm (.eqRefl _) cap
    simpa only [s,K,j,Syn.shift,subst_pairT,PTm.subst_mul,PTm.subst_num,subst_weightDenominator,
      one,PTm.subst_succ,PTm.subst_zero] using out
  refine le_congr ?_ (.eqRefl _) (ReciprocalSquareTail.uniform weightF one L r K (pairT J H) hL majorant)
  exact congrMul (one_mul L) (tail_as_offset J H L r).eqSymm

/-- All dyadic tails have scaled weight at most five times the original denominator. -/
theorem dyadic_tail_weight (J H k r : PTm n) (hH : Γ ⊢[PRAAx] le (num 5) H) :
    Γ ⊢[PRAAx] le (unit k*tailWeight J H (unit k*H) r) (num 5*weightDenominator J) := by
  let c := unit k*H
  let L := pred c
  let D := weightDenominator J
  let W := tailWeight J H c r
  have Hpos : Γ ⊢[PRAAx] le one H := le_trans (Common.one_le_succ (num 4)) hH
  have Hc : Γ ⊢[PRAAx] le H c := le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H (unit_positive k))
  have small : Γ ⊢[PRAAx] le (num 5) c := le_trans hH Hc
  have cForm : Γ ⊢[PRAAx] c ≐ succ L := Common.pos_of_one_le (le_trans Hpos Hc)
  have lowL : Γ ⊢[PRAAx] le (num 4) L := Common.le_of_lt_succ (le_congr (.eqRefl _) cForm small)
  have mass : Γ ⊢[PRAAx] le (L*W) ((num 4*H)*D) :=
    le_congr (congrMul (.eqRefl _) (congrAp2 (sumF (offB weightBody)) (.eqRefl r)
      (congrPairT cForm.eqSymm (.eqRefl _)))) (.eqRefl _)
      (tail_weight_majorant J H L r (le_trans (Common.one_le_succ (num 3)) lowL)
        (le_congr (.eqRefl _) cForm Hc))
  have geometry : Γ ⊢[PRAAx] le (num 4*c) (num 5*L) :=
    le_congr (congrMul (.eqRefl _) cForm.eqSymm) (.eqRefl _)
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (num 4*L) lowL))
  have paid : Γ ⊢[PRAAx] le (num 4*H*(unit k*W)) (num 4*H*(num 5*D)) :=
    le_congr (by dsimp only [c]; ipra_ring) (by ipra_ring)
      (le_trans (mul_le_mul_right W geometry)
        (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 5) mass)))
  exact Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_succ (num 3)) Hpos) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportTailWeights
