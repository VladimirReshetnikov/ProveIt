import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexMargin
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! An explicit raw lower margin pays the original principal grid test
without requiring the error itself to be smaller than `1/D`. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPrescribedAcceptance

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq)
open CountedGridResolutionTerm (majorantT precisionExponentT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRootSchedule (subst_binaryLength)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalLowerBounds (lower lower_from_representation lower_to_cleared)
open GaussianRationalMetric (distanceBounded squaredTolerance qnormSq)
open GeneratedVertexNormSamples (principalValue)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT)
open PrincipalTaylorPrescribedAgreement (sample scorer_vertex)
open PrincipalTaylorPrescribedBudget (majorantBits prescribedStage)
open QuadraticRightBoxGrid (centeredVertex)
open RationalIntegerNormalization (normalize subst_normalize)
open RightGridVertexMargin (activeVertexContext liftGrid lift_sampling_precision)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact raw margin needed when the comparison error is `1/U`:
the absolute radius is `1/D + 1/U`. -/
def rawMargin (r D U : PTm n) : Fm PTm n := lower r (U+D) (D*U)

private theorem scorer_lower (r t D U : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hU : Γ ⊢[PRAAx] le one U)
    (href : Γ ⊢[PRAAx] rawMargin r D U) (herr : Γ ⊢[PRAAx] distanceBounded r t one U) :
    Γ ⊢[PRAAx] lower t one D := by
  let B := D*U
  let E := rawDen t
  let T := rawGaussian t
  have hB := positive_product D U hD hU
  have budget : Γ ⊢[PRAAx] le (one*B) (D*U) := le_congr (one_mul B).eqSymm (.eqRefl _) (le_refl _)
  have dist := distance_radius_mono _ _ _ _ _ _ hU hB budget herr
  have ht := GaussianRationalLowerWithError.lower_after_error r t U D B hD hB href dist
  have clear := lower_to_cleared t T E U B (raw_den_positive t) hB (raw_represents t) ht
  have hUU := positive_product U U hU hU
  have scaled : Γ ⊢[PRAAx] le ((U*U)*(one*one*(E*E))) ((U*U)*(D*D*normSq T)) :=
    le_congr (by ipra_ring) (by unfold B; ipra_ring) clear
  exact lower_from_representation t T E one D (raw_den_positive t) hD (raw_represents t)
    (Common.mul_cancel_le hUU scaled)

/-- A lower bound on the literal principal sample pays the squared
norm threshold of the original rational grid guard. -/
theorem vertex_of_lower (q J D S H i j : PTm n)
    (h : Γ ⊢[PRAAx] lower (principalValue q J (samplingPrecisionT D) (centeredVertex J S H i j)) one D) :
    Γ ⊢[PRAAx] PrincipalRightRationalGrid.vertexGuard q J (samplingPrecisionT D) D S H i j := by
  have eq : Γ ⊢[PRAAx] squaredTolerance one D ≐ normalize (ZT.ofNat one) (D*D) := by
    unfold squaredTolerance
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with [one_mul one,.eqRefl _]
      using [subst_normalize, ZT.subst, ZT.ofNat]
  exact RationalArgmin.rationalLE_congr eq (.eqRefl _) h

/-- This accepts the actual rational score at the original Taylor
stage. The certified raw value supplies the extra margin. -/
theorem principal_vertex (r q J D S H i j U : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hU : Γ ⊢[PRAAx] le one U)
    (href : Γ ⊢[PRAAx] rawMargin r D U)
    (herr : Γ ⊢[PRAAx] distanceBounded r (principalValue q J (samplingPrecisionT D) (centeredVertex J S H i j))
      one U) :
    Γ ⊢[PRAAx] PrincipalRightRationalGrid.vertexGuard q J (samplingPrecisionT D) D S H i j := by
  let t := principalValue q J (samplingPrecisionT D) (centeredVertex J S H i j)
  have h := scorer_lower r t D U hD hU href herr
  exact vertex_of_lower q J D S H i j h

ipra_subst majorantT [pw,subst_ap2,PTm.subst_num]
ipra_subst precisionExponentT [subst_binaryLength,subst_majorantT,PTm.subst_num,two]
ipra_subst resolutionT [subst_precisionExponentT,pw,subst_ap2,two]
ipra_subst majorantBits [subst_binaryLength,subst_majorantT,PTm.subst_num,two]

/-- An exact sufficient premise for the original principal scorer, with
its actual generated mesh and original counted resolution. -/
def prescribedMargins (q J L s : PTm n) (Γ : List (Fm PTm n)) : Prop :=
  let H := J+num 8
  let D := resolutionT q L H
  let Δ := activeVertexContext q L H D Γ
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let s' := liftGrid s
  let H' := J'+num 8
  let D' := resolutionT q' L' H'
  let S := denominatorT q' L' H' D'
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let z := centeredVertex J' S H' i j
  Δ ⊢[PRAAx] rawMargin (sample q' J' L' s' i S j (S*H') S z) D' (unit s')

/-- Reduce the principal grid bit to a proof for one active vertex in
the exact lifted report context. -/
theorem principal_accepts_of_vertices (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hrow :
      let H := J+num 8
      let D := resolutionT q L H
      let Δ := activeVertexContext q L H D Γ
      let q' := liftGrid q
      let J' := liftGrid J
      let L' := liftGrid L
      let H' := J'+num 8
      let D' := resolutionT q' L' H'
      let S := denominatorT q' L' H' D'
      let i : PTm (n+2) := var 1
      let j : PTm (n+2) := var 0
      (Δ ⊢[PRAAx] le one q') →
      (Δ ⊢[PRAAx] le (num 8) L') →
      (Δ ⊢[PRAAx] le (firstT q' L' H' D') i) →
      (Δ ⊢[PRAAx] le i (num 4*S)) →
      (Δ ⊢[PRAAx] le j (two*H'*S)) →
      (Δ ⊢[PRAAx] PrincipalRightRationalGrid.vertexGuard q' J' (samplingPrecisionT D') D' S H' i j)) :
    let H := J+num 8
    Γ ⊢[PRAAx] RightGridAcceptance.principalBit q J L H (resolutionT q L H) ≐ one := by
  let H := J+num 8
  let D := resolutionT q L H
  let Δ := activeVertexContext q L H D Γ
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let D' := resolutionT q' L' H'
  let S := denominatorT q' L' H' D'
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  have height : liftGrid H = H' := by simp only [liftGrid,H,H',J',Syn.shift,PTm.subst_add,PTm.subst_num]
  have res : liftGrid D = D' := by
    simp only [liftGrid,D,H,H',D',q',J',L',Syn.shift,subst_resolutionT,PTm.subst_add,PTm.subst_num]
  have den : liftGrid (denominatorT q L H D) = S := by
    simp only [liftGrid,S,q',L',Syn.shift,PrincipalRightGridFormula.subst_denominatorT]
    exact congrArg₂ (denominatorT q' L') height res
  have first : liftGrid (firstT q L H D) = firstT q' L' H' D' := by
    simp only [liftGrid,q',L',Syn.shift,PrincipalRightGridFormula.subst_firstT]
    exact congrArg₂ (firstT q' L') height res
  have qpos : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk
  have Lbig : Δ ⊢[PRAAx] le (num 8) L' := by
    simpa only [Δ,L',activeVertexContext,liftGrid,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hL.shift.shift.wk.wk.wk
  have left : Δ ⊢[PRAAx] le (firstT q' L' H' D') i := first ▸ (Prf.hyp0 : Δ ⊢[PRAAx] le (liftGrid (firstT q L H D)) i)
  have right : Δ ⊢[PRAAx] le i (num 4*S) := by
    have hx : Δ ⊢[PRAAx] lt i (liftGrid (succ (num 4*denominatorT q L H D))) := hyp2
    have he : liftGrid (succ (num 4*denominatorT q L H D)) = succ (num 4*S) := by
      simp only [liftGrid,Syn.shift,ConciseIPRA.PTm.subst_succ,PTm.subst_mul,PTm.subst_num]
      change succ (num 4*liftGrid (denominatorT q L H D)) = _
      rw [den]
    exact Order.le_of_lt_succ (he ▸ hx)
  have top : Δ ⊢[PRAAx] le j (two*H'*S) := by
    have hx : Δ ⊢[PRAAx] lt j (liftGrid (succ (two*H*denominatorT q L H D))) := Prf.hyp1
    have he : liftGrid (succ (two*H*denominatorT q L H D)) = succ (two*H'*S) := by
      simp only [liftGrid,Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,PTm.subst_mul,two]
      change succ (two*liftGrid H*liftGrid (denominatorT q L H D)) = _
      rw [height,den]
    exact Order.le_of_lt_succ (he ▸ hx)
  have checked := hrow qpos Lbig left right top
  refine (RightGridAcceptance.principal_verify q J L H D).iffMpr
    (.allI (.allI (.impI (.impI (.impI ?_)))))
  change Δ ⊢[PRAAx] PrincipalRightRationalGrid.vertexGuard q' J' (liftGrid (samplingPrecisionT D))
    (liftGrid D) (liftGrid (denominatorT q L H D)) (liftGrid H) i j
  rw [lift_sampling_precision,res,den,height]
  exact checked

theorem principal_accepts (q J L s : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hs : Γ ⊢[PRAAx] le s (num 3*majorantBits q J)) (href : prescribedMargins q J L s Γ) :
    let H := J+num 8
    Γ ⊢[PRAAx] RightGridAcceptance.principalBit q J L H (resolutionT q L H) ≐ one := by
  refine principal_accepts_of_vertices q J L hq hL ?_
  intro H D Δ q' J' L' H' D' S i j qpos Lbig left right top
  let s' := liftGrid s
  have work : Δ ⊢[PRAAx] le s' (num 3*majorantBits q' J') := by
    simpa only [Δ,s',q',J',H,D,activeVertexContext,liftGrid,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,
      PTm.subst_num,subst_majorantBits] using hs.shift.shift.wk.wk.wk
  have comparison := scorer_vertex q' J' L' s' i j qpos Lbig work left right top
  have hD' : Δ ⊢[PRAAx] le one D' := unit_positive _
  exact principal_vertex _ q' J' D' S H' i j (unit s') hD' (unit_positive s') href comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPrescribedAcceptance
