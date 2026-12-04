import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalActualRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalBoundaryLaterSample
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawBoundarySharpBudget

/-! # The original principal reflected polynomial has the prescribed circle cap -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalUniformBoundary

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical evaluate qadd qmul)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalL1 (rawDen)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalDistanceOrder (distance_symmetric norm_from_distance_same)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative chart_readback)
open CountedDiskPrincipalBoundaryGeometry (pole_multiplier_sharp)
open CountedDiskPrincipalBoundaryPhase (chart_phase_sharp chart_coordinate_sharp chart_query_anchor)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedDiskPrincipalBoundaryObservation (reference_cap_from_raw)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reference reportSplitStage)
open CountedDiskPrincipalSelectedFactors
  (selectedRoots outwardRoots outsidePolynomial outside_length selected_root_radii selected_factorization)
open CountedDiskPrincipalActualRemainder (remainder subst_remainder)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open CountedDiskBlaschkeRemainderPolynomial (remainder_factorization)
open CountedDiskBlaschkeCount (remainder_boundary_bound)
open PrincipalRawBoundaryReportArithmetic (initialBlocks initial_alignment initial_blocks_le report_majorant)
open PrincipalRawBoundarySharpBudget (cap_with_aligned_pole)
open PrincipalBoundaryLaterSample
  (alignedBlocks laterPhase laterWeight initial_block_fits later_phase_guards later_base_tail against_original)
open PrincipalRawWeightDefect (chart_coordinate)
open PrincipalMeanFreePrefix (regularizingFactor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open QuarticTaylorCoefficientProgram (anchor)
open CountedGridResolutionTerm (majorantT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual principal circle value has its original report bound.
The later sample is used at the same cutoff, and the three transfer errors
are paid in the prescribed majorant. -/
theorem pointwise_boundary (q J L S j w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*((J+num 8)*S)))
    (hc : Γ ⊢[PRAAx] canonical w) (hunit : Γ ⊢[PRAAx] qnormSq w ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded
      (evaluate (remainder q J (reportSplitStage q J L) (vertexCenter J S (J+num 8) j)) w)
      (majorantT q J) one := by
  let H := J+num 8
  let B := H+num 3
  let V := initialBlocks q H
  let N := alignedBlocks q J L
  let c := vertexCenter J S H j
  let z := chartPoint c w
  let D := rawDen z
  let A := anchor J
  let a := realNumerator A z
  let tpos := imaginaryPositive z
  let tneg := imaginaryNegative z
  let x := centeredQuery J a D tpos tneg D
  let p := laterPhase q J L a D tpos tneg D B
  let K := laterWeight q J L a D tpos tneg D B
  let M := majorantT q J
  let t := reportSplitStage q J L
  let R := selectedRoots q J t c
  let U := outwardRoots q J t c
  let C := outsidePolynomial q J t c
  let f := evaluate (reference q J t c) w
  let g := evaluate (remainder q J t c) w
  have hH : Γ ⊢[PRAAx] le (num 8) H := le_add_left _ _
  have hb : Γ ⊢[PRAAx] le (num 8) B := le_trans hH (le_add_right _ _)
  have hw := unit_bounded w hunit
  have centerRead := chart_readback J S H j w hS (le_refl H) hj hw
  have hD : Γ ⊢[PRAAx] le one D := centerRead.andE₁
  have hab : Γ ⊢[PRAAx] le D (num 16*a) := centerRead.andE₂.andE₁
  have eq : Γ ⊢[PRAAx] x ≐ z := centerRead.andE₂.andE₂
  have bp := chart_phase_sharp J S H j w hS hH hj hw
  have bc := chart_coordinate_sharp J S H j w hS hH (le_refl H) hj hw
  have bm0 := pole_multiplier_sharp J S H j w hS hH hj hw
  have mulEq : Γ ⊢[PRAAx] regularizingFactor A z ≐ regularizingFactor A x := by
    ipra_congr (regularizingFactor (var 0) (var 1) : PTm 2) with [.eqRefl _,eq.eqSymm]
  have bm := bound_congr mulEq (.eqRefl _) (.eqRefl _) bm0
  have coord := chart_coordinate (Γ := Γ) A a D tpos tneg D x (QuarticTaylorBudgets.anchor_positive J)
    (.eqRefl _)
  have br := chart_query_anchor J S H j w hS (le_refl H) hj hw
  have br' := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) br
  have alignment := initial_alignment q H hq
  have Vsmall : Γ ⊢[PRAAx] le V (succ (num 10*(J+num 11))) :=
    le_congr (.eqRefl _) (by dsimp only [H]; ipra_ring) (initial_blocks_le q H hq)
  have fits := initial_block_fits q J L V Vsmall
  have guards := later_phase_guards (Γ := Γ) q J L a D tpos tneg D B
  have hp : Γ ⊢[PRAAx] le one p :=
    le_trans (Common.one_le_succ two) guards.andE₂.andE₁
  have pole := later_base_tail q J L V a D tpos tneg D x B (num 16)
    hq alignment.andE₁ fits alignment.andE₂.andE₁ hb (Common.one_le_succ (num 15)) bc coord hD hD hab
  have raw := cap_with_aligned_pole q J N K p a D tpos tneg D A x hq hD hab hD hp
    guards.andE₂.andE₂.andE₂ fits bp bm pole
  have retime := against_original q J L a D tpos tneg D x B hq hD hD br'
  have old := norm_from_distance_same (le_refl one)
    (distance_symmetric _ _ _ _ (le_refl one) retime) raw
  have split := report_split_success q J L hq hL
  have referenceBound := reference_cap_from_raw q J L S H j w a D tpos tneg D
    (one+monus M (num 3)) hq hL split hS (le_refl H) hj hw hD hD eq old
  have large : Γ ⊢[PRAAx] le (num 3) M := by
    have h : Γ ⊢[PRAAx] le one (H*H) :=
      GaussianRationalHorner.positive_product _ _ (le_trans (Common.one_le_succ (num 7)) hH)
        (le_trans (Common.one_le_succ (num 7)) hH)
    have size : Γ ⊢[PRAAx] le (num 256) (num 256*succ q*(H*H)) :=
      le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul
        (mul_le_mul_left (num 256) (Common.one_le_succ q)) h)
    exact le_trans (le_of_eq_add (d := num 253) (by ipra_ring))
      (le_congr (.eqRefl _) (report_majorant q J).eqSymm size)
  have budget : Γ ⊢[PRAAx] two+(one+monus M (num 3)) ≐ M :=
    (by ipra_ring : Γ ⊢[PRAAx] two+(one+monus M (num 3)) ≐ num 3+monus M (num 3)).eqTrans
      (eq_add_of_le large).eqSymm
  have roots := selected_root_radii (Γ := Γ) q J t c
  have factor := remainder_factorization C R (length U) (length R) f w
    (outside_length q J t c) hw roots (selected_factorization q J t c w split)
  exact remainder_boundary_bound R (length R) w f g M hc hunit roots
    (GaussianRationalHorner.horner_canonical _ _ _) factor
    (bound_congr (.eqRefl _) budget (.eqRefl _) referenceBound)

private theorem subst_vertexCenter {m : ℕ} (σ : Fin n → PTm m) (J S H j : PTm n) :
    Syn.subst σ (vertexCenter J S H j) =
      vertexCenter (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ H) (Syn.subst σ j) := by
  simp only [vertexCenter,QuadraticRightBoxGrid.centeredVertex,subst_pairT,
    RationalIntegerNormalization.subst_normalize,ZT.subst,QuarticTaylorCoefficientProgram.subst_anchor,
    PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

private theorem subst_reportSplitStage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) = reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage,PrincipalTaylorPrescribedBudget.prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

/-- Quantify the proved cap over the actual rational boundary used by the
counted principal remainder proof. -/
theorem circle_cap (q J L S j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*((J+num 8)*S))) :
    Γ ⊢[PRAAx] unitCircleCap
      (remainder q J (reportSplitStage q J L) (vertexCenter J S (J+num 8) j))
      (majorantT q (J+num 8)) := by
  refine .allI (.impI ?_)
  let w : PTm (n+1) := var 0
  let Δ := (canonical w ⋏ qnormSq w ≐ fraction one one) :: Γ.map Fm.shift
  let Q := Syn.shift q
  let K := Syn.shift J
  let L' := Syn.shift L
  let S' := Syn.shift S
  let j' := Syn.shift j
  have qp : Δ ⊢[PRAAx] le one Q := (Order.shift_one_le hq).wk
  have lbig : Δ ⊢[PRAAx] le (num 8) L' := by
    simpa only [L',Δ,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hL.shift.wk
  have spos : Δ ⊢[PRAAx] le one S' := (Order.shift_one_le hS).wk
  have onHeight : Δ ⊢[PRAAx] le j' (two*((K+num 8)*S')) := by
    simpa only [j',K,S',Δ,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_mul,
      PTm.subst_add,PTm.subst_succ,PTm.subst_zero] using hj.shift.wk
  have unit : Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one := Prf.hyp0
  have cap := pointwise_boundary Q K L' S' j' w qp lbig spos onHeight unit.andE₁ unit.andE₂
  have compare : Δ ⊢[PRAAx] le (majorantT Q K) (majorantT Q (K+num 8)) :=
    mul_le_mul_left (num 256*succ Q)
      (pw_le_pw two (add_le_add_right (num 8) (le_add_right K (num 8))))
  have result := bounded_radius_mono_one compare cap
  simpa only [Δ,w,Q,K,L',S',j',Syn.shift,subst_remainder,subst_reportSplitStage,subst_vertexCenter,
    PrincipalTaylorPrescribedAcceptance.subst_majorantT,PTm.subst_add,PTm.subst_num] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalUniformBoundary
