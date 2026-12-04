import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorOuterAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedCofinalTail
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedReportVertexAgreement

/-! The unchanged principal report scorer and the explicit, shorter
pole-corrected raw prefix at one common precision for its vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPrescribedAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GeneratedVertexNormSamples (principalValue subst_principalValue)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRegularizedCofinalTail (subst_rawCorrected)
open PrincipalRightGridFormula (denominatorT denominator_positive firstT denominator_le_of_active)
open PrincipalTaylorOuterAgreement (comparisonCost)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorPrescribedBudget
  (majorantBits majorant_caps prescribedStage cutoff radius phasePrecision suffixPrecision prescribed_payment guards)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedWideVertexAgreement (query_eq_vertex)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem product {x y a b : PTm n} (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b)) :
    Γ ⊢[PRAAx] le (x*y) (unit (a+b)) :=
  le_congr (.eqRefl _) (pw_add two a b).eqSymm (le_mul_mono hx hy)

theorem cost_bits (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (binaryLength (comparisonCost q (anchor J))) (num 4*majorantBits q J) := by
  let A := anchor J
  let B := majorantBits q J
  let C := comparisonCost q A
  have hA := anchor_positive (Γ := Γ) J
  have cap := majorant_caps q J hq
  have qcap := le_trans (le_succ_self q) cap.andE₂.andE₂
  have qA : Γ ⊢[PRAAx] le (q*A) (q*A*A) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (q*A) hA)
  have sqA : Γ ⊢[PRAAx] le (A*A) (q*A*A) :=
    le_congr (congrMul (one_mul A) (.eqRefl A)) (.eqRefl _) (mul_le_mul_right A (mul_le_mul_right A hq))
  have aA : Γ ⊢[PRAAx] le A (q*A*A) := le_trans
    (le_congr (one_mul A) (.eqRefl _) (mul_le_mul_right A hq)) qA
  have numerical : Γ ⊢[PRAAx] le C (num 8192*q*A*A) := by
    unfold C comparisonCost PrincipalTaylorOuterAgreement.prefixCost PrincipalTaylorCommonCutoff.cutoffCost
      PrincipalTaylorCommonClock.retimingCost
    ipra_le 17*sl (Common.monus_le_self A one) + 20*sl hA + 56*sl aA + 8*sl qA + 1028*sl sqA
      + 2988*sl (zero_le (q*A*A))
  have constant : Γ ⊢[PRAAx] le (num 8192) (unit (num 13)) :=
    le_congr (.eqRefl _) (pw_numeral 2 13).eqSymm (le_refl _)
  have power := product (product (product constant qcap) cap.andE₂.andE₁) cap.andE₂.andE₁
  have exponent : Γ ⊢[PRAAx] le (num 13+B+B+B) (num 4*B) := by
    have h : Γ ⊢[PRAAx] le (num 13) B :=
      le_trans (le_of_eq_add (d := num 5) (by ipra_ring)) cap.andE₁
    ipra_le sl h
  have paid := le_trans numerical (le_trans power (unit_monotone exponent))
  exact (lt_or_le (num 4*B) (binaryLength C)).orE
    (.botE _ (.impE (binary_length_minimal C (num 4*B) Prf.hyp0) paid.wk)) Prf.hyp0

/-- Extra prefix precision pays the explicit finite comparison cost. -/
def workingPrecision (q J s : PTm n) : PTm n := s+binaryLength (comparisonCost q (anchor J))

def sample (q J L s a b tpos tneg den z : PTm n) : PTm n :=
  let k := prescribedStage q J L
  let t := workingPrecision q J s
  let H := cutoff q J t k
  let P := phasePrecision q J t k
  let K := samplingClock q J k (radius q J t k) P b
  rawCorrected H q K P a b tpos tneg den (anchor J) z

/-- The original stage, with no increase in report resolution, gives
an absolute `2⁻ˢ` comparison for the stated precision range. -/
theorem against_prescribed (q J L s a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hs : Γ ⊢[PRAAx] le s (num 3*majorantBits q J))
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (innerNumerator J) (num 128)) :
    let z := centeredQuery J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (sample q J L s a b tpos tneg den z)
      (principalValue q J (prescribedStage q J L) z) one (unit s) := by
  let k := prescribedStage q J L
  let t := workingPrecision q J s
  let H := cutoff q J t k
  let C := comparisonCost q (anchor J)
  have hwork : Γ ⊢[PRAAx] le t (num 7*majorantBits q J) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ hs (cost_bits q J hq))
  have payment := prescribed_payment q J L t hq hL hwork
  have fits := guards q J t k hq payment.andE₁
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_mul _ _ hq (unit_positive _)
  have raw := PrincipalTaylorOuterAgreement.against_paid_window q J t k H (radius q J t k)
    (suffixPrecision q J t k) a b tpos tneg den hq hb hd hz hH fits.radiusCap fits.shorter fits.mesh
    fits.adjacent fits.suffix fits.sumPaid (le_trans payment.andE₂ (le_succ_self k))
  have paid : Γ ⊢[PRAAx] le (C*unit s) (one*unit t) :=
    le_congr (.eqRefl _) (((mul_comm _ _).eqTrans (pw_add two s (binaryLength C)).eqSymm).eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit s) (binary_length_correct C).andE₁)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive t) (unit_positive s) paid raw

/-- At every active original scorer vertex, the principal Horner
value and the shorter raw observation use the same literal query. -/
theorem scorer_vertex (q J L s i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hs : Γ ⊢[PRAAx] le s (num 3*majorantBits q J))
    (hl : Γ ⊢[PRAAx] le (firstT q L (J+num 8) (resolutionT q L (J+num 8))) i)
    (hr : Γ ⊢[PRAAx] le i (num 4*denominatorT q L (J+num 8) (resolutionT q L (J+num 8))))
    (hj : Γ ⊢[PRAAx] le j (two*(J+num 8)*denominatorT q L (J+num 8) (resolutionT q L (J+num 8)))) :
    let H := J+num 8
    let S := denominatorT q L H (resolutionT q L H)
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] distanceBounded (sample q J L s i S j (S*H) S z)
      (principalValue q J (prescribedStage q J L) z) one (unit s) := by
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let k := prescribedStage q J L
  let t := workingPrecision q J s
  let N := cutoff q J t k
  let P := phasePrecision q J t k
  let K := samplingClock q J k (radius q J t k) P S
  let w := centeredQuery J i S j (S*H) S
  let z := centeredVertex J S H i j
  have hS := denominator_positive q L H D hq (le_trans (Common.one_le_succ (num 7)) hL) (unit_positive _)
  have left : Γ ⊢[PRAAx] le S (num 32*i) := le_trans (denominator_le_of_active q L H D i hl)
    (mul_le_mul_right i (le_of_eq_add (d := num 30) (by ipra_ring)))
  have row : Γ ⊢[PRAAx] two*H*S ≐ two*(H*S) := by ipra_ring
  have top : Γ ⊢[PRAAx] le j (two*(H*S)) := le_congr (.eqRefl j) row hj
  have e := query_eq_vertex J S H i j hS
  have hz : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 128) :=
    GaussianRationalReciprocal.bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
      (equivalent_inner_radius J z (centered_vertex_inner_disk J S H i j hS left hr top (le_refl H)))
  have raw := against_prescribed q J L s i S j (S*H) S hq hL hS hS hs hz
  have read : Γ ⊢[PRAAx] principalValue q J k w ≐ principalValue q J k z := by
    ipra_congr (principalValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _,.eqRefl _,.eqRefl _,e] using [subst_principalValue]
  have readRaw : Γ ⊢[PRAAx] sample q J L s i S j (S*H) S w ≐ sample q J L s i S j (S*H) S z := by
    change Γ ⊢[PRAAx] rawCorrected N q K P i S j (S*H) S (anchor J) w ≐
      rawCorrected N q K P i S j (S*H) S (anchor J) z
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) : PTm 11) with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
        .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,e] using [subst_rawCorrected]
  exact distance_congr readRaw read (.eqRefl _) (.eqRefl _) raw

theorem report_length_paid (N : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    Γ ⊢[PRAAx] le (num 8) (reportLT N) := by
  let X := two*N
  let L := reportLT N
  refine (lt_or_le (num 7) L).orE Prf.hyp0 ?_
  have cap : (le L (num 7) :: Γ) ⊢[PRAAx] le X (unit L) :=
    le_trans (le_trans (Common.le_add_monus X one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct (two+monus X one)).andE₁
  have h200 : Γ ⊢[PRAAx] le (num 200) X :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two hN)
  have low : Γ ⊢[PRAAx] le (num 129) X :=
    le_trans (le_of_eq_add (d := num 71) (by ipra_ring)) h200
  have high := le_congr (.eqRefl X) (pw_numeral 2 7) (le_trans cap (unit_monotone Prf.hyp0))
  exact not_succ_le_self (num 128) _ (le_trans low.wk high)

/-- Specialization to the exact modulus, height, mesh and resolution
used by `ReportGridAcceptance.principalAt`. -/
theorem report_vertex (q N y s i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hs : Γ ⊢[PRAAx] le s (num 3*majorantBits q (reportJT q y))) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (firstT q L H D) i) →
    (Γ ⊢[PRAAx] le i (num 4*S)) → (Γ ⊢[PRAAx] le j (two*H*S)) →
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] distanceBounded (sample q J L s i S j (S*H) S z)
      (principalValue q J (PrincipalRightGridFormula.samplingPrecisionT D) z) one (unit s) :=
  scorer_vertex q (reportJT q y) (reportLT N) s i j hq (report_length_paid N hN) hs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPrescribedAgreement
