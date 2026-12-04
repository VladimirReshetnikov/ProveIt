import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootRounding

/-! The original constant 323 on the round-paid principal residue, given the numerical harmonic charge. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootNativeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (normSq)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded qnormSq qnormSq_represents bounded_to_cleared comparison_of_cleared)
open OneSidedReportScaleTerms (reportHT reportLT)
open RetainedCrossedRootBin (realCut)
open RetainedCrossedRootReportScale (report_width_squared report_dyadic_guards)
open RetainedCrossedRootRounding (leadingNumeratorAt leadingDenominator paidPrecisionAt principal_residue_paid_width)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeDenominator chargeBody)
open RetainedLeftWeightedScore (weightedChargeMass)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (residueFold)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def harmonicBudget (q J h T : PTm n) : Fm PTm n :=
  le (num 352*weightedChargeMass chargeBody J h q) (num 3649*(chargeDenominator*weightDenominator J)*(T*T))

/-- The native radius squared, `323²·y·T⁴`, in the actual rational metric. -/
def nativeRootNorm (z y T : PTm n) : Fm PTm n :=
  RationalArgmin.rationalLE (qnormSq z) (normalize (ZT.ofNat ((num 323*(T*T))*(num 323*(T*T))*y)) one)

private theorem radius_paid (r q J h T : PTm n) (hh : Γ ⊢[PRAAx] le (num 10) h) (hT : Γ ⊢[PRAAx] le one T)
    (hc : Γ ⊢[PRAAx] harmonicBudget q J h T) :
    let G := unit r
    let A := leadingNumeratorAt (num 8) q J h h
    let D := leadingDenominator J
    Γ ⊢[PRAAx] le (A*G+D) ((num 291*h*(T*T))*(D*G)) := by
  intro G A D
  let V := h*(T*T)
  let W := weightedChargeMass chargeBody J h q
  have hV : Γ ⊢[PRAAx] le (num 10) V := le_congr (Common.mul_one_right _) (.eqRefl _)
    (Common.mul_le_mul hh (positive_product _ _ hT hT))
  have main : Γ ⊢[PRAAx] le (num 352*A) (num 102172*D*V) :=
    le_congr (by dsimp only [A,leadingNumeratorAt]; ipra_ring)
      (by dsimp only [D,V,leadingDenominator,chargeDenominator]; ipra_ring)
      (mul_le_mul_left (num 56*h) (show Γ ⊢[PRAAx] le (num 352*W)
        (num 3649*(chargeDenominator*weightDenominator J)*(T*T)) from hc))
  have room : Γ ⊢[PRAAx] le (num 352 : PTm n) (num 260*V) := le_trans
    (le_of_eq_add (d := num 2248) (by ipra_ring : Γ ⊢[PRAAx] num 260*num 10 ≐ num 352+num 2248))
    (mul_le_mul_left (num 260) hV)
  have err : Γ ⊢[PRAAx] le (num 352*D) (num 260*D*V) :=
    le_congr (mul_comm _ _) (by ipra_ring) (mul_le_mul_left D room)
  have whole : Γ ⊢[PRAAx] le (A+D) ((num 291*V)*D) :=
    Common.mul_cancel_le (Common.one_le_succ (num 351))
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ main err))
  have atG : Γ ⊢[PRAAx] le (A*G+D) ((A+D)*G) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_left (A*G) (le_congr (Common.mul_one_right D) (.eqRefl _) (mul_le_mul_left D (unit_positive r))))
  exact le_trans atG (le_congr (.eqRefl _) (by dsimp only [V]; ipra_ring) (mul_le_mul_right G whole))

private theorem square_paid (z y h T : PTm n)
    (hwidth : Γ ⊢[PRAAx] le (num 100*(h*h)) (num 121*y))
    (hz : Γ ⊢[PRAAx] bounded z (num 291*h*(T*T)) one) : Γ ⊢[PRAAx] nativeRootNorm z y T := by
  let P := num 291*h*(T*T)
  let Y := (num 323*(T*T))*(num 323*(T*T))*y
  let d := rawDen z
  let a := rawGaussian z
  let E := d*d
  have hd : Γ ⊢[PRAAx] le one d := raw_den_positive z
  have hE := positive_product d d hd hd
  have raw : Γ ⊢[PRAAx] le (normSq a) ((P*P)*E) :=
    le_congr (by ipra_ring) (.eqRefl _) (bounded_to_cleared z a d P one hd (le_refl one) (raw_represents z) hz)
  have root : Γ ⊢[PRAAx] le (P*P) Y := by
    let V := (T*T)*(T*T)*y
    have hp : Γ ⊢[PRAAx] le (num 100*(P*P)) (num 10246401*V) :=
      le_congr (by dsimp only [P]; ipra_ring) (by dsimp only [V]; ipra_ring)
        (mul_le_mul_left ((num 291*num 291)*((T*T)*(T*T))) hwidth)
    have room : Γ ⊢[PRAAx] le (num 10246401*V) (num 100*Y) :=
      le_of_eq_add (d := num 186499*V) (by dsimp only [Y,V]; ipra_ring)
    exact Common.mul_cancel_le (Common.one_le_succ (num 99)) (le_trans hp room)
  exact comparison_of_cleared _ _ _ _ E one hE (le_refl one) (qnormSq_represents z a d hd (raw_represents z))
    (normalize_preserves_value (ZT.ofNat Y) one (le_refl one))
    (le_congr (one_mul _).eqSymm (.eqRefl _) (le_trans raw (mul_le_mul_right E root)))

/-- The exact native constant `323` is an object bound on the literal principal residue, once the original harmonic sum is paid. -/
theorem principal_residue_native_constant (p r n₀ y q J L S X U : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let h := reportHT y
    let T := reportLT n₀
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let z := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) z ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) z))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) z))) →
    (Γ ⊢[PRAAx] le (paidPrecisionAt (num 8) r q J y h h R) p) →
    (Γ ⊢[PRAAx] harmonicBudget q J h T) →
    (Γ ⊢[PRAAx] nativeRootNorm (residueFold p y h J S X U R) y T) := by
  intro h T R s i z hit strict cut hp hc
  have width := report_width_squared y hy
  have clock := report_dyadic_guards n₀ y hy hyn
  have mark := principal_residue_paid_width p r n₀ y q J L S X U hy hyn hq hL hS hX hU strict cut hp
  have den := positive_product (Γ := Γ) (leadingDenominator J) (unit r)
    (positive_product _ _ (Common.one_le_succ (num 31)) (weight_denominator_positive J)) (unit_positive r)
  exact square_paid _ y h T width.andE₂ (bounded_radius_mono _ _ _ _ _ den (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (radius_paid r q J h T width.andE₁ clock.andE₁ hc)) mark)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootNativeBudget
