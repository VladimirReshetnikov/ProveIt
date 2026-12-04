import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedSignedRectangleClock

/-! # The computed clocks on the original selected rectangle coordinates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedSignedRectangleClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedVerticalContourClearance (realGuard)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSignedRectangleClock (clock signed_later selected_left_at_least_quarter)
open RetainedSelectedRectangleVerifier (samplingPrecision)
open RetainedSignedGaussianResidual (value piBudget value_pi_distance_paid)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_triangle_same distance_radius_mono)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseClock (v y h q ordinal J k H N M a b A B : PTm n) : PTm n :=
  clock v y h q ordinal J k H (meshDenominator N M)
    (leftNumerator N M a) (heightNumerator J N M b) A B

/-- On the common report mesh, the marked height is between J and J+1. -/
theorem selected_height_interval (J N M b : PTm n)
    (hb : Γ ⊢[PRAAx] le b M) :
    let S := meshDenominator N M
    let U := heightNumerator J N M b
    Γ ⊢[PRAAx] le (S*J) U ⋏ le U (S*succ J) := by
  have lower : Γ ⊢[PRAAx] le (meshDenominator N M*J) (heightNumerator J N M b) :=
    le_congr (by dsimp only [meshDenominator]; ipra_ring) (.eqRefl _)
      (mul_le_mul_right (num 8*N) (le_add_right (J*M) b))
  have hle := mul_le_mul_right (num 8*N) (add_le_add_left (J*M) hb)
  have e : Γ ⊢[PRAAx] (J*M+M)*(num 8*N) ≐ meshDenominator N M*succ J := by
    refine .eqTrans ?_ (congrMul (.eqRefl _) (succ_eq_add_one J).eqSymm)
    dsimp only [meshDenominator]
    ipra_ring
  exact .andI lower (le_congr (.eqRefl _) e hle)

/-- The original selected height lies on the right window of report
height at least J+1 and has positive numerator. -/
theorem selected_height_window (J H N M b : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hN : Γ ⊢[PRAAx] le one N)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le b M)
    (hWin : Γ ⊢[PRAAx] le (succ J) H) :
    Γ ⊢[PRAAx] le one (heightNumerator J N M b) ⋏
      le (heightNumerator J N M b) (meshDenominator N M*H) := by
  have h8 : Γ ⊢[PRAAx] le one (num 8*N) := positive_product _ _ (Common.one_le_succ (num 7)) hN
  have hlo : Γ ⊢[PRAAx] le one (J*M+b) := le_trans (positive_product _ _ hJ hM) (le_add_right _ _)
  refine .andI (positive_product _ _ hlo h8) ?_
  exact le_trans (selected_height_interval J N M b hb).andE₂
    (mul_le_mul_left (meshDenominator N M) hWin)

/-- The exact selected-parameter clock gives the signed fixed-geometry
iPRA precision estimate without a supplied right cap. -/
theorem selected_phase_later (v r t y h q ordinal J k H N M a b A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hJ : Γ ⊢[PRAAx] le one J) (hN : Γ ⊢[PRAAx] le one N)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le b M)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hWin : Γ ⊢[PRAAx] le (succ J) H) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hpt : Γ ⊢[PRAAx] le (phaseClock v y h q ordinal J k H N M a b A B) t)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hLower : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) (meshDenominator N M) zero (heightNumerator J N M b) A B)
    (hUpper : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) (meshDenominator N M) (heightNumerator J N M b) zero A B)
    (hLeft : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] realGuard (roots (sndT T) q (fstT T) J k) J (leftNumerator N M a) (meshDenominator N M) A B) :
    let p := phaseClock v y h q ordinal J k H N M a b A B
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    Γ ⊢[PRAAx] distanceBounded (value r t y h q ordinal J k H S L U)
      (value r p y h q ordinal J k H S L U) one (unit v) := by
  let p := phaseClock v y h q ordinal J k H N M a b A B
  let S := meshDenominator N M
  let L := leftNumerator N M a
  let U := heightNumerator J N M b
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hM
  have hU := selected_height_window J H N M b hJ hN hM hb hWin
  exact signed_later v r p t y h q ordinal J k H S L U A B
    hq ho hy hh hS (selected_left_at_least_quarter N M a) hA hB hH hk hU.andE₁ hU.andE₂
    (le_refl _) hpt hs hLower hUpper hLeft

/-- The Machin clock at the actual base phase sample pays half of the
total requested precision. -/
def normalizationClock (v y h q ordinal J k H N M a b A B : PTm n) : PTm n :=
  let p := phaseClock (succ v) y h q ordinal J k H N M a b A B
  samplingPrecision (succ v)
    (piBudget p y h q ordinal J k (meshDenominator N M) (leftNumerator N M a) (heightNumerator J N M b))

theorem selected_later (v u t y h q ordinal J k H N M a b A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hJ : Γ ⊢[PRAAx] le one J) (hN : Γ ⊢[PRAAx] le one N)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le b M)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hWin : Γ ⊢[PRAAx] le (succ J) H) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hpt : Γ ⊢[PRAAx] le (phaseClock (succ v) y h q ordinal J k H N M a b A B) t)
    (hru : Γ ⊢[PRAAx] le (normalizationClock v y h q ordinal J k H N M a b A B) u)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hLower : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) (meshDenominator N M) zero (heightNumerator J N M b) A B)
    (hUpper : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) (meshDenominator N M) (heightNumerator J N M b) zero A B)
    (hLeft : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] realGuard (roots (sndT T) q (fstT T) J k) J (leftNumerator N M a) (meshDenominator N M) A B) :
    let p := phaseClock (succ v) y h q ordinal J k H N M a b A B
    let r := normalizationClock v y h q ordinal J k H N M a b A B
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    Γ ⊢[PRAAx] distanceBounded (value u t y h q ordinal J k H S L U)
      (value r p y h q ordinal J k H S L U) one (unit v) := by
  let p := phaseClock (succ v) y h q ordinal J k H N M a b A B
  let S := meshDenominator N M
  let L := leftNumerator N M a
  let U := heightNumerator J N M b
  have hphase := selected_phase_later (succ v) u t y h q ordinal J k H N M a b A B
    hq ho hy hh hJ hN hM hb hA hB hWin hH hk hpt hs hLower hUpper hLeft
  have hpi := value_pi_distance_paid (succ v) u p y h q ordinal J k H S L U hru
  have all := distance_triangle_same _ _ _ one one (unit (succ v)) (unit_positive (succ v)) hphase hpi
  have hstep : Γ ⊢[PRAAx] unit (succ v) ≐ (one+one)*unit v :=
    (pw_succ two v).eqTrans (by dsimp only [unit]; ipra_ring)
  have reserve : Γ ⊢[PRAAx] le ((one+one)*unit v) (one*unit (succ v)) :=
    le_congr hstep (one_mul _).eqSymm (le_refl (unit (succ v)))
  exact distance_radius_mono _ _ _ _ _ _
    (unit_positive (succ v)) (unit_positive v) reserve all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedSignedRectangleClock
