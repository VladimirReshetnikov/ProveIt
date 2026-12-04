import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedRectangleTolerance
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiObservationCoherence
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinPhaseAlgebra

/-! # The signed contour residual as a Gaussian rational term -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSignedGaussianResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots)
open RetainedSelectedSignedContour (horizontalSample)
open RetainedRectangleResidueSampling (residueFold)
open RetainedSelectedRectangleVerifier (signedResidual samplingPrecision sampling_precision_power sampling_precision_paid)
open CharacterPiObservation (piSample piSample_error)
open CharacterPiObservationCoherence (pi_sample_dyadic)
open CharacterPiRadius (piSample_bounded)
open CharacterMachinPhaseAlgebra (twiceImaginary)
open ComplexLogarithmRemainder (code normSq normSq_eval eval_re_code eval_im_code)
open GaussianL1 (norm1 normSq_le_norm1_square)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalHorner (ofGaussian ofGaussian_represents qadd qmul qzero)
open GaussianRationalMetric (qsub bounded distanceBounded bounded_of_same_denominator)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianNamedDifference (difference_distance)
open GaussianNameArithmetic (sum_distance)
open StandardGaussian (readGaussian read_ofGaussian readInteger_nat)
open StandardGaussianFiniteFolds (read_qzero)
open StandardArithmetic (eval_two eval_zero eval_mul)
open ComplexPhaseReading (read_qadd read_qmul)
open StandardGaussianCoefficientError (read_qsub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The signed contribution of the four exact quotient folds. -/
def edgeSum (p y h q ordinal J k H S L U : PTm n) : PTm n :=
  let bottom := horizontalSample p y h q ordinal J k S L zero U
  let top := horizontalSample p y h q ordinal J k S L U zero
  let right := RetainedRightContourIntegration.quotientSample p y h q ordinal J k S H U
  let left := RetainedLeftContourFold.quotientSample p y h q ordinal J k S L U
  qsub (qadd (qsub bottom top) right) left

/-- The exact computed smoothing sum over crossed root occurrences. -/
def residues (p y h q ordinal J k S L U : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  residueFold p y h J S L U R

/-- Approximate only the fixed normalization constant, using the same
Machin sampler already used in the retained character root programs. -/
def value (r p y h q ordinal J k H S L U : PTm n) : PTm n :=
  qsub (edgeSum p y h q ordinal J k H S L U)
    (qmul (residues p y h q ordinal J k S L U) (qmul twiceImaginary (piSample r)))

/-- An integer Euclidean cap for an arbitrary stored Gaussian rational.
Its raw denominator is positive and its coordinate L1 norm bounds its
Euclidean norm in the object arithmetic. -/
def integerCap (z : PTm n) : PTm n := norm1 (rawGaussian z)

theorem integer_cap_bounded (z : PTm n) : Γ ⊢[PRAAx] bounded z (integerCap z) one := by
  let a := rawGaussian z
  let D := rawDen z
  let A := integerCap z
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive z
  have bound : Γ ⊢[PRAAx] bounded z A D :=
    bounded_of_same_denominator hD (raw_represents z) (normSq_le_norm1_square a)
  exact bounded_radius_mono z A D A one hD (le_refl _) (mul_le_mul_left A hD) bound

private theorem twice_bound : Γ ⊢[PRAAx] bounded (twiceImaginary : PTm n) two one := by
  let a : PTm n := code (ZT.ofNat zero) (ZT.ofNat two)
  have norm : Γ ⊢[PRAAx] normSq a ≐ two*two := by
    apply deriveNat
    simp only [a,normSq_eval,eval_re_code,eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact bounded_of_same_denominator (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (le_congr norm.eqSymm (.eqRefl _) (le_refl _))

/-- The coefficient error after multiplication by both `2i` and the
actual stored residue sum. -/
def piBudget (p y h q ordinal J k S L U : PTm n) : PTm n := two*integerCap (residues p y h q ordinal J k S L U)

/-- For any valid object context, refining Machin precision alone moves
the actual signed Gaussian residual by at most its exact integer
coefficient budget divided by the original dyadic precision. -/
theorem value_pi_distance (r t p y h q ordinal J k H S L U : PTm n)
    (hrt : Γ ⊢[PRAAx] le r t) :
    Γ ⊢[PRAAx] distanceBounded (value t p y h q ordinal J k H S L U)
      (value r p y h q ordinal J k H S L U) (piBudget p y h q ordinal J k S L U) (unit r) := by
  let W := edgeSum p y h q ordinal J k H S L U
  let R := residues p y h q ordinal J k S L U
  let M := fun s => qmul R (qmul twiceImaginary (piSample s))
  let D := unit r
  have hD : Γ ⊢[PRAAx] le one D := unit_positive r
  have cauchy : Γ ⊢[PRAAx] distanceBounded (M t) (M r) (integerCap R*(two*one)) D :=
    distance_mul_left_one hD (integer_cap_bounded R)
      (distance_mul_left_one hD twice_bound (pi_sample_dyadic r t hrt))
  have rows := difference_distance W W (M t) (M r) zero (integerCap R*(two*one)) D hD
    (distance_refl_zero W D hD) cauchy
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [piBudget,R]; ipra_ring) (.eqRefl _) rows

/-- The dyadic reserve pays the object replacement error without a
norm premise on any of the stored Gaussian folds. -/
theorem value_pi_distance_paid (v t p y h q ordinal J k H S L U : PTm n)
    (hclock : Γ ⊢[PRAAx] le (samplingPrecision v (piBudget p y h q ordinal J k S L U)) t) :
    let r := samplingPrecision v (piBudget p y h q ordinal J k S L U)
    Γ ⊢[PRAAx] distanceBounded (value t p y h q ordinal J k H S L U)
      (value r p y h q ordinal J k H S L U) one (unit v) := by
  let C := piBudget p y h q ordinal J k S L U
  let r := samplingPrecision v C
  have hpay : Γ ⊢[PRAAx] le (C*unit v) (unit r) := sampling_precision_power v C
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive r) (unit_positive v)
    (le_congr (.eqRefl _) (one_mul _).eqSymm hpay)
    (value_pi_distance r t p y h q ordinal J k H S L U hclock)

/-- At fixed Machin precision, supplied object estimates on the exact
edge folds and exact residue fold transfer to the signed residual. The
four edge distances add and the residue distance is multiplied by eight. -/
theorem value_distance_of_folds (r p p' y h q ordinal J k H S L U S' L' U' Eb Et Er El Ek D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (bottom : Γ ⊢[PRAAx] distanceBounded (horizontalSample p y h q ordinal J k S L zero U)
      (horizontalSample p' y h q ordinal J k S' L' zero U') Eb D)
    (top : Γ ⊢[PRAAx] distanceBounded (horizontalSample p y h q ordinal J k S L U zero)
      (horizontalSample p' y h q ordinal J k S' L' U' zero) Et D)
    (right : Γ ⊢[PRAAx] distanceBounded (RetainedRightContourIntegration.quotientSample p y h q ordinal J k S H U)
      (RetainedRightContourIntegration.quotientSample p' y h q ordinal J k S' H U') Er D)
    (left : Γ ⊢[PRAAx] distanceBounded (RetainedLeftContourFold.quotientSample p y h q ordinal J k S L U)
      (RetainedLeftContourFold.quotientSample p' y h q ordinal J k S' L' U') El D)
    (residue : Γ ⊢[PRAAx] distanceBounded (residues p y h q ordinal J k S L U)
      (residues p' y h q ordinal J k S' L' U') Ek D) :
    Γ ⊢[PRAAx] distanceBounded (value r p y h q ordinal J k H S L U)
      (value r p' y h q ordinal J k H S' L' U') (Eb+Et+Er+El+num 8*Ek) D := by
  let A := qmul twiceImaginary (piSample r)
  let R := residues p y h q ordinal J k S L U
  let R' := residues p' y h q ordinal J k S' L' U'
  have hA : Γ ⊢[PRAAx] bounded A (num 8) one :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_product_one_left (le_refl one) twice_bound (piSample_bounded r))
  have scaled : Γ ⊢[PRAAx] distanceBounded (qmul R A) (qmul R' A) (num 8*Ek) D :=
    distance_congr (GaussianRationalPowerAlgebra.qmul_commutative A R)
      (GaussianRationalPowerAlgebra.qmul_commutative A R') (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hD hA residue)
  have horizontal := difference_distance _ _ _ _ Eb Et D hD bottom top
  have three := sum_distance _ _ _ _ (Eb+Et) Er D hD horizontal right
  have edges := difference_distance _ _ _ _ (Eb+Et+Er) El D hD three left
  exact difference_distance _ _ _ _ (Eb+Et+Er+El) (num 8*Ek) D hD edges scaled

private theorem read_twice_imaginary (e : Fin n → ℕ) : readGaussian (twiceImaginary : PTm n) e = (2 : ℂ)*Complex.I := by
  change readGaussian (ofGaussian (code (ZT.ofNat zero) (ZT.ofNat two)) one) e = _
  rw [read_ofGaussian _ _ _ e (le_refl one),readInteger_nat,readInteger_nat,eval_zero,eval_two]
  have hOne : termValue (one : PTm n) e = 1 := rfl
  rw [hOne]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

private theorem read_residues_cap (p y h q ordinal J k S L U : PTm n) (e : Fin n → ℕ) :
    let r := residues p y h q ordinal J k S L U
    ‖readGaussian r e‖ ≤ (termValue (integerCap r) e : ℝ) := by
  let r := residues p y h q ordinal J k S L U
  have can : ([] : List (Fm PTm n)) ⊢[PRAAx] GaussianRationalHorner.canonical r :=
    GaussianRationalFiniteSum.sum_canonical _ _ _
  have diag : ([] : List (Fm PTm n)) ⊢[PRAAx] distanceBounded r qzero (integerCap r) one :=
    GaussianRationalReciprocal.bound_congr (GaussianRationalReconstruction.qsub_zero_right r can).eqSymm
      (.eqRefl _) (.eqRefl _) (integer_cap_bounded r)
  have reading := StandardGaussianDistance.distance_sound e (by simp) (le_refl one) diag
  simpa only [read_qzero,_root_.sub_zero,show termValue (one : PTm n) e = 1 from rfl,Nat.cast_one,_root_.div_one] using reading

/-- Standard-model comparison of the finite Gaussian term with the
prior signed expression using the exact analytic constant. -/
theorem read_value_error (r p y h q ordinal J k H S L U : PTm n) (e : Fin n → ℕ) :
    ‖readGaussian (value r p y h q ordinal J k H S L U) e-signedResidual p y h q ordinal J k H S L U e‖ ≤
      (termValue (piBudget p y h q ordinal J k S L U) e : ℝ)/(2 : ℝ)^(termValue r e) := by
  let R := residues p y h q ordinal J k S L U
  let z := readGaussian R e
  let P := readGaussian (piSample r) e
  have compare : readGaussian (value r p y h q ordinal J k H S L U) e-
      signedResidual p y h q ordinal J k H S L U e = -(2 : ℂ)*Complex.I*z*(P-(Real.pi : ℂ)) := by
    simp only [value,edgeSum,signedResidual,read_qadd,read_qsub,read_qmul,read_twice_imaginary,z,P,R,residues]
    ring
  rw [compare,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_I,_root_.mul_one]
  have pi := piSample_error r e
  change ‖P-(Real.pi : ℂ)‖ ≤ (1/2 : ℝ)^(termValue r e) at pi
  rw [one_div_pow] at pi
  have hz := read_residues_cap p y h q ordinal J k S L U e
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [htwo]
  have hR₀ : (0 : ℝ) ≤ termValue (integerCap R) e := Nat.cast_nonneg _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) pi (norm_nonneg _)
    (mul_nonneg (by norm_num) hR₀)).trans_eq ?_
  simp only [piBudget,eval_mul,eval_two,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- The same computed reserve pays the standard normalization error. -/
theorem read_value_error_paid (v p y h q ordinal J k H S L U : PTm n) (e : Fin n → ℕ) :
    let r := samplingPrecision v (piBudget p y h q ordinal J k S L U)
    ‖readGaussian (value r p y h q ordinal J k H S L U) e-signedResidual p y h q ordinal J k H S L U e‖ ≤
      1/(2 : ℝ)^(termValue v e) := by
  dsimp only
  exact (read_value_error _ p y h q ordinal J k H S L U e).trans
    (sampling_precision_paid v _ e _ le_rfl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSignedGaussianResidual
