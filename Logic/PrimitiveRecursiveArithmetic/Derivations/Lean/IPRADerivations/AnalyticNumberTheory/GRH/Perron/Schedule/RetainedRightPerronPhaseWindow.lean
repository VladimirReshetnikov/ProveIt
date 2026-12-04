import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedRightPerronRamp
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterIntegralAnchor
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! Separate the fixed numerical weight from the original finite cutoff window. -/

set_option autoImplicit false
set_option maxHeartbeats 545000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronPhaseWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianFactorBudget (power_positive)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_congr_bounded termsEqual multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal bounded_product bounded_product_one bound_congr)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open RawCharacterIntegralAnchor (integral_weight_distance inversePower)
open RetainedPrimePowerEulerName (clock)
open RetainedRightContourKernelError (contour_step_bound)
open RetainedRightContourRootSum (contourStep kernelDenominator kernel_denominator_lower)
open RetainedRightContourValueTransfer (weightDenominator weight_denominator_positive subst_weightDenominator)
open RetainedRightPerronRamp (cutoffBody cutoffCell cutoffData cutoffWindow cutoff_body_at subst_cutoffData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def numeratorWeight (p B h S H j : PTm n) : PTm n :=
  let phase := natScale (pw B (num 3)) (ComplexPhase.sample p B (S*H) j S)
  qmul (contourStep S) (qmul phase (reciprocal (kernelDenominator h S H j)))

def phaseCell (p t B h S H j N : PTm n) : PTm n :=
  qmul (numeratorWeight p B h S H j) (ComplexPhase.sample t N j (S*H) S)

ipra_subst numeratorWeight [ComplexPhase.subst_sample,RetainedRightContourRootSum.subst_contourStep,
  RetainedRightContourRootSum.subst_kernelDenominator,PTm.subst_num]
ipra_subst phaseCell [ComplexPhase.subst_sample]

private def field (k : Fin 8) (x : PTm n) : PTm n := at1 (projections 8 k) x

private theorem subst_field {m : ℕ} (σ : Fin n → PTm m) (k : Fin 8) (x : PTm n) :
    Syn.subst σ (field k x) = field k (Syn.subst σ x) := at1_subst _ _ _

def phaseBody : PTm 2 :=
  let x := var 1
  phaseCell (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x+var 0) (field 7 x)

theorem phase_body_at (p t B h S H a N i : PTm n) :
    Γ ⊢[PRAAx] inst2 phaseBody i (cutoffData p t B h S H a N) ≐ phaseCell p t B h S H (a+i) N := by
  simp only [inst2,phaseBody,subst_phaseCell,subst_field,PTm.subst_add,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let xs : Fin 8 → PTm n := ![p,t,B,h,S,H,a,N]
  have get (k : Fin 8) : Γ ⊢[PRAAx] field k (cutoffData p t B h S H a N) ≐ xs k := projections_pack xs k
  ipra_congr (phaseCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [get 0,get 1,get 2,get 3,get 4,get 5,congrAdd (get 6) (.eqRefl i),get 7] using [xs]

/-- The original scalar window without its fixed real weight, at a
separately supplied Euler phase precision. -/
def phaseWindow (p t B h S H U N : PTm n) : PTm n :=
  sum phaseBody (two*U) (cutoffData p t B h S H (monus (S*H) U) N)

private theorem cutoff_cell_weight (p s B h S H j N : PTm n) :
    Γ ⊢[PRAAx] cutoffCell p s B h S H j N ≐
      qmul (ComplexQuarticVariation.weight (clock s) two one N) (phaseCell p (clock s) B h S H j N) := by
  let w := ComplexQuarticVariation.weight (clock s) two one N
  let K := numeratorWeight p B h S H j
  let v := ComplexPhase.sample (clock s) N j (S*H) S
  change Γ ⊢[PRAAx] qmul K (qmul w v) ≐ qmul w (qmul K v)
  exact (qmul_associative K w v).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative K w) (.eqRefl v)).eqTrans (qmul_associative w K v))

/-- Factor the literal rounded weight out of the original cutoff sum. -/
theorem cutoff_window_weight (p s B h S H U N : PTm n) :
    Γ ⊢[PRAAx] cutoffWindow p s B h S H U N ≐
      qmul (ComplexQuarticVariation.weight (clock s) two one N) (phaseWindow p (clock s) B h S H U N) := by
  let a := monus (S*H) U
  let W := ComplexQuarticVariation.weight (clock s) two one N
  let M := two*U
  let X := cutoffData p s B h S H a N
  let Y := cutoffData p (clock s) B h S H a N
  refine (GaussianRationalFiniteSum.sum_congr_bounded cutoffBody (multiplyBody phaseBody) M X (pairT W Y) (.allI (.impI ?_))).eqTrans
    (sum_multiply phaseBody W M Y)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (two*sh U) :: Γ.map Fm.shift
  let j := monus (sh S*sh H) (sh U)+i
  let W' := ComplexQuarticVariation.weight (clock (sh s)) two one (sh N)
  let Y' := cutoffData (sh p) (clock (sh s)) (sh B) (sh h) (sh S) (sh H) (monus (sh S*sh H) (sh U)) (sh N)
  have e := (cutoff_body_at (Γ := Δ) (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) (monus (sh S*sh H) (sh U))
    (sh N) i).eqTrans (cutoff_cell_weight (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) j (sh N))
  have f := (multiply_body_at (Γ := Δ) phaseBody W' i Y').eqTrans
    (qmul_congr (.eqRefl _) (phase_body_at (sh p) (clock (sh s)) (sh B) (sh h) (sh S) (sh H) _ (sh N) i))
  simpa only [termsEqual,Δ,i,sh,j,W',Y',X,Y,W,a,M,Syn.shift,subst_pairT,subst_cutoffData,
    RetainedPrimePowerEulerName.subst_clock,ComplexQuarticVariation.subst_weight,PTm.subst_mul,PTm.subst_monus,
    two,one,PTm.subst_succ,PTm.subst_zero] using e.eqTrans f.eqSymm

private theorem numerator_weight_bound (p B h S H j : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (numeratorWeight p B h S H j) (num 3*pw B (num 3)) (weightDenominator h S) := by
  let C := pw B (num 3)
  let z := ComplexPhase.sample p B (S*H) j S
  let h₆ := num 6*h
  have hd : Γ ⊢[PRAAx] le one h₆ := positive_product _ _ (Common.one_le_succ (num 5)) hh
  have numBound := bound_congr (natScale_as_product C z).eqSymm (mul_comm C (num 3)) (.eqRefl _)
    (bounded_product_one (natural_point_bound C) (ComplexPhaseMagnitude.sample_bound_three p B (S*H) j S (.andI hB hS)))
  have inv := inverse_bound _ _ _ hd (le_refl one) (kernel_denominator_lower h S H j hS)
  have both := bounded_product _ _ _ _ _ _ (le_refl one) hd numBound inv
  exact bound_congr (.eqRefl _) (by ipra_ring) (by dsimp only [weightDenominator,h₆]; ipra_ring)
    (bounded_product _ _ _ _ _ _ hS (positive_product _ _ (le_refl one) hd) (contour_step_bound S hS) both)

/-- The two phase unit bounds over the literal window, with the mesh denominator retained. -/
theorem phase_window_bound (p t B h S H U N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (phaseWindow p t B h S H U N)
      ((two*U)*(num 9*pw B (num 3))) (weightDenominator h S) := by
  let X := cutoffData p t B h S H (monus (S*H) U) N
  have hD := weight_denominator_positive h S hh hS
  refine uniform_sum_bound phaseBody (two*U) X (num 9*pw B (num 3)) (weightDenominator h S) hD (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let a := monus (sh S*sh H) (sh U)
  let j := a+i
  let Δ := lt i (two*sh U) :: Γ.map Fm.shift
  have hB' : Δ ⊢[PRAAx] le one (sh B) := (Order.shift_one_le hB).wk
  have hh' : Δ ⊢[PRAAx] le one (sh h) := (Order.shift_one_le hh).wk
  have hS' : Δ ⊢[PRAAx] le one (sh S) := (Order.shift_one_le hS).wk
  have hN' : Δ ⊢[PRAAx] le one (sh N) := (Order.shift_one_le hN).wk
  have w := numerator_weight_bound (sh p) (sh B) (sh h) (sh S) (sh H) j hB' hh' hS'
  have ph := ComplexPhaseMagnitude.sample_bound_three (sh t) (sh N) j (sh S*sh H) (sh S) (.andI hN' hS')
  have e := phase_body_at (Γ := Δ) (sh p) (sh t) (sh B) (sh h) (sh S) (sh H) a (sh N) i
  have result : Δ ⊢[PRAAx] bounded
      (inst2 phaseBody i (cutoffData (sh p) (sh t) (sh B) (sh h) (sh S) (sh H) a (sh N)))
      (num 9*pw (sh B) (num 3)) (weightDenominator (sh h) (sh S)) :=
    bound_congr e.eqSymm (by ipra_ring) (Common.mul_one_right _)
      (bounded_product _ _ _ _ _ _ (weight_denominator_positive (sh h) (sh S) hh' hS') (le_refl one) w ph)
  simpa only [summandsBounded,X,a,Δ,i,sh,Syn.shift,subst_cutoffData,subst_weightDenominator,
    PTm.subst_num,PTm.subst_mul,PTm.subst_monus,pw,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero]
    using result

/-- Replace the actual rounded real weight by the exact reciprocal square.
This cost uses the original clock and does not require the phase approximation to pay it. -/
theorem cutoff_window_exact_weight (p s B h S H U N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (cutoffWindow p s B h S H U N)
      (qmul (inversePower two N) (phaseWindow p (clock s) B h S H U N))
      ((two*U)*(num 9*pw B (num 3))) (weightDenominator h S*unit (clock s)) := by
  let W := ComplexQuarticVariation.weight (clock s) two one N
  let I := inversePower two N
  let P := phaseWindow p (clock s) B h S H U N
  exact distance_congr ((qmul_commutative P W).eqTrans (cutoff_window_weight p s B h S H U N).eqSymm)
    (qmul_commutative P I) (Common.mul_one_right _) (.eqRefl _)
    (distance_mul_left (weight_denominator_positive h S hh hS) (unit_positive _)
      (phase_window_bound p (clock s) B h S H U N hB hh hS hN) (integral_weight_distance (clock s) two N hN))

/-- Retiming the Euler phase holds the original cutoff, right ordinates,
kernel phase clock and vertical step fixed. -/
theorem phase_window_later (p t t' B h S H U N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] le t t') :
    Γ ⊢[PRAAx] distanceBounded (phaseWindow p t' B h S H U N) (phaseWindow p t B h S H U N)
      ((two*U)*(num 3*pw B (num 3))) (weightDenominator h S*unit t) := by
  let a := monus (S*H) U
  let X := cutoffData p t' B h S H a N
  let Y := cutoffData p t B h S H a N
  have hd := weight_denominator_positive h S hh hS
  refine sum_distance phaseBody phaseBody (two*U) X Y (num 3*pw B (num 3)) (weightDenominator h S*unit t)
    (positive_product _ _ hd (unit_positive t)) (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let a' := monus (sh S*sh H) (sh U)
  let j := a'+i
  let Δ := lt i (two*sh U) :: Γ.map Fm.shift
  have hB' : Δ ⊢[PRAAx] le one (sh B) := (Order.shift_one_le hB).wk
  have hh' : Δ ⊢[PRAAx] le one (sh h) := (Order.shift_one_le hh).wk
  have hS' : Δ ⊢[PRAAx] le one (sh S) := (Order.shift_one_le hS).wk
  have hN' : Δ ⊢[PRAAx] le one (sh N) := (Order.shift_one_le hN).wk
  have ht' : Δ ⊢[PRAAx] le (sh t) (sh t') := (Order.shift_le ht).wk
  have w := numerator_weight_bound (sh p) (sh B) (sh h) (sh S) (sh H) j hB' hh' hS'
  have ph := ComplexPhase.later_error (sh t) (sh t') (sh N) j (sh S*sh H) (sh S) hN' ht'
  have e := phase_body_at (Γ := Δ) (sh p) (sh t') (sh B) (sh h) (sh S) (sh H) a' (sh N) i
  have f := phase_body_at (Γ := Δ) (sh p) (sh t) (sh B) (sh h) (sh S) (sh H) a' (sh N) i
  simpa only [termsDistance,X,Y,a,a',Δ,i,sh,Syn.shift,subst_cutoffData,subst_weightDenominator,subst_unit,
    PTm.subst_num,PTm.subst_mul,PTm.subst_monus,pw,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero]
    using distance_congr e.eqSymm f.eqSymm (Common.mul_one_right _) (.eqRefl _)
      (distance_mul_left (weight_denominator_positive (sh h) (sh S) hh' hS') (unit_positive (sh t)) w ph)

/-- With the exact reciprocal square in place, a later phase comparison
retains inverse-square decay at each positive Euler index. -/
theorem exact_weight_phase_window_later (p t t' B h S H U N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] le t t') :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inversePower two N) (phaseWindow p t' B h S H U N))
      (qmul (inversePower two N) (phaseWindow p t B h S H U N))
      ((two*U)*(num 3*pw B (num 3))) (pw N two*(weightDenominator h S*unit t)) := by
  have hP := power_positive N two hN
  have factor : Γ ⊢[PRAAx] bounded (inversePower two N) one (pw N two) := radius_bounded one _ hP
  exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _)
    (distance_mul_left hP (positive_product _ _ (weight_denominator_positive h S hh hS) (unit_positive t))
      factor (phase_window_later p t t' B h S H U N hB hh hS hN ht))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronPhaseWindow
