import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelDividedDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightedPhaseAgreement

/-! # Match the actual smoothing numerator to named exponentials -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelNumeratorExponential

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale oneCode eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add re_scale im_scale)
open GaussianRationalHorner (qadd qmul qzero ofGaussian_represents ofGaussian_canonical canonical_unique
  qadd_represents qadd_canonical represents_congr represents_rescale)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qsub_congr reverse_difference)
open GaussianRationalNaturalScale (natScale natScale_as_product naturalPoint natural_point_represents)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalRoundedPower (distance_mul_left_one distance_mul_left)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianNamedDifference (difference_distance)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (rowCost factoredSample weighted_phase_against_anchor coordinate displacement)
open RawCharacterNamedRationalPower (weightCoordinate)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open RetainedHorizontalContourKernel (powerSample)
open RetainedHorizontalContourGeometry (point)
open RetainedKernelDividedDifference (numerator)
open ComplexQuarticVariation (weightedPhase weight weight_bound)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonClock (p S : PTm n) : PTm n := p+rawClock p S

def powerTarget (p N x S a b : PTm n) : PTm n :=
  natScale (pw N (num 3)) (factoredSample p N two (monus (two*S) x) S b a S)

def powerCost (N x S a b : PTm n) : PTm n :=
  pw N (num 3)*(one+rowCost N (monus (two*S) x) S b a S)

def numeratorTarget (p y h x S a b : PTm n) : PTm n :=
  qsub (powerTarget p (y+h) x S a b) (powerTarget p y x S a b)

def numeratorCost (y h x S a b : PTm n) : PTm n :=
  powerCost (y+h) x S a b+powerCost y x S a b

/-- The original kernel's single weight/phase clock pays the two
internal clocks of the named exponential using an explicit reserve. -/
theorem power_against_factored (p K N x S a b : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hp : Γ ⊢[PRAAx] le p K) (hK : Γ ⊢[PRAAx] le (rawClock p S) K) :
    Γ ⊢[PRAAx] distanceBounded (powerSample K N x S a b) (powerTarget p N x S a b)
      (powerCost N x S a b) (unit p) := by
  let A := pw N (num 3)
  let c := monus (two*S) x
  let W := weight K c S N
  let target := factoredSample p N two c S b a S
  have hW : Γ ⊢[PRAAx] bounded W one one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le K c S N))
      (weight_bound K c S N)
  have delay : Γ ⊢[PRAAx] distanceBounded (weightedPhase K K c S b a S N) (weightedPhase K p c S b a S N)
      one (unit p) :=
    distance_congr (.eqRefl _) (.eqRefl _) (one_mul one) (.eqRefl _)
      (distance_mul_left_one (unit_positive p) hW (ComplexPhase.later_error p K N b a S hN hp))
  have next := weighted_phase_against_anchor p K N two c S b a S hN hS hK
  have both : Γ ⊢[PRAAx] distanceBounded (weightedPhase K K c S b a S N) target
      (one+rowCost N c S b a S) (unit p) :=
    distance_triangle_same _ _ _ _ _ _ (unit_positive p) delay next
  exact distance_congr (natScale_as_product A _).eqSymm (natScale_as_product A _).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive p) (natural_point_bound A) both)

theorem numerator_against_factored (p K y h x S a b : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S)
    (h₁ : Γ ⊢[PRAAx] le p K) (h₂ : Γ ⊢[PRAAx] le (rawClock p S) K) :
    Γ ⊢[PRAAx] distanceBounded (numerator K y h x S a b)
      (numeratorTarget p y h x S a b) (numeratorCost y h x S a b) (unit p) := by
  have a₀ := power_against_factored p K (y+h) x S a b (le_trans hy (le_add_right y h)) hS h₁ h₂
  have b₀ := power_against_factored p K y x S a b hy hS h₁ h₂
  exact difference_distance _ _ _ _ _ _ _ (unit_positive p) a₀ b₀

theorem scheduled_numerator (p y h x S a b : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (numerator (commonClock p S) y h x S a b)
      (numeratorTarget p y h x S a b) (numeratorCost y h x S a b) (unit p) :=
  numerator_against_factored p (commonClock p S) y h x S a b hy hS (le_add_right _ _) (le_add_left _ _)

def pairClock (p S T : PTm n) : PTm n := p+(rawClock p S+rawClock p T)

/-- Use the actual kernel numerator at the same clock for the query and
the returned root, even if their raw denominators differ. The loss is
the exact sum of the two sampler errors times the accepted inverse gap. -/
theorem numerator_division_error (p y h x S a b X T A B M E : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E)
    (gap : Γ ⊢[PRAAx] lower (qsub (point x S a b) (point X T A B)) M E) :
    let K := pairClock p S T
    let g := reciprocal (qsub (point x S a b) (point X T A B))
    Γ ⊢[PRAAx] distanceBounded (qmul (qsub (numerator K y h x S a b) (numerator K y h X T A B)) g)
      (qmul (qsub (numeratorTarget p y h x S a b) (numeratorTarget p y h X T A B)) g)
      (E*(numeratorCost y h x S a b+numeratorCost y h X T A B)) (M*unit p) := by
  let K := pairClock p S T
  let δ := qsub (point x S a b) (point X T A B)
  let g := reciprocal δ
  have hs : Γ ⊢[PRAAx] le (rawClock p S) K :=
    le_trans (le_add_right _ _) (le_add_left _ _)
  have ht : Γ ⊢[PRAAx] le (rawClock p T) K :=
    le_trans (le_add_left _ _) (le_add_left _ _)
  have a₀ := numerator_against_factored p K y h x S a b hy hS (le_add_right _ _) hs
  have b₀ := numerator_against_factored p K y h X T A B hy hT (le_add_right _ _) ht
  have d := difference_distance _ _ _ _ _ _ _ (unit_positive p) a₀ b₀
  have reciprocalBound : Γ ⊢[PRAAx] bounded g E M := inverse_bound δ M E hM hE gap
  exact distance_congr (qmul_commutative g _) (qmul_commutative g _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left hM (unit_positive p) reciprocalBound d)

/-- At the actual kernel coordinates, the named exponential at anchor
two has displacement exactly minus the physical query. -/
theorem affine_displacement (x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S)) :
    Γ ⊢[PRAAx] displacement two (monus (two*S) x) S b a S ≐ qnegative (point x S a b) := by
  let m := monus (two*S) x
  let u := weightCoordinate m S
  let v := RawCharacterWeightedPhaseAgreement.ordinate b a S
  let z := point x S a b
  let t : PTm n := naturalPoint two
  let A := radiusNumerator m
  let B := ComplexPhase.numerator b a
  let C := code (ZT.ofNat x) (⟨a,b⟩ : ZT n)
  let W := scale S (scale two oneCode)
  have hu : Γ ⊢[PRAAx] GaussianRationalHorner.represents u A S := ofGaussian_represents A S hS
  have hv : Γ ⊢[PRAAx] GaussianRationalHorner.represents v B S := ofGaussian_represents B S hS
  have hz : Γ ⊢[PRAAx] GaussianRationalHorner.represents z C S := ofGaussian_represents C S hS
  have ht : Γ ⊢[PRAAx] GaussianRationalHorner.represents t W S :=
    represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (one_mul S)
      (represents_rescale t (scale two oneCode) one S (natural_point_represents two))
  let add := ComplexLogarithmRemainder.add (n:=n)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (add (add A B) C) W := by
    apply equal_of_values
    · simp only [add,re_add,re_scale,A,B,C,W,radiusNumerator,ComplexPhase.numerator,oneCode,eval_re_code]
      simp only [ZT.toZ_ofNat]
      have eq := natEq (eq_add_of_le hx)
      dsimp [m]
      simp only [Q.mk_mul,map_mul,Q.mk_add,map_add] at eq
      ipra_simps
      linear_combination -eq
    · simp only [add,im_add,im_scale,A,B,C,W,radiusNumerator,ComplexPhase.numerator,oneCode,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
  have repr := qadd_represents (qadd u v) z (add A B) C S hS (qadd_represents u v A B S hS hu hv) hz
  have sum : Γ ⊢[PRAAx] qadd (qadd u v) z ≐ t :=
    canonical_unique _ _ W S (qadd_canonical _ _) (ofGaussian_canonical _ _ (le_refl one)) hS
      (represents_congr (.eqRefl _) e (.eqRefl _) repr) ht
  have flipped : Γ ⊢[PRAAx] qsub t (qadd u v) ≐ z :=
    (qsub_congr sum.eqSymm (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qadd_sub_cancel (qadd u v) z
      (ofGaussian_canonical C S hS))
  exact (reverse_difference t (qadd u v)).eqTrans (by
    ipra_congr (qnegative (var 0) : PTm 1) with [flipped])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelNumeratorExponential
