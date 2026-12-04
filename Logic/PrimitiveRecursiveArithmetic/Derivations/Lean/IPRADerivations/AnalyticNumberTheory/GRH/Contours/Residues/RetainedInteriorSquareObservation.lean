import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorSquareReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinNameAssembly

/-! # Quantitative comparison of the literal interior square with the native full turn -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorSquareObservation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_sub im_sub re_scale im_scale)
open GaussianRationalHorner (qadd qmul ofGaussian ofGaussian_represents ofGaussian_canonical canonical_unique
  represents_congr positive_product)
open GaussianRationalMetric (qsub qsub_represents qsub_canonical bounded bounded_of_same_denominator distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale distance_symmetric distance_triangle_same)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianNameArithmetic (sum_distance add_fast)
open GaussianNameRingLaws (add_sample_error)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at)
open GaussianCoefficientNameBounds (unit unit_positive)
open CharacterMachinFullTurnName (fullTurnName)
open CharacterMachinNameAssembly (doubleNameF doubleData fourNameF fourData)
open GaussianArctangentCayleyStep (increment incrementCode)
open GaussianArctangentCayleyValues (denominator imaginaryCode denominator_positive)
open GaussianArctangentPartialQuadrature (observation sample mesh mesh_positive finite_comparison nameF data name_regular sample_at)
open RetainedInteriorSquareEvenSum (symmetricSum symmetric_correction)
open RetainedInteriorSquareReduction (centralSquare central_square_reduction)
open RetainedInteriorRootSquare (strictInterior)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twice (z : PTm n) : PTm n := qadd z z
def fourfold (z : PTm n) : PTm n := twice (twice z)

def squareAngle (K : PTm n) : PTm n := twice (symmetricSum K)

private def minusI : PTm n := code (ZT.ofNat zero) (⟨zero,one⟩ : ZT n)

private theorem right_endpoint (K : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] increment K K ≐ ofGaussian imaginaryCode K := by
  let E := denominator K K
  have hE := denominator_positive K K hK
  have eq : Γ ⊢[PRAAx] K*(two*K) ≐ E := by unfold E denominator; ipra_ring
  have h := GaussianRationalSyntheticDivision.rescale_to (ofGaussian imaginaryCode K) imaginaryCode K
    (two*K) E (ofGaussian_represents _ _ hK) eq
  have e : Γ ⊢[PRAAx] equal (incrementCode K) (scale (two*K) imaginaryCode) := by
    apply equal_of_values <;> simp only [re_scale,im_scale] <;>
      simp only [incrementCode,imaginaryCode,eval_re_code,eval_im_code,ZT.toZ_ofNat] <;> ipra_simps <;> ring
  exact canonical_unique _ _ _ E (ofGaussian_canonical _ _ hE) (ofGaussian_canonical _ _ hK) hE
    (represents_congr (.eqRefl _) e (.eqRefl _) (ofGaussian_represents _ _ hE)) h

private theorem left_endpoint (K : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] increment K zero ≐ ofGaussian (incrementCode one) K := by
  let E := denominator K zero
  have hE := denominator_positive K zero hK
  have eq : Γ ⊢[PRAAx] K*K ≐ E := by unfold E denominator; ipra_ring
  have h := GaussianRationalSyntheticDivision.rescale_to (ofGaussian (incrementCode one) K) (incrementCode one)
    K K E (ofGaussian_represents _ _ hK) eq
  have e : Γ ⊢[PRAAx] equal (incrementCode K) (scale K (incrementCode one)) := by
    apply equal_of_values <;> simp only [re_scale,im_scale] <;>
      simp only [incrementCode,eval_re_code,eval_im_code,ZT.toZ_ofNat] <;> ipra_simps <;> ring
  exact canonical_unique _ _ _ E (ofGaussian_canonical _ _ hE) (ofGaussian_canonical _ _ hK) hE
    (represents_congr (.eqRefl _) e (.eqRefl _) (ofGaussian_represents _ _ hE)) h

/-- The correction resulting from the actual left endpoints is exactly
the negative imaginary unit divided by the square's half-width count. -/
theorem native_endpoint_correction (K : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] qsub (symmetricSum K) (twice (observation one one K)) ≐ ofGaussian minusI K := by
  let A : PTm n := imaginaryCode
  let B := incrementCode (one : PTm n)
  have p := qsub_represents (ofGaussian A K) (ofGaussian B K) A B K hK
    (ofGaussian_represents A K hK) (ofGaussian_represents B K hK)
  have e : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub A B) minusI := by
    apply equal_of_values <;> simp only [re_sub,im_sub] <;>
      simp only [A,B,imaginaryCode,incrementCode,minusI,eval_re_code,eval_im_code] <;>
      simp only [ZT.toZ,ZT.ofNat] <;> (try ipra_simps; ring)
  exact (symmetric_correction K hK).eqTrans
    ((qsub_congr (right_endpoint K hK) (left_endpoint K hK)).eqTrans
      (canonical_unique _ _ _ K (qsub_canonical _ _) (ofGaussian_canonical _ _ hK) hK
        (represents_congr (.eqRefl _) e (.eqRefl _) p) (ofGaussian_represents _ _ hK)))

theorem native_endpoint_error (K : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] distanceBounded (symmetricSum K) (twice (observation one one K)) one K := by
  have h : Γ ⊢[PRAAx] normSq (minusI : PTm n) ≐ one*one := by
    apply deriveNat
    rw [minusI,normSq_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    ring
  exact bound_congr (native_endpoint_correction K hK).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_of_same_denominator hK (ofGaussian_represents minusI K hK)
      (le_congr h.eqSymm (.eqRefl _) (le_refl _)))

private theorem twice_distance {x y A D : PTm n} (h : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] distanceBounded x y A D) :
    Γ ⊢[PRAAx] distanceBounded (twice x) (twice y) (A+A) D :=
  sum_distance _ _ _ _ _ _ _ h e e

/-- Reduce the finite square angle to the original dyadic at-one
quadrature. Its mesh allowance and the dyadic allowance are explicit. -/
theorem native_angle_error (K p : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] distanceBounded (squareAngle K) (fourfold (sample p one one))
      (num 18*unit p+num 4*K) (K*unit p) := by
  let T := unit p
  let N := mesh p
  let D := K*T
  have hT := unit_positive (Γ := Γ) p
  have hN := mesh_positive (Γ := Γ) p
  have hD := positive_product _ _ hK hT
  have endpoint := distance_radius_scale hK hT (twice_distance hK (native_endpoint_error K hK))
  have finite₀ := finite_comparison (Γ := Γ) one one K N (le_refl _) (le_refl _) hK hN
  have eq : Γ ⊢[PRAAx] (num 4*N+num 4*K)*D ≐ (num 4*T+K)*(K*N) := by
    unfold D N T mesh
    ipra_ring
  have finite : Γ ⊢[PRAAx] distanceBounded (observation one one K) (sample p one one) (num 4*T+K) D :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hK hN) hD
      (le_congr eq.eqSymm (.eqRefl _) (le_refl _)) finite₀
  have four := twice_distance hD (twice_distance hD finite)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold T; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD endpoint four)

def atOneFourF : PR 2 := fourNameF nameF
def atOneFourData : PTm n := fourData (data one one)

theorem native_four_regular : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN atOneFourF
    (atOneFourData : PTm n) := by
  let d := data (one : PTm n) one
  have f := name_regular (Γ := Γ) (one : PTm n) one (le_refl _) (le_refl _)
  have g := add_fast nameF nameF d d f f
  exact add_fast (doubleNameF nameF) (doubleNameF nameF) (doubleData d) (doubleData d) g g

theorem native_four_sample (p : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (fourfold (sample p one one)) (ap2 atOneFourF p atOneFourData)
      (num 9) (unit p) := by
  let d := data (one : PTm n) one
  let g := doubleNameF nameF
  let e := doubleData d
  have hp := unit_positive (Γ := Γ) p
  have f := name_regular (Γ := Γ) (one : PTm n) one (le_refl _) (le_refl _)
  have gg := add_fast nameF nameF d d f f
  have two := add_sample_error nameF nameF d d p f f
  have four := add_sample_error g g e e p gg gg
  have atp := sample_at (Γ := Γ) p one one
  have two' := distance_congr (.eqRefl _) (qadd_congr atp atp) (.eqRefl _) (.eqRefl _) two
  have h := distance_triangle_same _ _ _ _ _ _ hp four (twice_distance hp two')
  exact distance_symmetric _ _ _ _ hp
    (distance_congr (.eqRefl _) (.eqRefl _) (by unfold GaussianNameRingLaws.three; ipra_ring) (.eqRefl _) h)

/-- The sole remaining name comparison is equality of the native at-one
full turn and the actual Machin full-turn phase. With that comparison
supplied, this is a quantitative object theorem on the literal square. -/
theorem square_against_machin_of_cross (J S L U r K c B D p z : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D)
    (cross : Γ ⊢[PRAAx] crossEquivalent atOneFourF fullTurnName atOneFourData z) :
    Γ ⊢[PRAAx] distanceBounded (centralSquare J S U r K c) (qmul c (ap2 fullTurnName p z))
      (B*(num 18*unit p+num 15*K)) (D*(K*unit p)) := by
  let T := unit p
  have hp := unit_positive (Γ := Γ) p
  have hm := positive_product _ _ hK hp
  have dyadic := distance_triangle_same _ _ _ _ _ _ hp (native_four_sample p) (cross_diagonal_at p cross)
  have dyadic' := distance_radius_scale hp hK dyadic
  have paid : Γ ⊢[PRAAx] distanceBounded (fourfold (sample p one one)) (ap2 fullTurnName p z)
      (num 11*K) (K*T) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (mul_comm _ _) dyadic'
  have e := distance_triangle_same _ _ _ _ _ _ hm (native_angle_error K p hK) paid
  have target : Γ ⊢[PRAAx] centralSquare J S U r K c ≐ qmul c (squareAngle K) :=
    (central_square_reduction J S L U r K c hS hK hi).eqTrans
      ((qmul_add c (symmetricSum K) (symmetricSum K)).eqSymm)
  exact distance_congr target.eqSymm (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_mul_left hD hm hc e)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorSquareObservation
