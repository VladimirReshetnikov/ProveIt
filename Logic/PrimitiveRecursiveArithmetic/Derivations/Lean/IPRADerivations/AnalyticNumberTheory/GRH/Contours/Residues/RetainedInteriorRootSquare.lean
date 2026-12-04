import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleSubdivision

/-! # A mesh-aligned square around a strictly crossed returned root -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRootSquare

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale re im eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_scale im_scale)
open GaussianRationalHorner (canonical canonical_unique represents ofGaussian_represents ofGaussian_canonical
  represents_congr positive_product)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalSyntheticDivision (rescale_to)
open RetainedHorizontalContourGeometry (centered)
open RetainedRectangleRootSelection (crossingSyntax crossingBit crossing_bit_iff crossing_bit_scale)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def realPositive (J r : PTm n) : PTm n := (re (rawGaussian r)).pos+anchor J*rawDen r
def realNegative (r : PTm n) : PTm n := (re (rawGaussian r)).neg
def imagPositive (r : PTm n) : PTm n := (im (rawGaussian r)).pos
def imagNegative (r : PTm n) : PTm n := (im (rawGaussian r)).neg

/-- Strict versions of the four tests used by the existing crossing bit. -/
def strictInterior (J S L U r : PTm n) : Fm PTm n :=
  lt (L*rawDen r+S*realNegative r) (S*realPositive J r) ⋏
    (lt (realPositive J r) (two*rawDen r+realNegative r) ⋏
      (lt (S*imagNegative r) (U*rawDen r+S*imagPositive r) ⋏
        lt (S*imagPositive r) (U*rawDen r+S*imagNegative r)))

/-- The same weak crossing bit and explicit inequality at each side
suffice for strict crossing. -/
theorem strict_of_bit (J S L U r : PTm n)
    (h : Γ ⊢[PRAAx] crossingBit J S L U r ≐ one)
    (hx₀ : Γ ⊢[PRAAx] neg (L*rawDen r+S*realNegative r ≐ S*realPositive J r))
    (hx₁ : Γ ⊢[PRAAx] neg (realPositive J r ≐ two*rawDen r+realNegative r))
    (hy₀ : Γ ⊢[PRAAx] neg (S*imagNegative r ≐ U*rawDen r+S*imagPositive r))
    (hy₁ : Γ ⊢[PRAAx] neg (S*imagPositive r ≐ U*rawDen r+S*imagNegative r)) :
    Γ ⊢[PRAAx] strictInterior J S L U r := by
  have tests : Γ ⊢[PRAAx] le (L*rawDen r+S*realNegative r) (S*realPositive J r) ⋏
      (le (realPositive J r) (two*rawDen r+realNegative r) ⋏
        (le (S*imagNegative r) (U*rawDen r+S*imagPositive r) ⋏
          le (S*imagPositive r) (U*rawDen r+S*imagNegative r))) :=
    .impE (crossing_bit_iff J S L U r).andE₁ h
  exact .andI (Order.lt_of_le_of_ne tests.andE₁ hx₀)
    (.andI (Order.lt_of_le_of_ne tests.andE₂.andE₁ hx₁)
      (.andI (Order.lt_of_le_of_ne tests.andE₂.andE₂.andE₁ hy₀)
        (Order.lt_of_le_of_ne tests.andE₂.andE₂.andE₂ hy₁)))

/-- The root's physical abscissa numerator after refining by its raw denominator. -/
def centerX (J S r : PTm n) : PTm n := monus (S*realPositive J r) (S*realNegative r)

/-- The upward ordinate index on the same refined rectangle. -/
def centerY (S U r : PTm n) : PTm n :=
  monus (U*rawDen r+S*imagPositive r) (S*imagNegative r)

private theorem subtract_lower {a p q : PTm n} (h : Γ ⊢[PRAAx] lt (a+q) p) :
    Γ ⊢[PRAAx] lt a (monus p q) := by
  have hq := le_trans (le_add_left q a) (le_of_lt h)
  exact le_of_add_le_add_right (c := q) (le_congr (by ipra_ring)
    ((eq_add_of_le hq).eqTrans (add_comm _ _)) h)

private theorem subtract_upper {b p q : PTm n} (hq : Γ ⊢[PRAAx] le q p)
    (h : Γ ⊢[PRAAx] lt p (b+q)) : Γ ⊢[PRAAx] lt (monus p q) b := by
  have e := congrSucc ((eq_add_of_le hq).eqTrans (add_comm q (monus p q)))
  exact le_of_add_le_add_right (c := q) (le_congr (e.eqTrans (by ipra_ring)) (.eqRefl _) h)

theorem center_bounds (J S L U r : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    Γ ⊢[PRAAx] lt (L*rawDen r) (centerX J S r) ⋏
      (lt (centerX J S r) (two*(S*rawDen r)) ⋏
        (lt zero (centerY S U r) ⋏ lt (centerY S U r) (two*(U*rawDen r)))) := by
  let D := rawDen r
  let P := S*realPositive J r
  let Q := S*realNegative r
  let A := U*D+S*imagPositive r
  let B := S*imagNegative r
  have hx := hi.andE₁
  have hq : Γ ⊢[PRAAx] le Q P := le_trans (le_add_left Q (L*D)) (le_of_lt hx)
  have hx₂ : Γ ⊢[PRAAx] lt P (two*(S*D)+Q) :=
    lt_congr (.eqRefl _) (by unfold D Q; ipra_ring) (Order.mul_lt_mul_left hS hi.andE₂.andE₁)
  have hy := hi.andE₂.andE₂.andE₁
  have hy₀ : Γ ⊢[PRAAx] lt (zero+B) A := lt_congr (zero_add B).eqSymm (.eqRefl _) hy
  have hy₂ : Γ ⊢[PRAAx] lt A (two*(U*D)+B) := by
    have h := add_le_add_left (U*D) hi.andE₂.andE₂.andE₂
    exact le_congr (add_succ _ _) (by unfold D B; ipra_ring) h
  exact .andI (subtract_lower hx) (.andI (subtract_upper hq hx₂)
    (.andI (subtract_lower hy₀) (subtract_upper (le_of_lt hy) hy₂)))

/-- The exact refined mesh query represents the given root, at the common
denominator and with the original Taylor anchor. -/
theorem center_represents (J S L U r K : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    let D := rawDen r
    Γ ⊢[PRAAx] represents (centered J (K*centerX J S r) (K*(S*D)) (K*centerY S U r) (K*(U*D)))
      (scale (K*S) (rawGaussian r)) (K*(S*D)) := by
  let D := rawDen r
  let d := K*(S*D)
  let R := rawGaussian r
  let A := code (⟨K*centerX J S r,d*anchor J⟩ : ZT n) (⟨K*centerY S U r,K*(U*D)⟩ : ZT n)
  have hd := positive_product _ _ hK (positive_product _ _ hS (raw_den_positive r))
  have hx : Γ ⊢[PRAAx] le (S*realNegative r) (S*realPositive J r) :=
    le_trans (le_add_left (S*realNegative r) (L*D)) (le_of_lt hi.andE₁)
  have hy := le_of_lt hi.andE₂.andE₂.andE₁
  have eq : Γ ⊢[PRAAx] equal A (scale (K*S) R) := by
    apply equal_of_values
    · rw [re_scale]
      dsimp only [A,d]
      rw [eval_re_code]
      simp only [ZT.toZ]
      have ex := natEq (eq_add_of_le hx)
      change 𝔞 (S*realPositive J r) = 𝔞 (S*realNegative r+centerX J S r) at ex
      simp only [realPositive,realNegative,Q.mk_add,Q.mk_mul,map_add,map_mul] at ex
      dsimp only [R,D]
      ipra_simps
      linear_combination -(𝔞 K)*ex
    · rw [im_scale]
      dsimp only [A]
      rw [eval_im_code]
      simp only [ZT.toZ]
      have ey := natEq (eq_add_of_le hy)
      change 𝔞 (U*D+S*imagPositive r) = 𝔞 (S*imagNegative r+centerY S U r) at ey
      simp only [imagPositive,imagNegative,D,Q.mk_add,Q.mk_mul,map_add,map_mul] at ey
      dsimp only [R,D]
      ipra_simps
      linear_combination -(𝔞 K)*ey
  exact represents_congr (.eqRefl _) eq (.eqRefl _) (ofGaussian_represents A d hd)

theorem center_eq (J S L U r K : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) (hc : Γ ⊢[PRAAx] canonical r) :
    let D := rawDen r
    Γ ⊢[PRAAx] centered J (K*centerX J S r) (K*(S*D)) (K*centerY S U r) (K*(U*D)) ≐ r := by
  let D := rawDen r
  let d := K*(S*D)
  have hd := positive_product _ _ hK (positive_product _ _ hS (raw_den_positive r))
  have r' := rescale_to r (rawGaussian r) D (K*S) d (raw_represents (Γ := Γ) r) (by unfold d; ipra_ring)
  exact canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hd) hc hd
    (center_represents J S L U r K hS hK hi) r'

/-- Scaling by both the raw root denominator and any subsequent mesh
factor preserves the literal original residue-multiplicity bit. -/
theorem square_refinement_crossing_bit (J S L U r K : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    let D := rawDen r
    Γ ⊢[PRAAx] crossingBit J (K*(S*D)) (K*(L*D)) (K*(U*D)) r ≐ crossingBit J S L U r := by
  let D := rawDen r
  let F := K*D
  have hF := positive_product _ _ hK (raw_den_positive r)
  have e : Γ ⊢[PRAAx] crossingBit J (K*(S*D)) (K*(L*D)) (K*(U*D)) r ≐
      crossingBit J (F*S) (F*L) (F*U) r := by
    ipra_congr (crossingBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,by unfold F; ipra_ring,by unfold F; ipra_ring,by unfold F; ipra_ring,.eqRefl r]
  exact e.eqTrans (crossing_bit_scale J S L U r F hF)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRootSquare
