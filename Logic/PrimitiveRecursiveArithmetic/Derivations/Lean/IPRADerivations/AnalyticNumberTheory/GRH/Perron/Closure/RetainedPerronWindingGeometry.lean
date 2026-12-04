import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootSquare
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra

/-! The two prescribed Perron poles on the positive-coordinate chart
of the left-closing rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronWindingGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product ofGaussian_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianDominantPairAlgebra (represents_cross)
open ComplexLogarithmRemainder (code re im eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_re equal_im re_scale im_scale)
open RetainedHorizontalContourGeometry (centered)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedRectangleRootSelection (crossingBit crossing_bit_iff crossing_bit_cases)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lt_add_right {a b : PTm n} (d : PTm n) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (a+d) (b+d) :=
  le_congr (succ_add a d) (.eqRefl _) (add_le_add_right d h)

private theorem real_vertex_coordinates (J S U x : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let r := centered J x S U U
    let D := rawDen r
    Γ ⊢[PRAAx] (S*realPositive J r ≐ x*D+S*realNegative r) ⋏
      (S*imagPositive r ≐ S*imagNegative r) := by
  let r := centered J x S U U
  let D := rawDen r
  let A := code (⟨x,S*anchor J⟩ : ZT n) (⟨U,U⟩ : ZT n)
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive r
  have eq := represents_cross r (rawGaussian r) A D S (raw_represents r) (ofGaussian_represents A S hS)
  have real : Γ ⊢[PRAAx] S*realPositive J r ≐ x*D+S*realNegative r := by
    have er := equal_re eq
    dsimp only [A] at er
    simp only [re_scale,eval_re_code] at er
    apply deriveNat
    dsimp only [realPositive,realNegative]
    simp only [ZT.toZ] at er
    ipra_simps
    linear_combination er
  have imag : Γ ⊢[PRAAx] S*imagPositive r ≐ S*imagNegative r := by
    have ei := equal_im eq
    dsimp only [A] at ei
    simp only [im_scale,eval_im_code] at ei
    simp only [ZT.toZ] at ei
    apply deriveNat
    dsimp only [imagPositive,imagNegative]
    ipra_simps
    linear_combination ei
  exact .andI real imag

/-- A real point at an interior grid abscissa passes the original
strict crossing predicate, including after normalization of its code. -/
theorem strict_interior_real_vertex (J S L U x : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le one U)
    (hL : Γ ⊢[PRAAx] lt L x) (hR : Γ ⊢[PRAAx] lt x (two*S)) :
    Γ ⊢[PRAAx] strictInterior J S L U (centered J x S U U) := by
  let r := centered J x S U U
  let D := rawDen r
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive r
  have both := real_vertex_coordinates J S U x hS
  have real := both.andE₁
  have imag := both.andE₂
  have Ls : Γ ⊢[PRAAx] lt (L*D+S*realNegative r) (S*realPositive J r) :=
    lt_congr (.eqRefl _) real.eqSymm (lt_add_right _ (Order.mul_lt_mul_right hD hL))
  have Rs : Γ ⊢[PRAAx] lt (realPositive J r) (two*D+realNegative r) :=
    Order.lt_of_mul_lt_mul_left (c := S)
      (lt_congr real.eqSymm (by ipra_ring) (lt_add_right _ (Order.mul_lt_mul_right hD hR)))
  have py := positive_product U D hU hD
  have lo : Γ ⊢[PRAAx] lt (S*imagNegative r) (U*D+S*imagPositive r) :=
    lt_congr (zero_add _ ) (.eqRefl _) (lt_add_right (S*imagPositive r) py) |> fun h => lt_congr imag (.eqRefl _) h
  have hi : Γ ⊢[PRAAx] lt (S*imagPositive r) (U*D+S*imagNegative r) :=
    lt_congr ((zero_add _).eqTrans imag.eqSymm) (.eqRefl _) (lt_add_right (S*imagNegative r) py)
  exact .andI Ls (.andI Rs (.andI lo hi))

/-- Denominator of the affine chart w = 2+(z−2)/(M+2). -/
def closingScale (M : PTm n) : PTm n := M+two

/-- Real chart coordinates of z = 0 and z = -1, at denominator M+2. -/
def poleNumerator (M : PTm n) (atZero : Bool) : PTm n :=
  closingScale M+(if atZero then M else pred M)

/-- The z-coordinates 0 and -1 map to these exact grid numerators
under the same affine translation of the right edge. -/
theorem pole_affine_coordinates (M : PTm n) (atZero : Bool) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] poleNumerator M atZero+(if atZero then two else num 3) ≐ two*closingScale M := by
  cases atZero
  · change Γ ⊢[PRAAx] (M+two)+pred M+num 3 ≐ two*(M+two)
    have m := natEq (Common.pos_of_two_le hM)
    apply deriveNat
    ipra_simps
    linear_combination -m
  · change Γ ⊢[PRAAx] (M+two)+M+two ≐ two*(M+two)
    ipra_ring

/-- The two actual centered pole codes on the left-closing rectangle. -/
def closingPole (J M U : PTm n) (atZero : Bool) : PTm n :=
  centered J (poleNumerator M atZero) (closingScale M) U U

/-- Base numerator inequalities for both left-closing chart poles. -/
theorem left_closing_pole_indices (M : PTm n) (atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] lt (closingScale M) (poleNumerator M atZero) ⋏
      lt (poleNumerator M atZero) (two*closingScale M) := by
  let S := closingScale M
  have ms := le_trans Common.one_le_two hM
  have mPos : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_two_le hM
  have pPos : Γ ⊢[PRAAx] le one (pred M) := Order.le_of_lt_succ (le_congr (.eqRefl two) mPos hM)
  have mS : Γ ⊢[PRAAx] lt M S := le_congr (.eqRefl _) (by unfold S closingScale; ipra_ring) (le_succ_self (succ M))
  have pS : Γ ⊢[PRAAx] lt (pred M) S := le_trans (le_congr (.eqRefl _) mPos.eqSymm (le_refl (succ (pred M))))
    (le_add_right M two)
  cases atZero
  · exact .andI (lt_congr (zero_add S) (add_comm (pred M) S) (lt_add_right S pPos))
      (lt_congr (add_comm (pred M) S) (by ipra_ring) (lt_add_right S pS))
  · exact .andI (lt_congr (zero_add S) (add_comm M S) (lt_add_right S ms))
      (lt_congr (add_comm M S) (by ipra_ring) (lt_add_right S mS))

theorem left_closing_pole_strict (J M U : PTm n) (atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hU : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] strictInterior J (closingScale M) (closingScale M) U (closingPole J M U atZero) := by
  let S := closingScale M
  have hs : Γ ⊢[PRAAx] le one S := le_trans (le_trans Common.one_le_two hM) (le_add_right M two)
  have idx := left_closing_pole_indices M atZero hM
  exact strict_interior_real_vertex J S S U (poleNumerator M atZero) hs hU idx.andE₁ idx.andE₂

/-- Both poles lie left of the right-closing rectangle after
w = 2+(z−M)/M, whose Perron edge has grid numerator M+2. -/
def rightClosingPole (J M U : PTm n) (atZero : Bool) : PTm n :=
  centered J (if atZero then M else pred M) M U U

theorem right_closing_width (M : PTm n) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] le (M+two) (two*M) :=
  le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left M hM)

/-- A real point strictly left of the left edge fails the original
crossing bit after normalization of its rational code. -/
theorem exterior_left_real_vertex (J S L U x : PTm n)
    (hs : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] lt x L) :
    Γ ⊢[PRAAx] crossingBit J S L U (centered J x S U U) ≐ zero := by
  let r := centered J x S U U
  let D := rawDen r
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive r
  have coords : Γ ⊢[PRAAx] S*realPositive J r ≐ x*D+S*realNegative r :=
    (real_vertex_coordinates J S U x hs).andE₁
  have gap : Γ ⊢[PRAAx] lt (S*realPositive J r) (L*D+S*realNegative r) :=
    lt_congr coords.eqSymm (.eqRefl _) (lt_add_right _ (Order.mul_lt_mul_right hD hx))
  refine .orE (crossing_bit_cases J S L U r) Prf.hyp0 ?_
  have hit := Prf.impE (crossing_bit_iff (Γ := Γ) J S L U r).andE₁.wk Prf.hyp0
  exact not_succ_le_self _ _ (le_trans gap.wk hit.andE₁)

/-- Both right-closing pole numerators lie to the left of M+2. -/
theorem right_closing_pole_index (M : PTm n) (atZero : Bool) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] lt (if atZero then M else pred M) (M+two) := by
  let x := if atZero then M else pred M
  have hx : Γ ⊢[PRAAx] le x M := by
    cases atZero
    · exact le_of_lt (Common.pred_lt (Common.pos_of_two_le hM))
    · exact le_refl M
  exact le_trans (Order.succ_le_succ hx) (le_congr (.eqRefl _) (by ipra_ring) (le_succ_self (succ M)))

theorem right_closing_pole_excluded (J M U : PTm n) (atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] crossingBit J M (M+two) U (rightClosingPole J M U atZero) ≐ zero :=
  exterior_left_real_vertex J M (M+two) U (if atZero then M else pred M)
    (le_trans Common.one_le_two hM) (right_closing_pole_index M atZero hM)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronWindingGeometry
