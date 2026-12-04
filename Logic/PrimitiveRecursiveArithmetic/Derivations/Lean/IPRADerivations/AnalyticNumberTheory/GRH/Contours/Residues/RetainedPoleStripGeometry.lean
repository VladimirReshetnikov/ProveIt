import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRotatedPolePrimitive
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootTrim

/-! # Signed box geometry for the exterior strips on the original mesh -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPoleStripGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawDen raw_den_positive)
open RetainedInteriorRootSquare (strictInterior centerX centerY center_bounds
  realPositive realNegative imagPositive imagNegative)
open RetainedInteriorRootTrim (squareLower squareUpper lower_plus_radius)
open RetainedPoleMeshTranslation (Rotation imagPart rotatedX rotatedY
  rotatedReal rotatedImag)
open RetainedRotatedPolePrimitive (imageGuard)
open RetainedRectangleRootSelection (crossingBit crossing_bit_iff)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap (J S U r : PTm n) : PTm n :=
  ((two*(S*rawDen r)+S*realNegative r)+S*realPositive J r)+
    ((two*(U*rawDen r)+S*imagNegative r)+(U*rawDen r+S*imagPositive r))

private theorem radius_scale {K S H : PTm n}
    (hS : Γ ⊢[PRAAx] le one S) : Γ ⊢[PRAAx] le (K*H) (H*(K*S)) :=
  le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (K*H) hS)

private theorem part_caps (J S U r K x j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le x (two*(K*(S*rawDen r))))
    (hj : Γ ⊢[PRAAx] le j (two*(K*(U*rawDen r)))) :
    let H := cap J S U r
    let D := H*((K*S)*rawDen r)
    let X := RetainedPoleMeshTranslation.realPart J (K*S) r x
    let Y := imagPart (K*S) (K*(U*rawDen r)) r j
    Γ ⊢[PRAAx] le X.pos D ⋏ (le X.neg D ⋏ (le Y.pos D ⋏ le Y.neg D)) := by
  let d := rawDen r
  let A := two*(S*d)+S*realNegative r
  let B := S*realPositive J r
  let C := two*(U*d)+S*imagNegative r
  let E := U*d+S*imagPositive r
  let H := (A+B)+(C+E)
  have bound : Γ ⊢[PRAAx] le (K*H) (H*((K*S)*d)) :=
    le_congr (.eqRefl _) (by ipra_ring) (radius_scale (K:=K) (H:=H)
      (positive_product _ _ hS (raw_den_positive r)))
  have xcap : Γ ⊢[PRAAx] le (x+(K*S)*realNegative r) (K*A) := by
    apply le_congr (.eqRefl _) (show Γ ⊢[PRAAx] two*(K*(S*d))+(K*S)*realNegative r ≐ K*A by dsimp [A]; ipra_ring)
    exact add_le_add_right _ hx
  have ycap : Γ ⊢[PRAAx] le (j+(K*S)*imagNegative r) (K*C) := by
    apply le_congr (.eqRefl _) (show Γ ⊢[PRAAx] two*(K*(U*d))+(K*S)*imagNegative r ≐ K*C by dsimp [C]; ipra_ring)
    exact add_le_add_right _ hj
  have extend {a : PTm n} (h : Γ ⊢[PRAAx] le a H) :
      Γ ⊢[PRAAx] le (K*a) (H*((K*S)*d)) := le_trans (mul_le_mul_left K h) bound
  exact .andI (le_trans xcap (extend (le_trans (le_add_right A B) (le_add_right _ _))))
    (.andI (le_congr (by dsimp [B,RetainedPoleMeshTranslation.realPart]; ipra_ring) (.eqRefl _)
      (extend (le_trans (le_add_left B A) (le_add_right _ _))))
      (.andI (le_trans ycap (extend (le_trans (le_add_right C E) (le_add_left _ _))))
        (le_congr (by dsimp [E,imagPart]; ipra_ring) (.eqRefl _)
          (extend (le_trans (le_add_left E C) (le_add_left _ _))))))

/-- A gap of one coarse mesh interval suffices at every refinement factor.
The shared geometric cutoff may use any upper bounds on the local cap and
the coarse denominator. -/
theorem image_guard_of_gap (o : Rotation) (H Q J S U r K x j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le (cap J S U r) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
    (hx : Γ ⊢[PRAAx] le x (two*(K*(S*rawDen r))))
    (hj : Γ ⊢[PRAAx] le j (two*(K*(U*rawDen r))))
    (gap : let X := rotatedX o J (K*S) (K*(U*rawDen r)) r x j
      Γ ⊢[PRAAx] le (X.neg+K) X.pos) :
    Γ ⊢[PRAAx] imageGuard o H Q J (K*S) (K*(U*rawDen r)) r x j := by
  let t := K*S
  let u := K*(U*rawDen r)
  let D := t*rawDen r
  let X := rotatedX o J t u r x j
  let Y := rotatedY o J t u r x j
  have parts := part_caps J S U r K x j hS hx hj
  have parts' : Γ ⊢[PRAAx] le X.pos (H*D) ⋏ (le Y.pos (H*D) ⋏ le Y.neg (H*D)) := by
    have grow {a : PTm n} (h : Γ ⊢[PRAAx] le a (cap J S U r*D)) :
        Γ ⊢[PRAAx] le a (H*D) := le_trans h (mul_le_mul_right D hH)
    cases o
    · exact .andI (grow parts.andE₁) (.andI (grow parts.andE₂.andE₂.andE₁) (grow parts.andE₂.andE₂.andE₂))
    · exact .andI (grow parts.andE₂.andE₁) (.andI (grow parts.andE₂.andE₂.andE₂) (grow parts.andE₂.andE₂.andE₁))
    · exact .andI (grow parts.andE₂.andE₂.andE₁) (.andI (grow parts.andE₂.andE₁) (grow parts.andE₁))
    · exact .andI (grow parts.andE₂.andE₂.andE₂) (.andI (grow parts.andE₁) (grow parts.andE₂.andE₁))
  have p : Γ ⊢[PRAAx] le X.neg X.pos := le_trans (le_add_right _ _) gap
  have base := eq_add_of_le p
  have ge : Γ ⊢[PRAAx] le K (monus X.pos X.neg) :=
    le_of_add_le_add_right (c:=X.neg) (le_congr (add_comm _ _) (base.eqTrans (add_comm _ _)) gap)
  have prod : Γ ⊢[PRAAx] le D (Q*monus X.pos X.neg) :=
    le_trans (le_congr (by dsimp [D,t]; ipra_ring) (mul_comm _ _) (mul_le_mul_left K hQ))
      (mul_le_mul_left Q ge)
  exact .andI p (.andI (le_trans (Common.monus_le_self _ _) parts'.andE₁)
    (.andI (ad_le_of
      (le_trans parts'.andE₂.andE₂ (le_add_left _ _))
      (le_trans parts'.andE₂.andE₁ (le_add_left _ _))) prod))

private theorem below_center {p b a K x : PTm n}
    (rep : Γ ⊢[PRAAx] p ≐ b+a)
    (ha : Γ ⊢[PRAAx] le one a)
    (hx : Γ ⊢[PRAAx] le x (squareLower K a)) :
    Γ ⊢[PRAAx] le ((x+K*b)+K) (K*p) := by
  have near : Γ ⊢[PRAAx] le (x+K) (K*a) :=
    le_congr (.eqRefl _) (lower_plus_radius K a ha) (add_le_add_right K hx)
  have e : Γ ⊢[PRAAx] K*b+K*a ≐ K*p :=
    (by ipra_ring : Γ ⊢[PRAAx] K*b+K*a ≐ K*(b+a)).eqTrans (congrMul (.eqRefl _) rep.eqSymm)
  exact le_congr (by ipra_ring) e (add_le_add_left (K*b) near)

private theorem above_center {p b a K x : PTm n}
    (rep : Γ ⊢[PRAAx] p ≐ b+a)
    (hx : Γ ⊢[PRAAx] le (squareUpper K a) x) :
    Γ ⊢[PRAAx] le (K*p+K) (x+K*b) := by
  have e : Γ ⊢[PRAAx] squareUpper K a+K*b ≐ K*p+K := by
    unfold squareUpper
    have aux := congrMul (.eqRefl K) rep
    ipra_lc -(natEq aux)
  exact le_congr e (.eqRefl _) (add_le_add_right (K*b) hx)

private theorem center_x_rep (J S L U r : PTm n)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    Γ ⊢[PRAAx] S*realPositive J r ≐ S*realNegative r+centerX J S r :=
  eq_add_of_le (le_trans (le_add_left _ (L*rawDen r)) (le_of_lt hi.andE₁))

private theorem center_y_rep (J S L U r : PTm n)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    Γ ⊢[PRAAx] U*rawDen r+S*imagPositive r ≐ S*imagNegative r+centerY S U r :=
  eq_add_of_le (le_of_lt hi.andE₂.andE₂.andE₁)

theorem left_strip_gap (J S L U r K x j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hx : Γ ⊢[PRAAx] le x (squareLower K (centerX J S r))) :
    let X := rotatedX .halfTurn J (K*S) (K*(U*rawDen r)) r x j
    Γ ⊢[PRAAx] le (X.neg+K) X.pos :=
  le_congr (by dsimp [rotatedX,rotatedReal,RetainedPoleMeshTranslation.realPart]; ipra_ring) (by dsimp [rotatedX,rotatedReal,RetainedPoleMeshTranslation.realPart]; ipra_ring)
    (below_center (center_x_rep J S L U r hi)
      (le_trans (Common.one_le_succ (L*rawDen r)) (center_bounds J S L U r hS hi).andE₁) hx)

theorem right_strip_gap (J S L U r K x j : PTm n)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hx : Γ ⊢[PRAAx] le (squareUpper K (centerX J S r)) x) :
    let X := rotatedX .identity J (K*S) (K*(U*rawDen r)) r x j
    Γ ⊢[PRAAx] le (X.neg+K) X.pos :=
  le_congr (by dsimp [rotatedX,rotatedReal,RetainedPoleMeshTranslation.realPart]; ipra_ring) (by dsimp [rotatedX,rotatedReal,RetainedPoleMeshTranslation.realPart]; ipra_ring)
    (above_center (center_x_rep J S L U r hi) hx)

theorem bottom_strip_gap (J S L U r K x j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hj : Γ ⊢[PRAAx] le j (squareLower K (centerY S U r))) :
    let X := rotatedX .counterclockwise J (K*S) (K*(U*rawDen r)) r x j
    Γ ⊢[PRAAx] le (X.neg+K) X.pos :=
  le_congr (by dsimp [rotatedX,rotatedReal,imagPart]; ipra_ring) (by dsimp [rotatedX,rotatedReal,imagPart]; ipra_ring)
    (below_center (center_y_rep J S L U r hi)
      (le_trans (Common.one_le_succ zero) (center_bounds J S L U r hS hi).andE₂.andE₂.andE₁) hj)

theorem top_strip_gap (J S L U r K x j : PTm n)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hj : Γ ⊢[PRAAx] le (squareUpper K (centerY S U r)) j) :
    let X := rotatedX .clockwise J (K*S) (K*(U*rawDen r)) r x j
    Γ ⊢[PRAAx] le (X.neg+K) X.pos :=
  le_congr (by dsimp [rotatedX,rotatedReal,imagPart]; ipra_ring) (by dsimp [rotatedX,rotatedReal,imagPart]; ipra_ring)
    (above_center (center_y_rep J S L U r hi) hj)

/-- The four ways an occurrence can lie strictly outside the closed
selected rectangle. -/
def exteriorSide (J S L U r : PTm n) : Fm PTm n :=
  lt (S*realPositive J r) (L*rawDen r+S*realNegative r) ⋎
    (lt (two*rawDen r+realNegative r) (realPositive J r) ⋎
      (lt (U*rawDen r+S*imagPositive r) (S*imagNegative r) ⋎
        lt (U*rawDen r+S*imagNegative r) (S*imagPositive r)))

/-- Missing the literal closed crossing mask is a strict separation on
at least one side, even if the coordinate along that side is on a boundary. -/
theorem exterior_of_mask (J S L U r : PTm n)
    (h : Γ ⊢[PRAAx] crossingBit J S L U r ≐ zero) :
    Γ ⊢[PRAAx] exteriorSide J S L U r := by
  let A := S*realPositive J r
  let a := L*rawDen r+S*realNegative r
  let B := two*rawDen r+realNegative r
  let b := realPositive J r
  let C := U*rawDen r+S*imagPositive r
  let c := S*imagNegative r
  let E := U*rawDen r+S*imagNegative r
  let e := S*imagPositive r
  refine .orE (lt_or_le A a) (.orI₁ .hyp0) ?_
  have h₁ : le a A :: Γ ⊢[PRAAx] le a A := .hyp0
  refine .orE (lt_or_le B b) (.orI₂ (.orI₁ .hyp0)) ?_
  have h₂ : le b B :: le a A :: Γ ⊢[PRAAx] le b B := .hyp0
  refine .orE (lt_or_le C c) (.orI₂ (.orI₂ (.orI₁ .hyp0))) ?_
  have h₃ : le c C :: le b B :: le a A :: Γ ⊢[PRAAx] le c C := .hyp0
  refine .orE (lt_or_le E e) (.orI₂ (.orI₂ (.orI₂ .hyp0))) ?_
  have hit := Prf.impE (crossing_bit_iff (Γ := Γ) J S L U r).andE₂.wk.wk.wk.wk
    (.andI h₁.wk.wk.wk (.andI h₂.wk.wk (.andI h₃.wk .hyp0)))
  exact .botE _ (Foundations.BoundedReflection.one_ne_zero _ (hit.eqSymm.eqTrans h.wk.wk.wk.wk))

private theorem coarse_gap {K a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] le (K*a+K) (K*b) :=
  le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left K h)

theorem exterior_left_gap (J S L U r K x j : PTm n)
    (h : Γ ⊢[PRAAx] lt (S*realPositive J r) (L*rawDen r+S*realNegative r))
    (hx : Γ ⊢[PRAAx] le (K*(L*rawDen r)) x) :
    let X := rotatedX .identity J (K*S) (K*(U*rawDen r)) r x j
    Γ ⊢[PRAAx] le (X.neg+K) X.pos := by
  have e : Γ ⊢[PRAAx] le (K*(L*rawDen r+S*realNegative r)) (x+(K*S)*realNegative r) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right _ hx)
  exact le_congr (by dsimp [rotatedX,rotatedReal,RetainedPoleMeshTranslation.realPart]; ipra_ring) (.eqRefl _)
    (le_trans (coarse_gap h) e)

theorem exterior_right_gap (J S U r K x j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] lt (two*rawDen r+realNegative r) (realPositive J r))
    (hx : Γ ⊢[PRAAx] le x (two*(K*(S*rawDen r)))) :
    let X := rotatedX .halfTurn J (K*S) (K*(U*rawDen r)) r x j
    Γ ⊢[PRAAx] le (X.neg+K) X.pos := by
  have e : Γ ⊢[PRAAx] le ((x+(K*S)*realNegative r)+K)
      (K*(S*(two*rawDen r+realNegative r))+K) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right K (add_le_add_right _ hx))
  exact le_congr (.eqRefl _) (by dsimp [rotatedX,rotatedReal,RetainedPoleMeshTranslation.realPart]; ipra_ring)
    (le_trans e (coarse_gap (Order.mul_lt_mul_left hS h)))

theorem exterior_bottom_gap (J S U r K x j : PTm n)
    (h : Γ ⊢[PRAAx] lt (U*rawDen r+S*imagPositive r) (S*imagNegative r)) :
    let X := rotatedX .clockwise J (K*S) (K*(U*rawDen r)) r x j
    Γ ⊢[PRAAx] le (X.neg+K) X.pos := by
  have e : Γ ⊢[PRAAx] le (K*(S*imagNegative r)) (j+(K*S)*imagNegative r) :=
    le_congr (mul_assoc K S _) (.eqRefl _) (le_add_left _ _)
  exact le_congr (by dsimp [rotatedX,rotatedReal,imagPart]; ipra_ring) (.eqRefl _)
    (le_trans (coarse_gap h) e)

theorem exterior_top_gap (J S U r K x j : PTm n)
    (h : Γ ⊢[PRAAx] lt (U*rawDen r+S*imagNegative r) (S*imagPositive r))
    (hj : Γ ⊢[PRAAx] le j (two*(K*(U*rawDen r)))) :
    let X := rotatedX .counterclockwise J (K*S) (K*(U*rawDen r)) r x j
    Γ ⊢[PRAAx] le (X.neg+K) X.pos := by
  have h₀ := add_le_add_right (U*rawDen r) h
  have hh : Γ ⊢[PRAAx] lt (two*(U*rawDen r)+S*imagNegative r) (U*rawDen r+S*imagPositive r) :=
    le_congr (by ipra_ring) (by ipra_ring) h₀
  have e : Γ ⊢[PRAAx] le ((j+(K*S)*imagNegative r)+K)
      (K*(two*(U*rawDen r)+S*imagNegative r)+K) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right K (add_le_add_right _ hj))
  exact le_congr (.eqRefl _) (by dsimp [rotatedX,rotatedReal,imagPart]; ipra_ring)
    (le_trans e (coarse_gap hh))


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPoleStripGeometry
