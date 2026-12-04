import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootSquare

/-! # Exact translation and quarter rotations on a denominator-aligned mesh -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPoleMeshTranslation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale oneCode normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_sub im_sub re_scale im_scale re_mul im_mul)
open GaussianRationalHorner (ofGaussian ofGaussian_represents ofGaussian_canonical qmul qmul_represents
  qmul_canonical canonical_unique represents_congr positive_product)
open GaussianRationalMetric (qsub qnegative qsub_represents qsub_canonical bounded bounded_of_same_denominator distanceBounded)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr rescale_to qone_canonical)
open GaussianRationalReciprocal (qone reciprocal qone_represents_scaled reciprocal_canonical bound_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left_one)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower reciprocal_identity_of_lower)
open RetainedHorizontalContourGeometry (centered point)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realPart (J t r x : PTm n) : ZT n :=
  ⟨x+t*realNegative r,t*realPositive J r⟩

def imagPart (t U r j : PTm n) : ZT n :=
  ⟨j+t*imagNegative r,U+t*imagPositive r⟩

/-- The exact signed translated numerator on a mesh with denominator
t*rawDen r. Both signed parts are retained even for exterior roots. -/
def translatedNumerator (J t U r x j : PTm n) : PTm n :=
  code (realPart J t r x) (imagPart t U r j)

theorem query_difference (J t U r x j : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    let S := t*rawDen r
    Γ ⊢[PRAAx] qsub (centered J x S j U) r ≐ ofGaussian (translatedNumerator J t U r x j) S := by
  let D := rawDen r
  let S := t*D
  let A := code (⟨x,S*anchor J⟩ : ZT n) (⟨j,U⟩ : ZT n)
  let B := scale t (rawGaussian r)
  let C := translatedNumerator J t U r x j
  have hS := positive_product _ _ ht (raw_den_positive r)
  have hr := rescale_to r (rawGaussian r) D t S (raw_represents (Γ := Γ) r) (mul_comm _ _)
  have sub := qsub_represents (centered J x S j U) r A B S hS (ofGaussian_represents A S hS) hr
  have e : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub A B) C := by
    apply equal_of_values
    · rw [re_sub,re_scale]
      dsimp only [A,B,C,translatedNumerator,realPart]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ,realPositive,realNegative,S,D]
      ipra_simps
      ring
    · rw [im_sub,im_scale]
      dsimp only [A,B,C,translatedNumerator,imagPart]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ,imagPositive,imagNegative]
      ipra_simps
      ring
  exact canonical_unique _ _ C S (qsub_canonical _ _) (ofGaussian_canonical _ _ hS) hS
    (represents_congr (.eqRefl _) e (.eqRefl _) sub) (ofGaussian_represents C S hS)

inductive Rotation where
  | identity
  | halfTurn
  | clockwise
  | counterclockwise

def unitCode : Rotation → PTm n
  | .identity => oneCode
  | .halfTurn => code (⟨zero,one⟩ : ZT n) (ZT.ofNat zero)
  | .clockwise => code (ZT.ofNat zero) (⟨zero,one⟩ : ZT n)
  | .counterclockwise => code (ZT.ofNat zero) (ZT.ofNat one)

def multiplier (o : Rotation) : PTm n := ofGaussian (unitCode o) one

def rotatedReal : Rotation → ZT n → ZT n → ZT n
  | .identity, X, _ => X
  | .halfTurn, X, _ => ⟨X.neg,X.pos⟩
  | .clockwise, _, Y => Y
  | .counterclockwise, _, Y => ⟨Y.neg,Y.pos⟩

def rotatedImag : Rotation → ZT n → ZT n → ZT n
  | .identity, _, Y => Y
  | .halfTurn, _, Y => ⟨Y.neg,Y.pos⟩
  | .clockwise, X, _ => ⟨X.neg,X.pos⟩
  | .counterclockwise, X, _ => X

def rotatedX (o : Rotation) (J t U r x j : PTm n) : ZT n :=
  rotatedReal o (realPart J t r x) (imagPart t U r j)

def rotatedY (o : Rotation) (J t U r x j : PTm n) : ZT n :=
  rotatedImag o (realPart J t r x) (imagPart t U r j)

def positivePoint (o : Rotation) (J t U r x j : PTm n) : PTm n :=
  let X := rotatedX o J t U r x j
  let Y := rotatedY o J t U r x j
  point (monus X.pos X.neg) (t*rawDen r) Y.pos Y.neg

private theorem rotated_code (o : Rotation) (X Y : ZT n) :
    Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul (unitCode o) (code X Y))
      (code (rotatedReal o X Y) (rotatedImag o X Y)) := by
  cases o <;> apply equal_of_values <;> simp only [re_mul,im_mul] <;>
    simp only [unitCode,rotatedReal,rotatedImag,oneCode,eval_re_code,eval_im_code] <;>
    simp only [ZT.toZ,ZT.ofNat] <;> ipra_simps <;> ring

theorem rotated_point (o : Rotation) (J t U r x j : PTm n)
    (ht : Γ ⊢[PRAAx] le one t)
    (hx : let X := rotatedX o J t U r x j; Γ ⊢[PRAAx] le X.neg X.pos) :
    let S := t*rawDen r
    Γ ⊢[PRAAx] qmul (multiplier o) (qsub (centered J x S j U) r) ≐ positivePoint o J t U r x j := by
  let S := t*rawDen r
  let A := translatedNumerator J t U r x j
  let X := rotatedX o J t U r x j
  let Y := rotatedY o J t U r x j
  let C := code X Y
  let P := code (ZT.ofNat (monus X.pos X.neg)) Y
  have hS := positive_product _ _ ht (raw_den_positive r)
  have p := qmul_represents (multiplier o) (ofGaussian A S) (unitCode o) A one S (le_refl one) hS
    (ofGaussian_represents _ _ (le_refl one)) (ofGaussian_represents _ _ hS)
  have norm : Γ ⊢[PRAAx] equal C P := by
    apply equal_of_values
    · dsimp only [C,P]
      rw [eval_re_code,eval_re_code,ZT.toZ_ofNat]
      have e := natEq (eq_add_of_le hx)
      simp only [ZT.toZ]
      ipra_simps
      linear_combination e
    · simp only [C,P,eval_im_code]
  have ce := GaussianRootAlgebra.equal_trans (rotated_code (Γ := Γ) o (realPart J t r x) (imagPart t U r j)) norm
  exact (qmul_congr (.eqRefl _) (query_difference J t U r x j ht)).eqTrans
    (canonical_unique _ _ P S (qmul_canonical _ _) (ofGaussian_canonical _ _ hS) hS
      (represents_congr (.eqRefl _) ce (one_mul S) p) (ofGaussian_represents P S hS))

theorem unit_norm (o : Rotation) : Γ ⊢[PRAAx] normSq (unitCode o) ≐ one*one := by
  apply deriveNat
  cases o <;> simp only [unitCode,oneCode,normSq_code,ZT.toZ,ZT.ofNat] <;>
    (ipra_simps; ring)

theorem multiplier_unit (o : Rotation) : Γ ⊢[PRAAx] bounded (multiplier o) one one :=
  bounded_of_same_denominator (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (le_congr (unit_norm o).eqSymm (.eqRefl _) (le_refl _))

theorem multiplier_lower (o : Rotation) : Γ ⊢[PRAAx] lower (multiplier o) one one :=
  lower_from_representation _ _ one one one (le_refl one) (le_refl one)
    (ofGaussian_represents _ _ (le_refl one))
    (le_congr (.eqRefl _) (congrMul (.eqRefl _) (unit_norm o).eqSymm) (le_refl _))

def inverseRotation : Rotation → Rotation
  | .identity => .identity
  | .halfTurn => .halfTurn
  | .clockwise => .counterclockwise
  | .counterclockwise => .clockwise

theorem multiplier_inverse (o : Rotation) :
    Γ ⊢[PRAAx] qmul (multiplier (inverseRotation o)) (multiplier o) ≐ qone := by
  let A := unitCode (n := n) (inverseRotation o)
  let B := unitCode (n := n) o
  have e : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul A B) (scale one oneCode) := by
    cases o <;> apply equal_of_values <;>
      simp only [re_mul,im_mul,re_scale,im_scale] <;>
      simp only [A,B,inverseRotation,unitCode,oneCode,eval_re_code,eval_im_code] <;>
      simp only [ZT.toZ,ZT.ofNat] <;> (try ipra_simps; ring)
  have p := qmul_represents (Γ := Γ) (multiplier (inverseRotation o)) (multiplier o) A B one one
    (le_refl one) (le_refl one) (ofGaussian_represents A one (le_refl one)) (ofGaussian_represents B one (le_refl one))
  exact canonical_unique _ _ _ one (qmul_canonical _ _) qone_canonical (le_refl one)
    (represents_congr (.eqRefl _) e (one_mul one) p) (qone_represents_scaled one)

theorem rotated_delta (o : Rotation) (z Z r w W : PTm n)
    (ew : Γ ⊢[PRAAx] qmul (multiplier o) (qsub z r) ≐ w)
    (eW : Γ ⊢[PRAAx] qmul (multiplier o) (qsub Z r) ≐ W) :
    Γ ⊢[PRAAx] qsub W w ≐ qmul (multiplier o) (qsub Z z) :=
  (qsub_congr eW.eqSymm ew.eqSymm).eqTrans ((multiplication_difference (multiplier o) (qsub Z r) (qsub z r)).eqTrans
    (qmul_congr (.eqRefl _) (GaussianNameArithmetic.sum_difference_cancel_right Z z (qnegative r))))

theorem rotated_cell_distance (o : Rotation) (z Z r w W S : PTm n)
    (ew : Γ ⊢[PRAAx] qmul (multiplier o) (qsub z r) ≐ w)
    (eW : Γ ⊢[PRAAx] qmul (multiplier o) (qsub Z r) ≐ W)
    (hS : Γ ⊢[PRAAx] le one S) (h : Γ ⊢[PRAAx] distanceBounded Z z one S) :
    Γ ⊢[PRAAx] distanceBounded W w one S := by
  have p := GaussianRationalReciprocal.bounded_product_one_left hS (multiplier_unit (Γ := Γ) o) h
  exact bound_congr (rotated_delta o z Z r w W ew eW).eqSymm (one_mul _) (.eqRefl _) p

/-- Translation and any quarter rotation leave the differential
times the reciprocal pole unchanged, including its exact orientation. -/
theorem pole_step_rotation (o : Rotation) (z Z r w W Q : PTm n)
    (ew : Γ ⊢[PRAAx] qmul (multiplier o) (qsub z r) ≐ w)
    (eW : Γ ⊢[PRAAx] qmul (multiplier o) (qsub Z r) ≐ W)
    (hQ : Γ ⊢[PRAAx] le one Q) (hw : Γ ⊢[PRAAx] lower w one Q) :
    Γ ⊢[PRAAx] qmul (qsub Z z) (reciprocal (qsub z r)) ≐ qmul (qsub W w) (reciprocal w) := by
  let u : PTm n := multiplier o
  let v : PTm n := multiplier (inverseRotation o)
  let δ := qsub Z z
  let a := qsub z r
  let b := reciprocal w
  let c := reciprocal a
  have back : Γ ⊢[PRAAx] qmul v w ≐ a :=
    (qmul_congr (.eqRefl _) ew.eqSymm).eqTrans
      ((qmul_associative v u a).eqSymm.eqTrans
        ((qmul_congr (multiplier_inverse o) (.eqRefl a)).eqTrans
          ((qmul_commutative qone a).eqTrans (qmul_one_right a (qsub_canonical _ _)))))
  have ha : Γ ⊢[PRAAx] lower a one Q :=
    lower_congr back (one_mul one) (one_mul Q)
      (product_lower v w one one one Q (le_refl one) hQ (multiplier_lower (inverseRotation o)) hw)
  have hb := reciprocal_identity_of_lower w one Q (le_refl one) hQ hw
  have hc := reciprocal_identity_of_lower a one Q (le_refl one) hQ ha
  have k : Γ ⊢[PRAAx] qmul a (qmul u b) ≐ qone :=
    (qmul_associative a u b).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative a u).eqTrans ew) (.eqRefl _)).eqTrans hb)
  have inv : Γ ⊢[PRAAx] qmul u b ≐ c :=
    ((qmul_associative c a (qmul u b)).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative c a).eqTrans hc) (.eqRefl _)).eqTrans
        ((qmul_commutative qone (qmul u b)).eqTrans (qmul_one_right _ (qmul_canonical _ _))))).eqSymm.eqTrans
      ((qmul_congr (.eqRefl c) k).eqTrans (qmul_one_right _ (reciprocal_canonical a)))
  exact (qmul_congr (.eqRefl δ) inv.eqSymm).eqTrans
    ((qmul_associative δ u b).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative δ u) (.eqRefl _)).eqTrans
        (qmul_congr (rotated_delta o z Z r w W ew eW).eqSymm (.eqRefl _))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPoleMeshTranslation
