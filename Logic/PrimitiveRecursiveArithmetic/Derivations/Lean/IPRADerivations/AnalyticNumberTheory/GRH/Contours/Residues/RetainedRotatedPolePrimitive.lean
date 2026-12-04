import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedHalfPlanePoleDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRationalPolePrimitive
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPoleMeshTranslation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPoleRectangleGeometry

/-! # A finite pole primitive on any one-sided translated rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRotatedPolePrimitive

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalL1 (rawDen subst_rawDen raw_den_positive)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalFiniteGeometric (geometricSum)
open RetainedHorizontalContourGeometry (point centered subst_centered)
open RetainedHalfPlanePoleDisk (scaleDenominator contractionNumerator contractionDenominator
  scale_positive contraction_den_positive contraction_num_positive chart_value chart_contracts pole_error)
open RetainedRationalPolePrimitive (primitiveValue derivativeSample cellErrorNumerator cellErrorDenominator primitive_cell_error)
open RetainedPoleMeshTranslation (Rotation multiplier rotatedX rotatedY positivePoint rotated_point
  rotated_cell_distance pole_step_rotation)
open RetainedExteriorPoleRectangleGeometry (physical_query horizontal_displacement vertical_displacement
  horizontal_distance vertical_distance)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pointGuard (H Q S x a b : PTm n) : Fm PTm n :=
  le x (H*S) ⋏ (le (ad b a) (H*S) ⋏ le S (Q*x))

private theorem disk_is_unit (H Q x S a b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] pointGuard H Q S x a b) :
    Γ ⊢[PRAAx] bounded (RetainedRationalPolePrimitive.chart (scaleDenominator H Q) (point x S a b)) one one := by
  let T := contractionDenominator H Q
  let B := contractionNumerator H Q
  have hh : Γ ⊢[PRAAx] le one T := le_trans Common.one_le_two (contraction_den_positive H Q hQ)
  have q := chart_contracts H Q x S a b hQ hS h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂
  exact bound_congr (chart_value H Q x S a b hQ hS h.andE₁).eqSymm (.eqRefl one) (.eqRefl one)
    (GaussianCoefficientNameBounds.bounded_radius_mono _ B T one one hh (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (Common.monus_le_self T one)) q)

private theorem inverse_error (H Q N x S a b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] pointGuard H Q S x a b) :
    let B := contractionNumerator H Q
    Γ ⊢[PRAAx] distanceBounded (reciprocal (point x S a b))
      (derivativeSample (scaleDenominator H Q) N (point x S a b)) (Q*B) (B+N) := by
  have e : Γ ⊢[PRAAx] RetainedHalfPlanePoleDisk.chart H Q x S a b ≐
      RetainedRationalPolePrimitive.chart (scaleDenominator H Q) (point x S a b) :=
    (chart_value H Q x S a b hQ hS h.andE₁).eqSymm
  have eq : Γ ⊢[PRAAx] RetainedHalfPlanePoleDisk.derivativeSample H Q x S a b N ≐
      derivativeSample (scaleDenominator H Q) N (point x S a b) := by
    unfold RetainedHalfPlanePoleDisk.derivativeSample derivativeSample
    apply qmul_congr (.eqRefl _)
    ipra_congr (geometricSum (var 0) (var 1) : PTm 2)
      with [e,.eqRefl N] using [GaussianRationalFiniteGeometric.subst_geometricSum]
  exact distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _)
    (pole_error H Q x S a b N hQ hS h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂)

def cellA (H Q N S : PTm n) : PTm n :=
  cellErrorNumerator (scaleDenominator H Q) N S (Q*contractionNumerator H Q) (contractionNumerator H Q+N)
def cellD (H Q N S : PTm n) : PTm n :=
  cellErrorDenominator (scaleDenominator H Q) S (contractionNumerator H Q+N)

ipra_subst cellA
ipra_subst cellD

theorem cell_den_positive (H Q N S : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S) : Γ ⊢[PRAAx] le one (cellD H Q N S) :=
  RetainedRationalPolePrimitive.cell_error_denominator_positive _ _ _ (scale_positive H Q hQ) hS
    (le_trans (contraction_num_positive H Q hQ) (le_add_right _ _))

theorem half_plane_cell_error (H Q N x X S a b A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] pointGuard H Q S x a b) (h' : Γ ⊢[PRAAx] pointGuard H Q S X A B)
    (hd : Γ ⊢[PRAAx] distanceBounded (point X S A B) (point x S a b) one S) :
    let C := scaleDenominator H Q
    Γ ⊢[PRAAx] distanceBounded
      (qsub (primitiveValue C N (point X S A B)) (primitiveValue C N (point x S a b)))
      (qmul (qsub (point X S A B) (point x S a b)) (reciprocal (point x S a b)))
      (cellA H Q N S) (cellD H Q N S) :=
  primitive_cell_error _ N _ _ S _ _ (scale_positive H Q hQ) hS
    (le_trans (contraction_num_positive H Q hQ) (le_add_right _ _))
    (disk_is_unit H Q x S a b hQ hS h) (disk_is_unit H Q X S A B hQ hS h') hd
    (inverse_error H Q N x S a b hQ hS h)

def imageGuard (o : Rotation) (H Q J t U r x j : PTm n) : Fm PTm n :=
  let X := rotatedX o J t U r x j
  let Y := rotatedY o J t U r x j
  le X.neg X.pos ⋏ pointGuard H Q (t*rawDen r) (monus X.pos X.neg) Y.pos Y.neg

def rotatedSample (o : Rotation) (J t U r x j : PTm n) : PTm n :=
  qmul (multiplier o) (qsub (centered J x (t*rawDen r) j U) r)

def gridPrimitive (o : Rotation) (H Q N J t U r x j : PTm n) : PTm n :=
  primitiveValue (scaleDenominator H Q) N (rotatedSample o J t U r x j)

private theorem subst_multiplier {m : ℕ} (σ : Fin n → PTm m) (o : Rotation) :
    Syn.subst σ (multiplier o : PTm n) = multiplier o := by
  cases o <;> simp [multiplier,RetainedPoleMeshTranslation.unitCode,ComplexLogarithmRemainder.oneCode,
    ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,one]

ipra_subst rotatedSample [subst_multiplier]
ipra_subst gridPrimitive [RetainedRationalPolePrimitive.subst_primitiveValue]
ipra_subst pointGuard [ad]

@[simp] theorem subst_imageGuard {m : ℕ} (σ : Fin n → PTm m) (o : Rotation) (H Q J t U r x j : PTm n) :
    (imageGuard o H Q J t U r x j).subst σ =
      imageGuard o (Syn.subst σ H) (Syn.subst σ Q) (Syn.subst σ J) (Syn.subst σ t)
        (Syn.subst σ U) (Syn.subst σ r) (Syn.subst σ x) (Syn.subst σ j) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  cases o <;> simp [imageGuard,rotatedX,rotatedY,RetainedPoleMeshTranslation.rotatedReal,
    RetainedPoleMeshTranslation.rotatedImag,RetainedPoleMeshTranslation.realPart,RetainedPoleMeshTranslation.imagPart,
    RetainedInteriorRootSquare.realPositive,RetainedInteriorRootSquare.realNegative,
    RetainedInteriorRootSquare.imagPositive,RetainedInteriorRootSquare.imagNegative,
    pos,neg,ComplexLogarithmRemainder.subst_re,ComplexLogarithmRemainder.subst_im]

/-- One actual report-coordinate cell on any one-sided rotated strip.
The pole and differential retain their original unrotated codes. -/
theorem rotated_grid_cell (o : Rotation) (H Q N J t U r x X j k : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (hx : Γ ⊢[PRAAx] imageGuard o H Q J t U r x j)
    (hX : Γ ⊢[PRAAx] imageGuard o H Q J t U r X k)
    (hd : Γ ⊢[PRAAx] distanceBounded (centered J X (t*rawDen r) k U) (centered J x (t*rawDen r) j U) one (t*rawDen r)) :
    let S := t*rawDen r
    let z := centered J x S j U
    let Z := centered J X S k U
    Γ ⊢[PRAAx] distanceBounded
      (qsub (gridPrimitive o H Q N J t U r X k) (gridPrimitive o H Q N J t U r x j))
      (qmul (qsub Z z) (reciprocal (qsub z r))) (cellA H Q N S) (cellD H Q N S) := by
  let S := t*rawDen r
  let z := centered J x S j U
  let Z := centered J X S k U
  let w := positivePoint o J t U r x j
  let W := positivePoint o J t U r X k
  let C := scaleDenominator H Q
  have hS := positive_product _ _ ht (raw_den_positive r)
  have e := rotated_point (Γ := Γ) o J t U r x j ht hx.andE₁
  have E := rotated_point (Γ := Γ) o J t U r X k ht hX.andE₁
  have dist := rotated_cell_distance (Γ := Γ) o z Z r w W S e E hS hd
  have he := half_plane_cell_error (Γ := Γ) H Q N _ _ S _ _ _ _ hQ hS hx.andE₂ hX.andE₂ dist
  have realLower : Γ ⊢[PRAAx] lower w one Q := RetainedRealKernelPrecision.point_real_lower _ S _ _ one Q hS hQ
    (le_congr (one_mul _).eqSymm (.eqRefl _) hx.andE₂.andE₂.andE₂)
  have step := pole_step_rotation (Γ := Γ) o z Z r w W Q e E hQ realLower
  have apply_primitive {p q : PTm n} (eq : Γ ⊢[PRAAx] p ≐ q) :
      Γ ⊢[PRAAx] primitiveValue C N p ≐ primitiveValue C N q := by
    ipra_congr (primitiveValue (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl C,.eqRefl N,eq]
      using [RetainedRationalPolePrimitive.subst_primitiveValue]
  exact distance_congr (qsub_congr (apply_primitive E).eqSymm (apply_primitive e).eqSymm)
    step.eqSymm (.eqRefl _) (.eqRefl _) he

theorem centered_displacement (J x X S a b A B : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qsub (centered J X S A B) (centered J x S a b) ≐ qsub (point X S A B) (point x S a b) := by
  let q := naturalPoint (anchor J)
  exact (GaussianNameArithmetic.sum_difference_cancel_right (centered J X S A B) (centered J x S a b) q).eqSymm.eqTrans
    (qsub_congr (physical_query J X S A B hS) (physical_query J x S a b hS))

theorem horizontal_grid_step (J x S j U : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (centered J (succ x) S j U) (centered J x S j U) one S :=
  bound_congr (centered_displacement J x (succ x) S j U j U hS).eqSymm (.eqRefl _) (.eqRefl _)
    (horizontal_distance x S j U hS)

theorem vertical_grid_step (J x S j U : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (centered J x S (succ j) U) (centered J x S j U) one S :=
  bound_congr (centered_displacement J x x S j U (succ j) U hS).eqSymm (.eqRefl _) (.eqRefl _)
    (vertical_distance x S j U hS)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRotatedPolePrimitive
