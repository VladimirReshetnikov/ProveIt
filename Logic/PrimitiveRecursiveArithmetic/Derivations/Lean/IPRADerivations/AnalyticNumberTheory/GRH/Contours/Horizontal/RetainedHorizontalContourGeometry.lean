import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourRootSum

/-! # Exact rational geometry of the retained horizontal contour rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (code normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add)
open GaussianRationalHorner (ofGaussian represents qadd qmul ofGaussian_canonical ofGaussian_represents
  qadd_canonical qadd_represents canonical_unique represents_congr positive_product)
open GaussianRationalLowerBounds (lower lower_from_representation product_lower reciprocal_identity_of_lower)
open GaussianRationalReciprocal (reciprocal)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The physical point `x/S + i(tpos−tneg)/S` on either horizontal side. -/
def point (x S tpos tneg : PTm n) : PTm n :=
  ofGaussian (code (ZT.ofNat x) (⟨tpos,tneg⟩ : ZT n)) S

/-- The same point in the coordinate of the actual retained Taylor buffer. -/
def centered (J x S tpos tneg : PTm n) : PTm n :=
  ofGaussian (code (⟨x,S*anchor J⟩ : ZT n) (⟨tpos,tneg⟩ : ZT n)) S

/-- The kernel denominator in the original physical coordinate. -/
def kernelDenominator (h x S tpos tneg : PTm n) : PTm n :=
  qmul (qmul (point h one zero zero) (point x S tpos tneg)) (point (x+S) S tpos tneg)

ipra_subst point [ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]
ipra_subst centered [ComplexLogarithmRemainder.subst_code,ZT.subst]
ipra_subst kernelDenominator

private theorem horizontal_grid_of_im (J x S H j tpos tneg : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (him : ZT.toZ Γ (⟨tpos,tneg⟩ : ZT n) = ZT.toZ Γ (⟨j,S*H⟩ : ZT n)) :
    Γ ⊢[PRAAx] centered J x S tpos tneg ≐ centeredVertex J S H x j := by
  let A := code (⟨x,S*anchor J⟩ : ZT n) (⟨tpos,tneg⟩ : ZT n)
  let B := vertexNumerator J S H x j
  have he : Γ ⊢[PRAAx] GaussianRootAlgebra.equal B A := by
    apply equal_of_values
    · simp only [A,B,vertexNumerator,eval_re_code]
    · simp only [A,B,vertexNumerator,eval_im_code]
      exact him.symm
  exact canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hS)
    (GaussianRationalHorner.canonical_pair _ _
      (RationalNormalForm.normalize_well_formed _ _ hS)
      (RationalNormalForm.normalize_well_formed _ _ hS)) hS
    (ofGaussian_represents A S hS)
    (represents_congr (.eqRefl _) he (.eqRefl _) (centered_vertex_represents J S H x j hS))

/-- The upper horizontal query uses the original report row `S*H+U`. -/
theorem top_centered (J x S H U : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] centered J x S U zero ≐ centeredVertex J S H x (S*H+U) := by
  apply horizontal_grid_of_im _ _ _ _ _ _ _ hS
  simp only [ZT.toZ]
  ipra_simps
  ring

/-- The lower horizontal query uses the original report row `S*H−U`
when the selected height lies in the report box. -/
theorem bottom_centered (J x S H U : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] centered J x S zero U ≐ centeredVertex J S H x (monus (S*H) U) := by
  apply horizontal_grid_of_im _ _ _ _ _ _ _ hS
  have eq := natEq (eq_add_of_le hU)
  simp only [ZT.toZ]
  simp only [Q.mk_mul,Q.mk_add,map_mul,map_add] at eq
  ipra_simps
  linear_combination eq

/-- Both edge heights occur in the checked report mesh at the common
denominator. -/
theorem horizontal_rows_in_box (S H U : PTm n) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] le (S*H+U) (two*(S*H)) ⋏ le (monus (S*H) U) (two*(S*H)) :=
  .andI (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (S*H) hU))
    (le_trans (GaussianRationalMonicReconstruction.monus_le_left _ _)
      (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (S*H) (S*H))))

/-- Left-endpoint horizontal cells run from the selected left abscissa
to the original right side, which has numerator `2*S`. -/
def rowCount (S L : PTm n) : PTm n := monus (two*S) L

ipra_subst rowCount

theorem row_index_bounds (S L j : PTm n) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hj : Γ ⊢[PRAAx] lt j (rowCount S L)) :
    Γ ⊢[PRAAx] le L (L+j) ⋏ lt (L+j) (two*S) :=
  .andI (le_add_right _ _) (le_congr (add_succ L j) (eq_add_of_le hL).eqSymm (add_le_add_left L hj))

/-- The squared norm of the integer numerator of a physical contour point. -/
theorem point_norm_sq (x tpos tneg : PTm n) :
    Γ ⊢[PRAAx] normSq (code (ZT.ofNat x) (⟨tpos,tneg⟩ : ZT n)) ≐
      x*x+ad tpos tneg*ad tpos tneg := by
  have h := sq_nat (Γ := Γ) (⟨tpos,tneg⟩ : ZT n)
  rw [ZT.toZ_sq] at h
  apply deriveNat
  rw [normSq_code,h,ZT.toZ_ofNat]
  ipra_simps
  ring

/-- Any fraction bounded by the absolute imaginary coordinate is a lower
norm bound for the actual rational point. -/
theorem point_im_lower_of_le (x S tpos tneg A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hB : Γ ⊢[PRAAx] le one B)
    (height : Γ ⊢[PRAAx] le (A*S) (B*ad tpos tneg)) :
    Γ ⊢[PRAAx] lower (point x S tpos tneg) A B := by
  let G := code (ZT.ofNat x) (⟨tpos,tneg⟩ : ZT n)
  have hs : Γ ⊢[PRAAx] le (ad tpos tneg*ad tpos tneg) (normSq G) :=
    le_congr (.eqRefl _) (point_norm_sq x tpos tneg).eqSymm (le_add_left _ _)
  have sq : Γ ⊢[PRAAx] le ((A*S)*(A*S)) ((B*ad tpos tneg)*(B*ad tpos tneg)) :=
    Common.mul_le_mul height height
  exact lower_from_representation (point x S tpos tneg) G S A B hS hB (ofGaussian_represents _ _ hS)
    (le_congr (by ipra_ring) (.eqRefl _)
      (le_trans sq (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (B*B) hs))))

/-- The actual rational point is at least the absolute imaginary
coordinate away from zero. This proof works for both signs. -/
theorem point_im_lower (x S tpos tneg : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] lower (point x S tpos tneg) (ad tpos tneg) S :=
  point_im_lower_of_le x S tpos tneg (ad tpos tneg) S hS hS
    (le_congr (.eqRefl _) (mul_comm _ _) (le_refl _))

private theorem point_nat_lower (x : PTm n) : Γ ⊢[PRAAx] lower (point x one zero zero) x one := by
  let A := code (ZT.ofNat x) (⟨zero,zero⟩ : ZT n)
  have e : Γ ⊢[PRAAx] normSq A ≐ x*x := by
    apply deriveNat
    dsimp only [A]
    rw [normSq_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    ring
  exact lower_from_representation (point x one zero zero) A one x one (le_refl _) (le_refl _)
    (ofGaussian_represents _ _ (le_refl one)) (le_congr (by ipra_ring) (e.eqSymm.eqTrans (by ipra_ring)) (le_refl _))

private theorem kernel_denominator_lower_of_height (h x S tpos tneg A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hB : Γ ⊢[PRAAx] le one B)
    (height : Γ ⊢[PRAAx] le (A*S) (B*ad tpos tneg)) :
    Γ ⊢[PRAAx] lower (kernelDenominator h x S tpos tneg) (h*(A*A)) (B*B) := by
  have h₀ := point_nat_lower (Γ := Γ) h
  have h₁ := point_im_lower_of_le x S tpos tneg A B hS hB height
  have h₂ := point_im_lower_of_le (x+S) S tpos tneg A B hS hB height
  have pair := product_lower _ _ _ _ _ _ (le_refl one) hB h₀ h₁
  have full := product_lower _ _ _ _ _ _ (positive_product _ _ (le_refl one) hB) hB pair h₂
  exact GaussianRationalLowerBounds.lower_congr (.eqRefl (kernelDenominator h x S tpos tneg))
    (by ipra_ring) (by ipra_ring) full

/-- The actual denominator has norm at least `h*(|tpos−tneg|/S)^2`. -/
theorem kernel_denominator_lower (h x S tpos tneg : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] lower (kernelDenominator h x S tpos tneg)
      (h*(ad tpos tneg*ad tpos tneg)) (S*S) :=
  kernel_denominator_lower_of_height h x S tpos tneg (ad tpos tneg) S hS hS
    (le_congr (.eqRefl _) (mul_comm _ _) (le_refl _))

/-- A lower bound on the absolute ordinate gives the corresponding
quadratic lower bound on the smoothing denominator. -/
theorem kernel_denominator_bin_lower (h x S tpos tneg j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (height : Γ ⊢[PRAAx] le (S*j) (ad tpos tneg)) :
    Γ ⊢[PRAAx] lower (kernelDenominator h x S tpos tneg) (h*(j*j)) one := by
  have jHeight : Γ ⊢[PRAAx] le (j*S) (one*ad tpos tneg) :=
    le_congr (mul_comm _ _) (one_mul _).eqSymm height
  exact GaussianRationalLowerBounds.lower_congr (.eqRefl _) (.eqRefl _) (one_mul one)
    (kernel_denominator_lower_of_height h x S tpos tneg j one hS (le_refl one) jHeight)

/-- The genuine rational reciprocal is valid on the actual horizontal
row whenever the height and averaging width are positive. -/
theorem kernel_denominator_inverse (h x S tpos tneg : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (ht : Γ ⊢[PRAAx] le one (ad tpos tneg)) :
    Γ ⊢[PRAAx] qmul (kernelDenominator h x S tpos tneg) (reciprocal (kernelDenominator h x S tpos tneg)) ≐
      GaussianRationalSyntheticDivision.qone :=
  reciprocal_identity_of_lower _ _ _
    (positive_product _ _ hh (positive_product _ _ ht ht)) (positive_product _ _ hS hS)
    (kernel_denominator_lower h x S tpos tneg hS)

theorem top_span (U : PTm n) : Γ ⊢[PRAAx] ad U zero ≐ U := by
  exact (congrAdd (monus_zero U) (zero_monus U)).eqTrans (add_zero U)

theorem bottom_span (U : PTm n) : Γ ⊢[PRAAx] ad zero U ≐ U := by
  exact (congrAdd (zero_monus U) (monus_zero U)).eqTrans (add_comm _ _ |>.eqTrans (add_zero U))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourGeometry
