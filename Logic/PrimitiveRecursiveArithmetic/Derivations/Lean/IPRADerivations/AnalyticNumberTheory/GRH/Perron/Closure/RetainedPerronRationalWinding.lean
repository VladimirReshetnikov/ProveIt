import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronExteriorWinding

/-! Left and right Perron winding at the original rational selected
height U/S₀, including its exact numerator and mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRationalWinding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalSyntheticDivision (qone)
open GaussianCoefficientNameBounds (unit)
open RetainedHorizontalContourGeometry (centered)
open RetainedInteriorRootSquare (strictInterior)
open RetainedRectangleRootSelection (crossingBit)
open RetainedPerronWindingGeometry (closingScale poleNumerator pole_affine_coordinates left_closing_pole_indices right_closing_pole_index
  strict_interior_real_vertex exterior_left_real_vertex right_closing_width)
open RetainedPerronTwoPoleWinding (poleRectangle commonPoleMesh poleHeightCap poleDenominatorCap interior_two_poles_wind)
open RetainedPerronExteriorWinding (exterior_two_poles_wind)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open CharacterMachinFullTurnName (fullTurnName)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chartDilation (M : PTm n) (left : Bool) : PTm n :=
  if left then closingScale M else M

/-- The denominator in the transformed chart. Its positive refinement
contains the original physical denominator S₀ as a factor. -/
def chartDenominator (M S₀ : PTm n) (left : Bool) : PTm n := S₀*chartDilation M left

/-- Both affine positive charts have the same left grid numerator. -/
def chartLeft (M S₀ : PTm n) : PTm n := S₀*closingScale M

ipra_subst chartLeft [closingScale]

theorem subst_chartDenominator {m : ℕ} (σ : Fin n → PTm m) (M S₀ : PTm n) (left : Bool) :
    Syn.subst σ (chartDenominator M S₀ left) =
      chartDenominator (Syn.subst σ M) (Syn.subst σ S₀) left := by
  cases left <;> simp only [chartDenominator,chartDilation,closingScale,Bool.false_eq_true,
    if_false,if_true,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

def chartPoleNumerator (M S₀ : PTm n) (left atZero : Bool) : PTm n :=
  S₀*(if left then poleNumerator M atZero else if atZero then M else pred M)

/-- The affine offset in the physical preimage of a pole. -/
def poleOffset (M : PTm n) (left atZero : Bool) : PTm n :=
  (if left then two else M)+(if atZero then zero else one)

theorem chart_pole_affine_index (M S₀ : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] chartPoleNumerator M S₀ left atZero+S₀*poleOffset M left atZero ≐
      two*chartDenominator M S₀ left := by
  have lift (x d k : PTm n) (h : Γ ⊢[PRAAx] x+d ≐ two*k) :
      Γ ⊢[PRAAx] S₀*x+S₀*d ≐ two*(S₀*k) := by
    have e := natEq h
    apply deriveNat
    ipra_simps
    linear_combination (Groth.ι (Q.mk Γ S₀))*e
  cases left <;> cases atZero
  · apply lift (pred M) (M+one) M
    have m := natEq (Common.pos_of_two_le hM)
    apply deriveNat
    ipra_simps
    linear_combination -m
  · apply lift M (M+zero) M
    ipra_ring
  · exact lift (poleNumerator M false) (two+one) (closingScale M)
      ((congrAdd (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two+one ≐ num 3)).eqTrans (pole_affine_coordinates M false hM))
  · exact lift (poleNumerator M true) (two+zero) (closingScale M)
      ((congrAdd (.eqRefl _) (add_zero two)).eqTrans (pole_affine_coordinates M true hM))

/-- One unit of the refined chart grid has physical preimage denominator A*S₀. -/
theorem chart_mesh_factorization (M S₀ A : PTm n) (left : Bool) :
    Γ ⊢[PRAAx] A*chartDenominator M S₀ left ≐ chartDilation M left*(A*S₀) := by
  unfold chartDenominator
  ipra_ring

/-- Use the original selected height numerator U in the chart, so the
physical preimage of each horizontal side is at ordinate ±U/S₀. -/
def chartPole (J M S₀ U : PTm n) (left atZero : Bool) : PTm n :=
  centered J (chartPoleNumerator M S₀ left atZero) (chartDenominator M S₀ left) U U

private theorem left_chart_positive (M S₀ : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) :
    Γ ⊢[PRAAx] le one (chartDenominator M S₀ true) :=
  positive_product _ _ hS₀ (le_trans (le_trans Common.one_le_two hM) (le_add_right M two))

/-- Both actual poles cross the rational-height left-closing chart. -/
theorem left_chart_pole_strict (J M S₀ U : PTm n) (atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hU : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] strictInterior J (chartDenominator M S₀ true) (chartLeft M S₀) U
      (chartPole J M S₀ U true atZero) := by
  let S := chartDenominator M S₀ true
  let x := chartPoleNumerator M S₀ true atZero
  have limits := left_closing_pole_indices M atZero hM
  have lo : Γ ⊢[PRAAx] lt (chartLeft M S₀) x := Order.mul_lt_mul_left hS₀ limits.andE₁
  have hi : Γ ⊢[PRAAx] lt x (two*S) :=
    lt_congr (.eqRefl _) (by dsimp only [S,chartDenominator]; change Γ ⊢[PRAAx] S₀*(two*closingScale M) ≐ two*(S₀*closingScale M); ipra_ring)
      (Order.mul_lt_mul_left hS₀ limits.andE₂)
  exact strict_interior_real_vertex J S (chartLeft M S₀) U x (left_chart_positive M S₀ hM hS₀) hU lo hi

/-- Both actual poles are exterior to the rational-height right-closing chart. -/
theorem right_chart_pole_excluded (J M S₀ U : PTm n) (atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) :
    Γ ⊢[PRAAx] crossingBit J (chartDenominator M S₀ false) (chartLeft M S₀) U
      (chartPole J M S₀ U false atZero) ≐ zero :=
  exterior_left_real_vertex J _ _ U _ (positive_product _ _ hS₀ (le_trans Common.one_le_two hM))
    (Order.mul_lt_mul_left hS₀ (right_closing_pole_index M atZero hM))

private theorem right_chart_width (M S₀ : PTm n) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] le (chartLeft M S₀) (two*chartDenominator M S₀ false) :=
  le_congr (.eqRefl _) (by change Γ ⊢[PRAAx] S₀*(two*M) ≐ two*(S₀*M); ipra_ring)
    (mul_le_mul_left S₀ (right_closing_width M hM))

/-- Common refinement of the base rational chart. For each closing side,
the preimage mesh denominator is exactly this factor times S₀. -/
def chartRefinement (J M S₀ U F : PTm n) (left : Bool) : PTm n :=
  commonPoleMesh F (chartPole J M S₀ U left true) (chartPole J M S₀ U left false)

def chartHeightCap (J M S₀ U : PTm n) (left : Bool) : PTm n :=
  poleHeightCap J (chartDenominator M S₀ left) U
    (chartPole J M S₀ U left true) (chartPole J M S₀ U left false)

def chartDenominatorCap (J M S₀ U : PTm n) (left : Bool) : PTm n :=
  poleDenominatorCap (chartDenominator M S₀ left)
    (chartPole J M S₀ U left true) (chartPole J M S₀ U left false)

/-- Winding of the two literal polynomial residues on the left closure
of the original rational-height Perron window. -/
theorem rational_left_winding (C J M S₀ U Rheight F B D P t z T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hU : Γ ⊢[PRAAx] le one U)
    (hbox : Γ ⊢[PRAAx] le U (chartDenominator M S₀ true*Rheight)) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D) (hT : Γ ⊢[PRAAx] le one T)
    (ca : Γ ⊢[PRAAx] bounded (evaluate C qzero) B D)
    (cb : Γ ⊢[PRAAx] bounded (qnegative (evaluate C (qnegative qone))) B D)
    (hP : Γ ⊢[PRAAx] le (minDegree (chartHeightCap J M S₀ U true) (chartDenominatorCap J M S₀ U true)
      (perimeterBound Rheight) B T) P)
    (hf : Γ ⊢[PRAAx] le (minMesh P (perimeterBound Rheight) B T) F)
    (hf' : Γ ⊢[PRAAx] le (num 36*B*T) F)
    (ht : Γ ⊢[PRAAx] le (num 30*B*T) (unit t)) :
    let S := chartDenominator M S₀ true
    let L := chartLeft M S₀
    let A := chartRefinement J M S₀ U F true
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*S) (A*L) (A*U) (chartPole J M S₀ U true true) a)
        (poleRectangle J (A*S) (A*L) (A*U) (chartPole J M S₀ U true false) b))
      (qmul (qadd a b) (ap2 fullTurnName t z)) (num 10) T :=
  interior_two_poles_wind C J _ _ U Rheight _ _ F B D P t z T
    (left_chart_positive M S₀ hM hS₀) hbox hF
    (left_chart_pole_strict J M S₀ U true hM hS₀ hU) (left_chart_pole_strict J M S₀ U false hM hS₀ hU)
    hD hT ca cb hP hf hf' ht

/-- No winding on the right closure of the original rational-height
Perron window, on one mesh for both prescribed poles. -/
theorem rational_right_no_winding (C J M S₀ U Rheight F B D P T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hbox : Γ ⊢[PRAAx] le U (chartDenominator M S₀ false*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D) (hT : Γ ⊢[PRAAx] le one T)
    (ca : Γ ⊢[PRAAx] bounded (evaluate C qzero) B D)
    (cb : Γ ⊢[PRAAx] bounded (qnegative (evaluate C (qnegative qone))) B D)
    (hP : Γ ⊢[PRAAx] le (minDegree (chartHeightCap J M S₀ U false) (chartDenominatorCap J M S₀ U false)
      (perimeterBound Rheight) B T) P)
    (hf : Γ ⊢[PRAAx] le (minMesh P (perimeterBound Rheight) B T) F) :
    let S := chartDenominator M S₀ false
    let L := chartLeft M S₀
    let A := chartRefinement J M S₀ U F false
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*S) (A*L) (A*U) (chartPole J M S₀ U false true) a)
        (poleRectangle J (A*S) (A*L) (A*U) (chartPole J M S₀ U false false) b))
      qzero two T :=
  exterior_two_poles_wind C J _ _ U Rheight _ _ F B D P T
    (positive_product _ _ hS₀ (le_trans Common.one_le_two hM)) (right_chart_width M S₀ hM) hbox
    (right_chart_pole_excluded J M S₀ U true hM hS₀) (right_chart_pole_excluded J M S₀ U false hM hS₀)
    hF hD hT ca cb hP hf

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRationalWinding
