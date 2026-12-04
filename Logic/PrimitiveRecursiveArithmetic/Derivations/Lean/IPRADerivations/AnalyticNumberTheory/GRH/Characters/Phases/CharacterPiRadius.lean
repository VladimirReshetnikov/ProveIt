import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiObservation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeometricSumBounds

/-!
# A uniform object radius for the literal Machin sample

The geometric bound on the arctangent terms is independent of the
truncation length. The two weighted sums are combined at the common
denominator (7cdot5cdot239).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterPiRadius

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterPiObservation (arctanBody arctanSample arctan_body_bound piSample)
open GaussianGeometricSumBounds (sum_bound)
open GaussianRationalHorner (ofGaussian qmul qadd ofGaussian_represents positive_product)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalReciprocal (bounded_product_one_left bound_congr)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open StandardGaussianFiniteFolds (naturalPoint)
open ComplexLogarithmRemainder (code normSq normSq_code)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every literal arctangent prefix for b≥5 is bounded by 8/(7b) inside iPRA. -/
theorem arctan_sample_bounded (b p : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] bounded (arctanSample b p) (num 8) (num 7*b) := by
  have hb₁ : Γ ⊢[PRAAx] le one b := le_trans (Common.one_le_succ (num 4)) hb
  refine sum_bound arctanBody p b b hb₁ (.allI ?_)
  have hbs : Γ.map Fm.shift ⊢[PRAAx] le (num 5) (Syn.shift b) := by
    simpa only [Syn.shift,PTm.subst_num] using Order.shift_le hb
  exact arctan_body_bound (var 0) (Syn.shift b) hbs

theorem natural_point_bounded (a : PTm n) :
    Γ ⊢[PRAAx] bounded (naturalPoint a) a one := by
  have ha : Γ ⊢[PRAAx] normSq (code (ZT.ofNat a) (ZT.ofNat zero)) ≐ a*a := by
    apply deriveNat
    simp only [normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact bounded_of_same_denominator (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (le_congr ha.eqSymm (.eqRefl _) (le_refl _))

/-- The literal negative coefficient in the Machin sample. -/
private def negativeFour : PTm n := ofGaussian (code ⟨zero,num 4⟩ (ZT.ofNat zero)) one

private theorem negativeFour_bounded :
    Γ ⊢[PRAAx] bounded (negativeFour : PTm n) (num 4) one := by
  have h : Γ ⊢[PRAAx] normSq (code (⟨zero,num 4⟩ : ZT n) (ZT.ofNat zero)) ≐ num 4*num 4 := by
    apply deriveNat
    simp only [normSq_code,ZT.toZ,ZT.ofNat]
    ipra_simps
    ring
  exact bounded_of_same_denominator (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (le_congr h.eqSymm (.eqRefl _) (le_refl _))

/-- The actual signed Gaussian linear combination used in the Machin sample. -/
def machin (x y : PTm n) : PTm n := qadd (qmul (naturalPoint (num 16)) x) (qmul negativeFour y)

ipra_subst machin [CharacterPiObservation.subst_naturalPoint,negativeFour,ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]

/-- The literal Machin sample uses the same weighted combination of its two prefixes. -/
theorem piSample_eq_machin (p : PTm n) :
    Γ ⊢[PRAAx] piSample p ≐ machin (arctanSample (num 5) (p+num 5)) (arctanSample (num 239) (p+num 5)) :=
  .eqRefl _

/-- A shared positive radius factor is preserved by the literal Machin weights. -/
theorem machin_bounded_tight (x y E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hx : Γ ⊢[PRAAx] bounded x (num 8) (num 7*(num 5*E)))
    (hy : Γ ⊢[PRAAx] bounded y (num 8) (num 7*(num 239*E))) :
    Γ ⊢[PRAAx] bounded (machin x y) (num 15) (num 4*E) := by
  let x' := qmul (naturalPoint (num 16)) x
  let y' := qmul negativeFour y
  let L : PTm n := num 7*(num 5*E)
  let R : PTm n := num 7*(num 239*E)
  let D : PTm n := num 7*num 5*num 239*E
  let A : PTm n := num 16*num 8
  let B : PTm n := num 4*num 8
  have h7 : Γ ⊢[PRAAx] le one (num 7) := Common.one_le_succ (num 6)
  have h5 : Γ ⊢[PRAAx] le one (num 5) := Common.one_le_succ (num 4)
  have h239 : Γ ⊢[PRAAx] le one (num 239) := Common.one_le_succ (num 238)
  have hL : Γ ⊢[PRAAx] le one L := positive_product _ _ h7 (positive_product _ _ h5 hE)
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ h7 (positive_product _ _ h239 hE)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _
    (positive_product _ _ h7 h5) h239) hE
  have hx₁ : Γ ⊢[PRAAx] bounded x' A L := bounded_product_one_left hL (natural_point_bounded _) hx
  have hy₁ : Γ ⊢[PRAAx] bounded y' B R := bounded_product_one_left hR negativeFour_bounded hy
  have hx₂ : Γ ⊢[PRAAx] bounded x' (A*num 239) D :=
    bounded_radius_mono _ _ _ _ _ hL hD
      (le_of_eq_add (d := zero) (by dsimp only [L,D]; ipra_ring)) hx₁
  have hy₂ : Γ ⊢[PRAAx] bounded y' (B*num 5) D :=
    bounded_radius_mono _ _ _ _ _ hR hD
      (le_of_eq_add (d := zero) (by dsimp only [R,D]; ipra_ring)) hy₁
  have hsum := bounded_sum_same x' y' (A*num 239) (B*num 5) D hD hx₂ hy₂
  have hslack : Γ ⊢[PRAAx] le ((A*num 239+B*num 5)*(num 4*E)) (num 15*D) :=
    le_of_eq_add (d := num 2467*E) (by dsimp only [A,B,D]; ipra_ring)
  exact bounded_radius_mono _ _ _ _ _ hD (positive_product _ _ (Common.one_le_succ (num 3)) hE) hslack hsum

theorem machin_bounded (x y E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hx : Γ ⊢[PRAAx] bounded x (num 8) (num 7*(num 5*E)))
    (hy : Γ ⊢[PRAAx] bounded y (num 8) (num 7*(num 239*E))) :
    Γ ⊢[PRAAx] bounded (machin x y) (num 4) E :=
  bounded_radius_mono _ _ _ _ _ (positive_product _ _ (Common.one_le_succ (num 3)) hE) hE
    (le_of_eq_add (d := E) (by ipra_ring)) (machin_bounded_tight x y E hE hx hy)

/-- The original finite Machin sample has uniform radius 15/4. -/
theorem piSample_bounded_tight (p : PTm n) :
    Γ ⊢[PRAAx] bounded (piSample p) (num 15) (num 4) := by
  let t := p+num 5
  have hx := arctan_sample_bounded (Γ := Γ) (num 5) t (le_refl _)
  have hy := arctan_sample_bounded (Γ := Γ) (num 239) t (le_of_eq_add (d := num 234) (by ipra_ring))
  exact bound_congr (piSample_eq_machin p).eqSymm (.eqRefl _) (Common.mul_one_right _)
    (machin_bounded_tight _ _ one (le_refl one)
      (bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) hx)
      (bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) hy))

/-- The integral radius used by the scalar exponential bound. -/
theorem piSample_bounded (p : PTm n) : Γ ⊢[PRAAx] bounded (piSample p) (num 4) one :=
  bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 3)) (le_refl one)
    (le_of_eq_add (d := one) (by ipra_ring)) (piSample_bounded_tight p)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterPiRadius
