import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootSlope

/-! The radial change keeps the principal 15/8 amplitude coefficient and explicit rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootRadialDifference

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (oneCode normSq scale)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_represents)
open GaussianRootAlgebra (equal sub equal_of_values normSq_equal re_sub im_sub re_scale im_scale re_neg im_neg re_one im_one)
open ComplexQuarticVariation (weight)
open RetainedHorizontalContourKernel (powerSample)
open GaussianRationalHorner (positive_product)
open RetainedCrossedRootAmplitude (amplitude amplitude_le_later_add_rounding)
open RetainedCrossedRootPowerCap (root_weight_at_cut)
open RetainedCrossedRootSlope (root_amplitude_slope)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cleared absolute difference of the two literal radial samples.
Its main term is `(15/8)·B·h`, before the explicit finite rounding. -/
theorem radial_difference (p x d y h L B : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hy : Γ ⊢[PRAAx] le one y) (hL : Γ ⊢[PRAAx] le one L)
    (short : Γ ⊢[PRAAx] le (num 8*h) y) (hx : Γ ⊢[PRAAx] le (num 16*x) (num 9*d))
    (ht : Γ ⊢[PRAAx] le x (two*d))
    (cut : Γ ⊢[PRAAx] le ((num 16*L)*x) ((num 8*L+one)*d))
    (hdyadic : Γ ⊢[PRAAx] le y (unit L)) (hsquare : Γ ⊢[PRAAx] le y (B*B)) :
    let a := monus (two*d) x
    Γ ⊢[PRAAx] le (num 8*ad (amplitude p a d (y+h)) (amplitude p a d y))
      (num 15*B*h*unit p+num 16*pw (y+h) (num 3)) := by
  intro a
  let U := unit p
  let W := num 3*y
  let Z := W+num 5*h
  let M := y+h
  let N3 := pw y (num 3)
  let M3 := pw M (num 3)
  let u := amplitude p a d M
  let v := amplitude p a d y
  let T := num 15*B*h*U+num 16*M3
  have hW : Γ ⊢[PRAAx] le one W := positive_product (num 3) y (Common.one_le_succ (num 2)) hy
  have hM := le_add_right (Γ := Γ) y h
  have cube : Γ ⊢[PRAAx] N3 ≐ (y*y)*y :=
    (pw_succ y two).eqTrans (congrMul (Common.pw_two y) (.eqRefl _))
  have upperV : Γ ⊢[PRAAx] le (num 8*v) (num 9*y*B*U) := by
    have pay := mul_le_mul_right y (root_weight_at_cut p y x d L B hy hd hL ht cut hdyadic hsquare)
    have read : Γ ⊢[PRAAx] num 8*v ≐ (num 8*(y*y)*rootWeight p a d y)*y :=
      (congrMul (.eqRefl _) (congrMul cube (.eqRefl _))).eqTrans (by ipra_ring)
    exact le_congr read.eqSymm (by ipra_ring) pay
  have h5 : Γ ⊢[PRAAx] le (num 5*h) y :=
    le_trans (mul_le_mul_right h (le_of_eq_add (d := num 3) (by ipra_ring))) short
  have hZ : Γ ⊢[PRAAx] le Z (num 4*y) :=
    le_congr (.eqRefl _) (by dsimp only [W]; ipra_ring) (add_le_add_left W h5)
  have hRound : Γ ⊢[PRAAx] le (num 8*Z*N3) (W*(num 16*M3)) := by
    have src : Γ ⊢[PRAAx] le (num 8*Z*N3) (num 32*y*M3) := by
      exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 8)
        (Common.mul_le_mul hZ (pw_le_pw (num 3) hM)))
    exact le_trans src (le_of_eq_add (d := num 16*y*M3) (by dsimp only [W]; ipra_ring))
  refine .orE (le_total v u) ?_ ?_
  · let Δ := le v u :: Γ
    let e := monus u v
    have hvu : Δ ⊢[PRAAx] le v u := Prf.hyp0
    have repr : Δ ⊢[PRAAx] ad u v ≐ e := (congrAdd (.eqRefl _) hvu).eqTrans (add_zero e)
    have atU : Δ ⊢[PRAAx] u ≐ v+e := eq_add_of_le hvu
    have slope : Δ ⊢[PRAAx] le (W*u) (Z*(v+N3)) := root_amplitude_slope p x d y h hd.wk hy.wk short.wk hx.wk ht.wk
    have upper : Δ ⊢[PRAAx] le (W*e) (num 5*h*v+Z*N3) := by
      refine le_of_add_le_add_right (c := W*v) (le_congr ?_ ?_ slope)
      · exact (congrMul (.eqRefl W) atU).eqTrans (by ipra_ring)
      · dsimp only [Z]; ipra_ring
    have main : Δ ⊢[PRAAx] le (num 8*(num 5*h*v)) (W*(num 15*B*h*U)) :=
      le_congr (by ipra_ring) (by dsimp only [W]; ipra_ring) (mul_le_mul_left (num 5*h) upperV.wk)
    have pay : Δ ⊢[PRAAx] le ((W*e)*num 8) (W*T) := le_trans (mul_le_mul_right (num 8) upper) (le_congr (by ipra_ring) (by dsimp only [T]; ipra_ring)
      (add_le_add₂ main hRound.wk))
    exact le_congr (congrMul (.eqRefl (num 8)) repr.eqSymm) (.eqRefl _)
      (Common.mul_cancel_le hW.wk (le_congr (by ipra_ring) (.eqRefl _) pay))
  · let Δ := le u v :: Γ
    let e := monus v u
    have huv : Δ ⊢[PRAAx] le u v := Prf.hyp0
    have av : Δ ⊢[PRAAx] ad u v ≐ e := (congrAdd huv (.eqRefl _)).eqTrans (zero_add _)
    have xsum : Γ ⊢[PRAAx] x+a ≐ two*d := (eq_add_of_le ht).eqSymm
    have ha : Γ ⊢[PRAAx] le a (num 3*d) := le_of_eq_add (d := d+x) (by
      apply deriveNat
      have hs := natEq xsum
      ipra_simps
      linear_combination -hs)
    have down := amplitude_le_later_add_rounding (Γ := Δ) p a d y M hd.wk hy.wk hM.wk ha.wk
    have err : Δ ⊢[PRAAx] le e M3 := le_of_add_le_add_right (c := u)
      (le_congr ((eq_add_of_le huv).eqTrans (add_comm _ _)) (add_comm _ _) down)
    have room : Δ ⊢[PRAAx] le (num 8*M3) T := le_of_eq_add (d := num 15*B*h*U+num 8*M3) (by
      dsimp only [T]; ipra_ring)
    exact le_congr (congrMul (.eqRefl (num 8)) av.eqSymm) (.eqRefl _)
      (le_trans (mul_le_mul_left (num 8) err) room)


/-- The actual positive factor of the literal kernel power sample. -/
def radialSample (p a d N : PTm n) : PTm n := natScale (pw N (num 3)) (weight p a d N)

theorem power_sample_radial (p N x d tpos tneg : PTm n) :
    Γ ⊢[PRAAx] powerSample p N x d tpos tneg ≐
      qmul (radialSample p (monus (two*d) x) d N) (ComplexPhase.sample p N tneg tpos d) := by
  let A := pw N (num 3)
  let w := weight p (monus (two*d) x) d N
  let P := ComplexPhase.sample p N tneg tpos d
  exact (natScale_as_product A (qmul w P)).eqTrans ((GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (natScale_as_product A w).eqSymm (.eqRefl _)))

private theorem radial_sample_represents (p a d N : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHorner.represents (radialSample p a d N) (scale (amplitude p a d N) oneCode) (unit p) := by
  let A := pw N (num 3)
  let w := rootWeight p a d N
  have hp := unit_positive (Γ := Γ) p
  have rep := natScale_represents A (weight p a d N) (scale w oneCode) (unit p) hp
    (GaussianRationalHorner.ofGaussian_represents _ _ hp)
  refine GaussianRationalHorner.represents_congr (.eqRefl _) ?_ (.eqRefl _) rep
  apply GaussianRootAlgebra.equal_of_values <;> simp only [GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,amplitude] <;>
    ipra_simps <;> ring

private theorem norm_scaled_one (A : PTm n) : Γ ⊢[PRAAx] normSq (scale A oneCode) ≐ A*A :=
  (ComplexLogarithmRemainder.normSq_scale A oneCode).eqTrans
    ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_one).eqTrans (Common.mul_one_right _))

/-- Read a norm bound for the literal radial sample from its cleared amplitude. -/
theorem radial_bound_from_amplitude (p a d N C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] le (D*amplitude p a d N) (C*unit p)) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (radialSample p a d N) C D := by
  refine GaussianRationalMetric.bounded_of_cleared _ _ _ C D (unit_positive p) hD
    (radial_sample_represents p a d N) ?_
  exact le_congr
    ((by ipra_ring : Γ ⊢[PRAAx] _ ≐ (D*D)*(amplitude p a d N*amplitude p a d N)).eqTrans
      (congrMul (.eqRefl _) (norm_scaled_one _).eqSymm))
    (by ipra_ring) (Common.mul_le_mul bound bound)

/-- The earlier radial amplitude has the sharp square-root cap before it is multiplied by a phase. -/
theorem radial_sample_bound (p x d N L B : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L)
    (ht : Γ ⊢[PRAAx] le x (two*d)) (cut : Γ ⊢[PRAAx] le ((num 16*L)*x) ((num 8*L+one)*d))
    (hdyadic : Γ ⊢[PRAAx] le N (unit L)) (hsquare : Γ ⊢[PRAAx] le N (B*B)) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (radialSample p (monus (two*d) x) d N) (num 9*N*B) (num 8) := by
  let a := monus (two*d) x
  let A := amplitude p a d N
  let U := unit p
  let W := num 9*N*B
  have cube : Γ ⊢[PRAAx] pw N (num 3) ≐ (N*N)*N :=
    (pw_succ N two).eqTrans (congrMul (Common.pw_two N) (.eqRefl _))
  have read : Γ ⊢[PRAAx] num 8*A ≐ (num 8*(N*N)*rootWeight p a d N)*N :=
    (congrMul (.eqRefl _) (congrMul cube (.eqRefl _))).eqTrans (by ipra_ring)
  have bound : Γ ⊢[PRAAx] le (num 8*A) (W*U) :=
    le_congr read.eqSymm (by dsimp only [W,U]; ipra_ring)
      (mul_le_mul_right N (root_weight_at_cut p N x d L B hN hd hL ht cut hdyadic hsquare))
  exact radial_bound_from_amplitude p a d N W (num 8) (Common.one_le_succ (num 7)) bound

private theorem radial_numerator_difference (A B : PTm n) :
    Γ ⊢[PRAAx] normSq (GaussianRootAlgebra.sub (scale A oneCode) (scale B oneCode)) ≐ ad A B*ad A B := by
  refine .orE (le_total A B) ?_ ?_
  · let Δ := le A B :: Γ
    let e := monus B A
    have h : Δ ⊢[PRAAx] le A B := Prf.hyp0
    have decomp := natEq (eq_add_of_le h)
    have eq : Δ ⊢[PRAAx] equal (sub (scale A oneCode) (scale B oneCode)) (ComplexLogarithmRemainder.neg (scale e oneCode)) := by
      apply equal_of_values <;> simp only [re_sub,im_sub,re_neg,im_neg,re_scale,im_scale,re_one,im_one]
      all_goals rw [decomp]; ipra_simps; ring
    have read : Δ ⊢[PRAAx] ad A B ≐ e := (congrAdd h (.eqRefl _)).eqTrans (zero_add _)
    exact (normSq_equal eq).eqTrans ((ComplexLogarithmRemainder.normSq_neg _).eqTrans
      ((norm_scaled_one e).eqTrans (congrMul read.eqSymm read.eqSymm)))
  · let Δ := le B A :: Γ
    let e := monus A B
    have h : Δ ⊢[PRAAx] le B A := Prf.hyp0
    have decomp := natEq (eq_add_of_le h)
    have eq : Δ ⊢[PRAAx] equal (sub (scale A oneCode) (scale B oneCode)) (scale e oneCode) := by
      apply equal_of_values <;> simp only [re_sub,im_sub,re_scale,im_scale,re_one,im_one]
      all_goals rw [decomp]; ipra_simps; ring
    have read : Δ ⊢[PRAAx] ad A B ≐ e := (congrAdd (.eqRefl _) h).eqTrans (add_zero _)
    exact (normSq_equal eq).eqTrans ((norm_scaled_one e).eqTrans (congrMul read.eqSymm read.eqSymm))

/-- Read a distance bound between two literal radial samples from their
common-clock cleared amplitude difference. -/
theorem radial_distance_from_amplitude (p a d M N C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] le (D*ad (amplitude p a d M) (amplitude p a d N)) (C*unit p)) :
    Γ ⊢[PRAAx] distanceBounded (radialSample p a d M) (radialSample p a d N) C D := by
  let A := amplitude p a d M
  let B := amplitude p a d N
  let u := ad A B
  refine (GaussianRationalMetric.bounded_difference_iff _ _ _ _ (unit p) C D (unit_positive p) hD
    (radial_sample_represents p a d M) (radial_sample_represents p a d N)).iffMpr ?_
  exact le_congr
    ((by ipra_ring : Γ ⊢[PRAAx] (D*u)*(D*u) ≐ (D*D)*(u*u)).eqTrans
      (congrMul (.eqRefl _) (radial_numerator_difference A B).eqSymm))
    (by ipra_ring) (Common.mul_le_mul bound bound)

/-- The actual scalar factor inherits the sharp cleared radial difference. -/
theorem radial_sample_distance (p x d y h L B : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hy : Γ ⊢[PRAAx] le one y) (hL : Γ ⊢[PRAAx] le one L)
    (short : Γ ⊢[PRAAx] le (num 8*h) y) (hx : Γ ⊢[PRAAx] le (num 16*x) (num 9*d))
    (ht : Γ ⊢[PRAAx] le x (two*d))
    (cut : Γ ⊢[PRAAx] le ((num 16*L)*x) ((num 8*L+one)*d))
    (hdyadic : Γ ⊢[PRAAx] le y (unit L)) (hsquare : Γ ⊢[PRAAx] le y (B*B)) :
    let a := monus (two*d) x
    Γ ⊢[PRAAx] distanceBounded (radialSample p a d (y+h)) (radialSample p a d y)
      (num 15*B*h*unit p+num 16*pw (y+h) (num 3)) (num 8*unit p) := by
  intro a
  let U := unit p
  let C := num 8*U
  let E := num 15*B*h*U+num 16*pw (y+h) (num 3)
  have hU := unit_positive (Γ := Γ) p
  have hC := positive_product _ _ (Common.one_le_succ (num 7)) hU
  apply radial_distance_from_amplitude p a d (y+h) y E C hC
  exact le_congr (by dsimp only [C]; ipra_ring) (.eqRefl _)
    (mul_le_mul_right U (radial_difference p x d y h L B hd hy hL short hx ht cut hdyadic hsquare))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootRadialDifference
