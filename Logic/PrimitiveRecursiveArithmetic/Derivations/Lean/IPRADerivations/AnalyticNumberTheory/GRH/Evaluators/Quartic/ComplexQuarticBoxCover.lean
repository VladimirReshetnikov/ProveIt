import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticRealRectangle
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A finite grid certificate for the one-sided quartic box

The grid width uses a common bound on the complex norm throughout the
box. In particular, refining the denominator used to name the grid
points does not require shrinking the individual rectangle widths.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticBoxCover

open LeanProofs.ConciseIPRA.PTm (var zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open ComplexQuarticTableReading (argument realArgument imaginaryArgument periodCutoff)
open ComplexQuarticNameMargin (guards)
open ComplexQuarticNameMarginReading (LFunction_lower_of_guards)
open ComplexQuarticRealRectangle (LFunction_change)
open QuarticCharacterReading (character)
open MeasureTheory
open scoped Interval

/-- The positive real offset in the one-sided endpoint. -/
noncomputable def left (L : ℕ) : ℝ := 1/2 + 1/(16*(L : ℝ))

/-- The closed right-hand box used for the regularized quartic factor. -/
def InBox (L H : ℕ) (z : ℂ) : Prop :=
  left L ≤ z.re ∧ z.re ≤ 4 ∧ |z.im| ≤ (H : ℝ)

private def boxStage (m H D : ℕ) : ℕ :=
  (Nat.log 2 (16*(4*m+1)*(H+4)*D)).succ

private def baseScale (m H D : ℕ) : ℕ :=
  16*D*(periodCutoff (4*m+1) (boxStage m H D))^2

/-- The common grid denominator. The factor (16L) puts the left edge on the grid. -/
def scale (m L H D : ℕ) : ℕ := baseScale m H D * (16*L)

/-- First real index of the grid. The last one is (4\,\mathrm{scale}). -/
def first (m L H D : ℕ) : ℕ := baseScale m H D*(8*L+1)

/-- The actual coded center check, specialized to zero displacement.
All inputs are read as literal natural terms of the existing guard. -/
def centerGuard (t m a b tpos tneg den R D : ℕ) : Prop :=
  naturalTerms.Holds
    (guards (var 0) (var 1) (var 2) (var 3) zero zero (var 4) (var 5) (var 4) (var 5)
      (var 6) (var 7) zero (var 8)) ![t,m,a,b,tpos,tneg,den,R,D]

theorem center_margin (t m a b tpos tneg den R D : ℕ) (hm : Nat.Prime (4*m+1))
    (h : centerGuard t m a b tpos tneg den R D) :
    1/(D : ℝ) ≤ ‖(character m hm).LFunction (argument a b tpos tneg den)‖ := by
  let e : Fin 9 → ℕ := ![t,m,a,b,tpos,tneg,den,R,D]
  have hc := LFunction_lower_of_guards (var 0) (var 1) (var 2) (var 3) zero zero (var 4) (var 5)
    (var 4) (var 5) (var 6) (var 7) zero (var 8) e h
  simp only [StandardArithmetic.eval_add,StandardArithmetic.eval_zero,Nat.add_zero] at hc
  simpa [termValue,e] using hc

private theorem half_le_left (L : ℕ) : 1/2 ≤ left L := by
  unfold left
  apply le_add_of_nonneg_right
  positivity

/-- The denominator schedule uses this uniform norm bound on the box. -/
theorem box_norm {L H : ℕ} {z : ℂ} (h : InBox L H z) : ‖z‖ ≤ (H : ℝ)+4 := by
  have hre : 0 ≤ z.re := by linarith [h.1, half_le_left L]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg hre]
  linarith [h.2.1,h.2.2]

private theorem baseScale_pos (m H D : ℕ) (hD : 0 < D) : 0 < baseScale m H D := by
  unfold baseScale periodCutoff
  positivity

/-- A positive offset and margin denominator give a positive grid denominator. -/
theorem scale_pos (m L H D : ℕ) (hL : 0 < L) (hD : 0 < D) : 0 < scale m L H D :=
  Nat.mul_pos (baseScale_pos m H D hD) (by positivity)

/-- The original grid starts exactly at the left edge of the box. -/
theorem left_index (m L H D : ℕ) (hL : 0 < L) :
    (scale m L H D : ℝ)*left L = first m L H D := by
  unfold scale first left
  push_cast
  have hl : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  ring

/-- If two points in the original box are within the grid displacement,
the exact continued function changes by at most half of the center margin. -/
theorem box_change (m L H D : ℕ) (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D)
    {z w : ℂ} (hz : InBox L H z) (hw : InBox L H w)
    (hdist : ‖z-w‖ ≤ 2/(scale m L H D : ℝ)) :
    ‖(character m hm).LFunction z - (character m hm).LFunction w‖ ≤ 1/(2*(D : ℝ)) := by
  let q := 4*m+1
  let B := H+4
  let t := boxStage m H D
  let N := periodCutoff q t
  let S := scale m L H D
  have hHz := box_norm hz
  have hHw := box_norm hw
  have hBz : ‖z‖ ≤ (B : ℝ) := by simpa [B] using hHz
  have hBw : ‖w‖ ≤ (B : ℝ) := by simpa [B] using hHw
  have hN : 0 < N := by unfold N q periodCutoff; positivity
  have hBscale : (baseScale m H D : ℝ) ≤ S := by
    exact_mod_cast (show baseScale m H D ≤ S from Nat.le_mul_of_pos_right _ (by positivity))
  have hb0 : 0 < (baseScale m H D : ℝ) := by exact_mod_cast baseScale_pos m H D hD
  have dist : ‖z-w‖ ≤ 2/(baseScale m H D : ℝ) :=
    hdist.trans (div_le_div_of_nonneg_left (by norm_num) hb0 hBscale)
  have hbase : (baseScale m H D : ℝ) = 16*(D : ℝ)*(N : ℝ)^2 := by simp [baseScale,N,q,t]
  rw [hbase] at dist
  have d1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsmall : (N : ℝ)*‖z-w‖ ≤ 1 := by
    calc
      _ ≤ (N : ℝ)*(2/(16*(D : ℝ)*(N : ℝ)^2)) := mul_le_mul_of_nonneg_left dist (by positivity)
      _ = 1/(8*(D : ℝ)*(N : ℝ)) := by field_simp; ring
      _ ≤ 1 := by apply (div_le_one (by positivity)).2; nlinarith
  have payNat : 16*q*B*D < 2^t := Nat.lt_pow_succ_log_self (by decide) _
  have pay : 16*(q : ℝ)*(B : ℝ)*(D : ℝ) ≤ (2 : ℝ)^t := by exact_mod_cast payNat.le
  have tail : 4*(q : ℝ)*B/(2 : ℝ)^t ≤ 1/(4*(D : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [pay]
  have hprefix : 2*(N : ℝ)^2*‖z-w‖ ≤ 1/(4*(D : ℝ)) := by
    calc
      _ ≤ 2*(N : ℝ)^2*(2/(16*(D : ℝ)*(N : ℝ)^2)) := mul_le_mul_of_nonneg_left dist (by positivity)
      _ = _ := by field_simp; ring
  have changeBound := LFunction_change m t hm z w ((B : ℝ))
    ((half_le_left L).trans hz.1) ((half_le_left L).trans hw.1) hBz hBw hsmall
  change ‖_‖ ≤ 4*(q : ℝ)*B/(2 : ℝ)^t+2*(N : ℝ)^2*‖z-w‖ at changeBound
  calc
    _ ≤ 1/(4*(D : ℝ))+1/(4*(D : ℝ)) := changeBound.trans (add_le_add tail hprefix)
    _ = _ := by ring

/-- The finite grid data supplies a stage and an ordinate budget for each checked center.
Only the entries at and to the right of the exact left index are tested. -/
def GridCertified (m L H D : ℕ)
    (stages radii : Fin (4*scale m L H D+1) → Fin (2*H*scale m L H D+1) → ℕ) : Prop :=
  ∀ i j, first m L H D ≤ i.val →
    centerGuard (stages i j) m i.val (scale m L H D) j.val (H*scale m L H D)
      (scale m L H D) (radii i j) D

private theorem grid_floor (S : ℕ) (hS : 0 < S) (x : ℝ) (hx : 0 ≤ x) :
    (⌊(S : ℝ)*x⌋₊ : ℝ)/S ≤ x ∧ x ≤ (⌊(S : ℝ)*x⌋₊ : ℝ)/S+1/S := by
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  constructor
  · exact (div_le_iff₀ hS').2 (by rw [_root_.mul_comm x]; exact Nat.floor_le (mul_nonneg hS'.le hx))
  · rw [← add_div]
    exact (le_div_iff₀ hS').2 (by rw [_root_.mul_comm x]; exact (Nat.lt_floor_add_one ((S : ℝ)*x)).le)

/-- A finite check at the original compiled centers supplies the uniform one-sided
margin at all complex points of the right-hand box, including its contour. -/
theorem LFunction_box_margin (m L H D : ℕ) (hm : Nat.Prime (4*m+1))
    (hL : 0 < L) (hD : 0 < D) {stages radii}
    (hc : GridCertified m L H D stages radii) {z : ℂ} (hz : InBox L H z) :
    1/(2*(D : ℝ)) ≤ ‖(character m hm).LFunction z‖ ∧
      (character m hm).LFunction z ≠ 0 := by
  let S := scale m L H D
  have hS : 0 < S := scale_pos m L H D hL hD
  have hs : 0 < (S : ℝ) := by exact_mod_cast hS
  have hx : 0 ≤ z.re := by linarith [(half_le_left L).trans hz.1]
  have hy := abs_le.mp hz.2.2
  have hy0 : 0 ≤ z.im+(H : ℝ) := by linarith [hy.1]
  have hF : (first m L H D : ℝ) ≤ (S : ℝ)*z.re := by
    rw [← left_index m L H D hL]
    exact mul_le_mul_of_nonneg_left hz.1 hs.le
  have hi0 : first m L H D ≤ ⌊(S : ℝ)*z.re⌋₊ := Nat.le_floor hF
  have hi1 : ⌊(S : ℝ)*z.re⌋₊ ≤ 4*S := Nat.floor_le_of_le (by
    push_cast
    rw [_root_.mul_comm 4]; exact mul_le_mul_of_nonneg_left hz.2.1 hs.le)
  have hj1 : ⌊(S : ℝ)*(z.im+(H : ℝ))⌋₊ ≤ 2*H*S := Nat.floor_le_of_le (by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hy.2 hs.le])
  let i : Fin (4*S+1) := ⟨_, Nat.lt_succ_of_le hi1⟩
  let j : Fin (2*H*S+1) := ⟨_, Nat.lt_succ_of_le hj1⟩
  let w := argument i.val S j.val (H*S) S
  have wr : w.re = (i.val : ℝ)/S := by simp [w,argument,realArgument,Complex.mul_re]
  have wi : w.im = (j.val : ℝ)/S-(H : ℝ) := by
    simp [w,argument,imaginaryArgument,Complex.mul_im,Nat.cast_mul]
    rw [sub_div, mul_div_cancel_right₀ _ hs.ne']
  have dx₁ : w.re ≤ z.re := by rw [wr]; exact (grid_floor S hS z.re hx).1
  have dx₂ : z.re ≤ w.re+1/(S : ℝ) := by rw [wr]; exact (grid_floor S hS z.re hx).2
  have dy₁ : w.im ≤ z.im := by
    rw [wi]
    linarith [(grid_floor S hS (z.im+H) hy0).1]
  have dy₂ : z.im ≤ w.im+1/(S : ℝ) := by
    rw [wi]
    linarith [(grid_floor S hS (z.im+H) hy0).2]
  have wL : left L ≤ w.re := by
    rw [wr]
    apply (le_div_iff₀ hs).2
    rw [_root_.mul_comm (left L),left_index m L H D hL]
    exact_mod_cast hi0
  have wB : InBox L H w := by
    refine ⟨wL, dx₁.trans hz.2.1, abs_le.2 ⟨?_,dy₁.trans hy.2⟩⟩
    rw [wi]
    linarith [show (0 : ℝ) ≤ (j.val : ℝ)/S by positivity]
  have hdist : ‖z-w‖ ≤ 2/(S : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im (z-w)).trans ?_
    rw [Complex.sub_re,Complex.sub_im,abs_of_nonneg (sub_nonneg.mpr dx₁),abs_of_nonneg (sub_nonneg.mpr dy₁)]
    calc
      _ ≤ 1/(S : ℝ)+1/(S : ℝ) := _root_.add_le_add ((_root_.sub_le_iff_le_add').2 dx₂) ((_root_.sub_le_iff_le_add').2 dy₂)
      _ = _ := by ring
  have hcenter := center_margin (stages i j) m i.val S j.val (H*S) S (radii i j) D hm (hc i j hi0)
  have hdiff := box_change m L H D hm hL hD hz wB hdist
  have hnorm := norm_sub_norm_le ((character m hm).LFunction w) ((character m hm).LFunction z)
  rw [norm_sub_rev] at hnorm
  have hh : (1 : ℝ)/D = 1/(2*(D : ℝ))+1/(2*(D : ℝ)) := by ring
  change 1/(D : ℝ) ≤ ‖(character m hm).LFunction w‖ at hcenter
  rw [hh] at hcenter
  have hl : 1/(2*(D : ℝ)) ≤ ‖(character m hm).LFunction z‖ := by linarith
  exact ⟨hl,norm_pos_iff.mp (_root_.lt_of_lt_of_le (by positivity) hl)⟩

/-- The precise value (J+8) from the one-sided endpoint, with (h) the supplied
ceiling of the square root of (y). -/
def oneSidedHeight (q y h : ℕ) : ℕ :=
  h+18+10^6*(q+20)^2*(y+h+1)^3

/-- If the finite grid certificate passes at the actual one-sided height,
its common margin is an input to the quartic case of the contour proof.
The quartic character is nonprincipal, so the regularized function equals its L-function. -/
theorem one_sided_margin (m L y h D : ℕ) (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D)
    {stages radii} (hc : GridCertified m L (oneSidedHeight (4*m+1) y h) D stages radii)
    {z : ℂ} (hz : InBox L (oneSidedHeight (4*m+1) y h) z) :
    1/(2*(D : ℝ)) ≤ ‖(character m hm).LFunction z‖ :=
  (LFunction_box_margin m L _ D hm hL hD hc hz).1

/-- The polynomial approximant in the one-sided contour argument inherits
half the common lower margin as soon as its value error has been paid. -/
theorem approximant_margin (m L H D : ℕ) (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D)
    {stages radii} (hc : GridCertified m L H D stages radii)
    (P : Polynomial ℂ) {z : ℂ} (hz : InBox L H z)
    (herr : ‖P.eval z - (character m hm).LFunction z‖ ≤ 1/(4*(D : ℝ))) :
    1/(4*(D : ℝ)) ≤ ‖P.eval z‖ := by
  have hlo := (LFunction_box_margin m L H D hm hL hD hc hz).1
  have hdiff := norm_sub_norm_le ((character m hm).LFunction z) (P.eval z)
  rw [norm_sub_rev] at hdiff
  have hh : (1 : ℝ)/(2*(D : ℝ)) = 1/(4*(D : ℝ))+1/(4*(D : ℝ)) := by ring
  rw [hh] at hlo
  linarith

/-- The certified box admits contour integration of a weighted logarithmic
derivative. The four oriented edge integrals cancel on any closed
subrectangle of the box for which the weight is differentiable. -/
theorem logDerivative_boundary_integral (m L H D : ℕ) (hm : Nat.Prime (4*m+1))
    (hL : 0 < L) (hD : 0 < D) {stages radii}
    (hc : GridCertified m L H D stages radii) (a b : ℂ) (ha : InBox L H a) (hb : InBox L H b)
    (K : ℂ → ℂ) (hK : DifferentiableOn ℂ K (Complex.reProdIm (Set.uIcc a.re b.re) (Set.uIcc a.im b.im))) :
    let F := (character m hm).LFunction
    let f := fun z => K z * (deriv F z / F z)
    (∫ x : ℝ in a.re..b.re, f (x + a.im * Complex.I)) -
      (∫ x : ℝ in a.re..b.re, f (x + b.im * Complex.I)) +
      Complex.I • (∫ y : ℝ in a.im..b.im, f (b.re + y * Complex.I)) -
      Complex.I • (∫ y : ℝ in a.im..b.im, f (a.re + y * Complex.I)) = 0 := by
  dsimp only
  let F := (character m hm).LFunction
  have hf : Differentiable ℂ F :=
    DirichletCharacter.differentiable_LFunction (ComplexQuarticTableReading.character_ne_principal m hm)
  have inside : Complex.reProdIm (Set.uIcc a.re b.re) (Set.uIcc a.im b.im) ⊆
      {z | InBox L H z} := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have h₁ := (Set.uIcc_subset_Icc ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ : Set.uIcc a.re b.re ⊆ Set.Icc (left L) 4) hz.1
    have h₂ := (Set.uIcc_subset_Icc (abs_le.1 ha.2.2) (abs_le.1 hb.2.2) : Set.uIcc a.im b.im ⊆ Set.Icc (-(H : ℝ)) H) hz.2
    exact ⟨h₁.1,h₁.2,abs_le.2 h₂⟩
  refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun z => K z * (deriv F z / F z)) a b ?_
  refine hK.mul (hf.deriv.differentiableOn.div hf.differentiableOn ?_)
  intro z hz
  exact (LFunction_box_margin m L H D hm hL hD hc (inside hz)).2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticBoxCover
