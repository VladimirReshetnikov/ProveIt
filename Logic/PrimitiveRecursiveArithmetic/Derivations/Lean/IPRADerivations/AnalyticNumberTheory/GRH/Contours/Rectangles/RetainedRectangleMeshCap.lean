import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedRectangleVerifier

/-! # Primitive recursive caps for the original right-side root margin -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectangleMeshCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_add eval_mul eval_sumF eval_inst2 eval_pw eval_succ holds_le)
open StandardGaussian (readGaussian readGaussian_represented readInteger)
open StandardGaussianFiniteFolds (eval_numeral)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open ComplexLogarithmRemainder (re im)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open QuarticTaylorCoefficientReading (eval_anchor)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots leading)
open RetainedRightContourIntegration (errorNumerators)
open RetainedRectangleRootSelection (physicalRoot)
open scoped BigOperators

variable {n : ℕ}

/-- A natural upper certificate from the four exact signed-coordinate
numerators. The common raw denominator is at least one. -/
def coordinateCap (r : PTm n) : PTm n :=
  let w := rawGaussian r
  ((re w).pos+(re w).neg)+((im w).pos+(im w).neg)

ipra_subst coordinateCap [ComplexLogarithmRemainder.re,ComplexLogarithmRemainder.im,
  GaussianRationalL1.subst_rawGaussian]

theorem read_coordinate_cap (r : PTm n) (e : Fin n → ℕ) :
    ‖readGaussian r e‖ ≤ (termValue (coordinateCap r) e : ℝ) := by
  let w := rawGaussian r
  let D := rawDen r
  have hp : 0 < termValue D e := (holds_le _ _ e).1
    (naturalTerms_sound (raw_den_positive (Γ := []) r) e (by simp))
  have hd : (1 : ℝ) ≤ termValue D e := by exact_mod_cast hp
  have code := readGaussian_represented r w D e (raw_represents r) hp
  have rx := congrArg Complex.re code
  have ry := congrArg Complex.im code
  have bound (u : ZT n) : |readInteger u e/(termValue D e : ℝ)| ≤
      (termValue u.pos e : ℝ)+termValue u.neg e := by
    rw [abs_div,abs_of_nonneg (zero_le_one.trans hd),readInteger]
    refine (div_le_self (abs_nonneg _) hd).trans ((abs_sub _ _).trans_eq ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
  have hr := bound (re w)
  have hi := bound (im w)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [rx,ry]
  simpa only [w,coordinateCap,eval_add,Nat.cast_add] using add_le_add hr hi

private def rootCapBody : PTm 2 := coordinateCap (entry (var 1) (var 0))

private def rootCapSum (R : PTm n) : PTm n := ap2 (sumF rootCapBody) (length R) R

private theorem read_root_cap_sum (R : PTm n) (e : Fin n → ℕ) :
    termValue (rootCapSum R) e = ∑ i ∈ Finset.range (termValue (length R) e),
      termValue (coordinateCap (entry R (num i))) e := by
  rw [rootCapSum,eval_sumF]
  apply Finset.sum_congr rfl
  intro i _
  have shape : inst2 rootCapBody (num i) R = coordinateCap (entry R (num i)) := by
    simp only [rootCapBody,inst2,subst_coordinateCap,subst_entry,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← shape,eval_inst2,eval_numeral]

/-- An integer upper certificate for the precise product cap used by
`RetainedRightContourIntegration.errorNumerators`. -/
def rightRootCap (q ordinal J k H : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  num 3+H+coordinateCap (leading (sndT T) q (fstT T) J k)+length R*anchor J+rootCapSum R

/-- Reciprocal clearance parameter obtained from the actual Gaussian codes. -/
def rightReciprocalCap (q ordinal J k H : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  num 8*pw (rightRootCap q ordinal J k H) (succ (length R))

/-- The real cap in the right balance and its inverse-clearance integer. -/
theorem read_right_cap (q ordinal J k H : PTm n) (e : Fin n → ℕ) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let α := fun i => physicalRoot (entry R (num i)) J e
    let b := readGaussian (leading (sndT T) q (fstT T) J k) e
    let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ Finset.range (termValue (length R) e), ‖α i‖)
    let K := (termValue (rightReciprocalCap q ordinal J k H) e : ℝ)
    1 ≤ M ∧ 8*M^(termValue (length R) e+1) ≤ K := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let ids := Finset.range (termValue (length R) e)
  let a := QuarticTaylorApproximation.anchor (termValue J e)
  let α := fun i => physicalRoot (entry R (num i)) J e
  let g := leading (sndT T) q (fstT T) J k
  let b := readGaussian g e
  let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
  have roots_bound : (∑ i ∈ ids, ‖α i‖) ≤ (termValue (rootCapSum R) e : ℝ)+(termValue (length R) e : ℝ)*a := by
    have h (i : ℕ) : ‖α i‖ ≤ (termValue (coordinateCap (entry R (num i))) e : ℝ)+a := by
      have hb := (norm_add_le (readGaussian (entry R (num i)) e) (a : ℂ)).trans
        (add_le_add (read_coordinate_cap (entry R (num i)) e) (le_of_eq (Complex.norm_natCast a)))
      exact hb
    have step := Finset.sum_le_sum (s := ids) (fun i _ => h i)
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range] at step
    simpa only [read_root_cap_sum,Nat.cast_sum,ids] using step
  have lead_bound := read_coordinate_cap g e
  have hsum : 0 ≤ ∑ i ∈ ids, ‖α i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have atLeastOne : 1 ≤ M := by dsimp only [M]; linarith only [hsum,norm_nonneg b,Nat.cast_nonneg (α := ℝ) (termValue H e)]
  have cap : M ≤ (termValue (rightRootCap q ordinal J k H) e : ℝ) := by
    change M ≤ (termValue (num 3+H+coordinateCap g+length R*anchor J+rootCapSum R) e : ℝ)
    simp only [M,eval_add,eval_numeral,eval_mul,eval_anchor,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [lead_bound,roots_bound]
  have power := pow_le_pow_left₀ (zero_le_one.trans atLeastOne) cap (termValue (length R) e+1)
  refine ⟨atLeastOne,?_⟩
  change 8*M^(termValue (length R) e+1) ≤
    (termValue (num 8*pw (rightRootCap q ordinal J k H) (succ (length R))) e : ℝ)
  simp only [eval_mul,eval_numeral,eval_pw,eval_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left power (by norm_num)

/-- The geometric mesh and kernel budgets share the base `y+h+1`. -/
def sizeBase (y h : PTm n) : PTm n := succ (y+h)

set_option maxRecDepth 1920 in
set_option maxHeartbeats 320000 in
theorem right_slope_le_cap (y h q ordinal J k H : PTm n) (e : Fin n → ℕ) (hh : 0 < termValue h e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let Z := (termValue (sizeBase y h) e : ℝ)
    let K := (termValue (rightReciprocalCap q ordinal J k H) e : ℝ)
    (errorNumerators y h q ordinal J k H e).1 ≤ 7*Z^4*(termValue (length R) e : ℝ)*K^2 := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let d := termValue (length R) e
  let y₀ := termValue y e
  let h₀ := termValue h e
  let Y := y₀+h₀
  let Z := (termValue (sizeBase y h) e : ℝ)
  let α := fun i => physicalRoot (entry R (num i)) J e
  let b := readGaussian (leading (sndT T) q (fstT T) J k) e
  let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ Finset.range d, ‖α i‖)
  let V := 8*M^(d+1)
  let K := (termValue (rightReciprocalCap q ordinal J k H) e : ℝ)
  obtain ⟨hM,hVK⟩ := read_right_cap q ordinal J k H e
  change 1 ≤ M at hM
  change V ≤ K at hVK
  have hV : 1 ≤ V := (by norm_num : (1 : ℝ) ≤ 8*1).trans
    (mul_le_mul_of_nonneg_left (one_le_pow₀ hM) (by norm_num))
  have hK : 1 ≤ K := hV.trans hVK
  have Zread : Z = (Y : ℝ)+1 := by simp only [Z,sizeBase,eval_succ,eval_add,Nat.cast_add,Nat.cast_one,Y,y₀,h₀]
  have hZ : 1 ≤ Z := by rw [Zread]; linarith only [Nat.cast_nonneg (α := ℝ) Y]
  have hYZ : (Y : ℝ) ≤ Z := by rw [Zread]; linarith
  have hyY : (y₀ : ℝ) ≤ Y := by exact_mod_cast (Nat.le_add_right y₀ h₀)
  have hyZ : (y₀ : ℝ) ≤ Z := hyY.trans hYZ
  have hh₁ : (1 : ℝ) ≤ h₀ := by exact_mod_cast hh
  have h₄ : (Y : ℝ)^4+(y₀ : ℝ)^4 ≤ 2*Z^4 := by
    have s := add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) hYZ 4)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hyZ 4)
    linarith only [s]
  have h₂ : (Y : ℝ)^2 ≤ Z^4 := by
    have q := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Y) hYZ 2
    exact q.trans (pow_le_pow_right₀ hZ (by decide : 2 ≤ 4))
  have hn : 0 ≤ 3*((Y : ℝ)^4+(y₀ : ℝ)^4) :=
    mul_nonneg (by norm_num) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))
  have c₁ : 3*((Y : ℝ)^4+(y₀ : ℝ)^4)/(h₀ : ℝ) ≤ 6*Z^4 :=
    (div_le_self hn hh₁).trans ((mul_le_mul_of_nonneg_left h₄ (by norm_num)).trans_eq (by ring))
  have V₂ : V^2 ≤ K^2 := pow_le_pow_left₀ (zero_le_one.trans hV) hVK 2
  have K₂ : K ≤ K^2 := by simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ 2)
  have first : (3*((Y : ℝ)^4+(y₀ : ℝ)^4)/(h₀ : ℝ))*((d : ℝ)*V) ≤ 6*Z^4*((d : ℝ)*K^2) :=
    mul_le_mul c₁ (mul_le_mul_of_nonneg_left (hVK.trans K₂) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hV))
      (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hZ) _))
  have second : (Y : ℝ)^2*((d : ℝ)*V^2) ≤ Z^4*((d : ℝ)*K^2) :=
    mul_le_mul h₂ (mul_le_mul_of_nonneg_left V₂ (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_nonneg (zero_le_one.trans hZ) _)
  have shape : (errorNumerators y h q ordinal J k H e).1 =
      (3*((Y : ℝ)^4+(y₀ : ℝ)^4)/(h₀ : ℝ))*((d : ℝ)*V)+(Y : ℝ)^2*((d : ℝ)*V^2) := by
    simp only [errorNumerators,T,R,d,Y,y₀,h₀,V,M,α,b,physicalRoot,Finset.card_range,one_div,inv_pow,div_inv_eq_mul]
  rw [shape]
  exact (add_le_add first second).trans_eq (by ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectangleMeshCap
