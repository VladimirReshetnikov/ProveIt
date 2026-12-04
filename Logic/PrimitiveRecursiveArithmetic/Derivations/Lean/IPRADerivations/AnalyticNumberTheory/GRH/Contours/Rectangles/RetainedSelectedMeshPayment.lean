import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleMeshCap

/-! # Payment of the signed quadrature's mesh allowance by integer terms -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedMeshPayment

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_add eval_mul eval_pw eval_succ eval_two eval_monus eval_zero)
open StandardGaussianFiniteFolds (eval_numeral)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots)
open RetainedSelectedRectangleVerifier (errorBudgets samplingPrecision)
open RetainedRectangleMeshCap (sizeBase rightReciprocalCap right_slope_le_cap)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator read_selected_mesh)
open RetainedRightContourIntegration (errorNumerators)
open scoped BigOperators

variable {n : ℕ}

/-- The combined horizontal mesh numerator, with `B` bounding inverse
height clearance and the selected absolute height at least `y+h+1`. -/
def horizontalNumerator (y h R B : PTm n) : PTm n :=
  num 32*pw (sizeBase y h) two*length R*pw B two

/-- The left mesh numerator with `D` bounding inverse real-part clearance. -/
def leftNumeratorBudget (y h J R D : PTm n) : PTm n :=
  num 288*succ J*pw (sizeBase y h) (num 3)*length R*pw D two

/-- The right mesh numerator uses the actual split code caps. -/
def rightNumerator (y h q ordinal J k H R : PTm n) : PTm n :=
  num 14*succ J*pw (sizeBase y h) (num 4)*length R*pw (rightReciprocalCap q ordinal J k H) two

/-- Primitive-recursive mesh numerator of the actual signed verifier. -/
def meshNumerator (y h q ordinal J k H B D : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  horizontalNumerator y h R B+leftNumeratorBudget y h J R D+rightNumerator y h q ordinal J k H R

theorem kernel_power_bounds (y h : ℕ) :
    let Y := (y+h : ℕ)
    let Z := (Y : ℝ)+1
    ((Y : ℝ)^3+(y : ℝ)^3 ≤ 2*Z^3) ∧ ((Y : ℝ)^4+(y : ℝ)^4 ≤ 2*Z^4) := by
  let Y := y+h
  let Z := (Y : ℝ)+1
  have hyY : (y : ℝ) ≤ Y := by exact_mod_cast (Nat.le_add_right y h)
  have hYZ : (Y : ℝ) ≤ Z := le_add_of_nonneg_right zero_le_one
  have p (k : ℕ) : (Y : ℝ)^k+(y : ℝ)^k ≤ 2*Z^k :=
    (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) hYZ k)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hyY.trans hYZ) k)).trans_eq (by ring)
  exact ⟨p 3,p 4⟩

private theorem horizontal_kernel_bounds (y h : ℕ) (hh : 0 < h) (t : ℝ)
    (ht : (((y+h : ℕ) : ℝ)+1) ≤ |t|) :
    let Z := ((y+h : ℕ) : ℝ)+1
    RetainedHorizontalContourPoleQuadrature.kernelSlope y h t ≤ 6*Z^2 ∧
      RetainedHorizontalContourPoleQuadrature.kernelCap y h t ≤ 2*Z^2 := by
  let Y := y+h
  let Z := (Y : ℝ)+1
  have hz : 1 ≤ Z := by dsimp only [Z]; linarith only [Nat.cast_nonneg (α := ℝ) Y]
  have hz₀ : 0 < Z := zero_lt_one.trans_le hz
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨h3,h4⟩ := kernel_power_bounds y h
  have q3 : ((Y : ℝ)^3+(y : ℝ)^3)/|t|^3 ≤ 2 := by
    calc
      _ ≤ (2*Z^3)/Z^3 := div_le_div₀ (by positivity) h3 (by positivity)
         (pow_le_pow_left₀ hz₀.le ht 3)
      _ = _ := by field_simp
  have q4 : ((Y : ℝ)^4+(y : ℝ)^4)/|t|^2 ≤ 2*Z^2 := by
    calc
      _ ≤ (2*Z^4)/Z^2 := div_le_div₀ (by positivity) h4 (by positivity)
         (pow_le_pow_left₀ hz₀.le ht 2)
      _ = _ := by field_simp
  have q2 : ((Y : ℝ)^3+(y : ℝ)^3)/|t|^2 ≤ 2*Z := by
    calc
      _ ≤ (2*Z^3)/Z^2 := div_le_div₀ (by positivity) h3 (by positivity)
         (pow_le_pow_left₀ hz₀.le ht 2)
      _ = _ := by field_simp
  have hz2 : 1 ≤ Z^2 := one_le_pow₀ hz
  have hZZ := pow_le_pow_right₀ hz (by decide : 1 ≤ 2)
  rw [pow_one] at hZZ
  constructor
  · change (((Y : ℝ)^4+(y : ℝ)^4)/|t|^2+2*((Y : ℝ)^3+(y : ℝ)^3)/|t|^3)/(h : ℝ) ≤ 6*Z^2
    refine (div_le_self (by positivity) hh₁).trans ?_
    rw [show 2*((Y : ℝ)^3+(y : ℝ)^3)/|t|^3 = 2*(((Y : ℝ)^3+(y : ℝ)^3)/|t|^3) by ring]
    linarith only [q3,q4,hz2]
  · change ((Y : ℝ)^3+(y : ℝ)^3)/((h : ℝ)*|t|^2) ≤ 2*Z^2
    rw [_root_.mul_comm (h : ℝ),← div_div]
    exact (div_le_self (by positivity) hh₁).trans (q2.trans (mul_le_mul_of_nonneg_left hZZ (by norm_num)))

private theorem left_kernel_bounds (y h : ℕ) (hh : 0 < h) :
    let Z := ((y+h : ℕ) : ℝ)+1
    RetainedLeftContourKernel.kernelSlope y h ≤ 128*Z^3 ∧ RetainedLeftContourKernel.kernelCap y h ≤ 16*Z^3 := by
  let Y := y+h
  let Z := (Y : ℝ)+1
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have cap : RetainedLeftContourKernel.kernelCap y h ≤ 16*Z^3 := by
    unfold RetainedLeftContourKernel.kernelCap
    refine (div_le_self (by positivity) hh₁).trans ?_
    exact (mul_le_mul_of_nonneg_left (kernel_power_bounds y h).1 (by norm_num)).trans_eq (by ring)
  exact ⟨(mul_le_mul_of_nonneg_left cap (by norm_num)).trans_eq (by ring),cap⟩

private theorem weighted_slope_bound (d b η M C m c : ℝ) (hd : 0 ≤ d) (hb : 1 ≤ b)
    (hη : 0 < η) (hpay : 1/η ≤ b) (hm : M ≤ m) (hc : C ≤ c) (hm₀ : 0 ≤ m) (hc₀ : 0 ≤ c) :
    M*(d/η)+C*(d/η^2) ≤ (m+c)*d*b^2 := by
  have h₁ : 0 ≤ 1/η := by positivity
  have b₂ : b ≤ b^2 := by
    have p := pow_le_pow_right₀ hb (by decide : 1 ≤ 2)
    simpa only [pow_one] using p
  have p₁ : d/η ≤ d*b^2 :=
    (show d/η = d*(1/η) by ring).le.trans (mul_le_mul_of_nonneg_left (hpay.trans b₂) hd)
  have p₂ : d/η^2 ≤ d*b^2 := by
    rw [show d/η^2 = d*(1/η)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ hpay 2) hd
  exact (add_le_add (mul_le_mul hm p₁ (div_nonneg hd hη.le) hm₀)
    (mul_le_mul hc p₂ (div_nonneg hd (sq_nonneg _)) hc₀)).trans_eq (by ring)

/-- A single primitive-recursive certificate bounds the sum of the
actual four quadrature mesh costs. The horizontal estimate uses the
report's lower height, and the left estimate uses its certified gap. -/
theorem mesh_bound (y h q ordinal J k H S L U A B D : PTm n) (e : Fin n → ℕ) (t η : ℝ)
    (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hA : 0 < termValue A e) (hB : 0 < termValue B e) (hD : 0 < termValue D e)
    (ht : t = (termValue U e : ℝ)/termValue S e)
    (ht₁ : (termValue (sizeBase y h) e : ℝ) ≤ t) (ht₂ : t ≤ (termValue J e : ℝ)+1)
    (hη : 0 < η) (hηD : 1/η ≤ (termValue D e : ℝ)) :
    (errorBudgets y h q ordinal J k H S L U A B e t η).1 ≤
      (termValue (meshNumerator y h q ordinal J k H B D) e : ℝ)/termValue S e := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let d := (termValue (length R) e : ℝ)
  let s := (termValue S e : ℝ)
  let u := (termValue U e : ℝ)
  let y₀ := termValue y e
  let h₀ := termValue h e
  let Y := y₀+h₀
  let Z := (Y : ℝ)+1
  let J₁ := (termValue J e : ℝ)+1
  let bH := (termValue B e : ℝ)
  let bL := (termValue D e : ℝ)
  let bR := (termValue (rightReciprocalCap q ordinal J k H) e : ℝ)
  let nH := (termValue (RetainedHorizontalContourGeometry.rowCount S L) e : ℝ)
  let ηH := (termValue A e : ℝ)/bH
  let slopeH := fun v => RetainedHorizontalContourPoleQuadrature.kernelSlope y₀ h₀ v*(d/ηH)+
    RetainedHorizontalContourPoleQuadrature.kernelCap y₀ h₀ v*(d/ηH^2)
  let slopeL := RetainedLeftContourKernel.kernelSlope y₀ h₀*(d/η)+RetainedLeftContourKernel.kernelCap y₀ h₀*(d/η^2)
  let slopeR := (errorNumerators y h q ordinal J k H e).1
  have hZ : (termValue (sizeBase y h) e : ℝ) = Z := by
    simp only [Z,sizeBase,eval_succ,eval_add,Nat.cast_add,Nat.cast_one,Y,y₀,h₀]
  have hs : 0 < s := Nat.cast_pos.2 hS
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hz₀ : 0 ≤ Z := by dsimp only [Z]; positivity
  have ht₀ : 0 ≤ t := hz₀.trans (hZ ▸ ht₁)
  have hηH : 0 < ηH := div_pos (Nat.cast_pos.2 hA) (Nat.cast_pos.2 hB)
  have ha₁ : (1 : ℝ) ≤ termValue A e := by exact_mod_cast hA
  have hpay : 1/ηH ≤ bH := by
    dsimp only [ηH]
    rw [one_div_div]
    exact div_le_self (Nat.cast_nonneg _) ha₁
  have bH₁ : 1 ≤ bH := Nat.one_le_cast.2 hB
  have bL₁ : 1 ≤ bL := Nat.one_le_cast.2 hD
  have hN : nH ≤ 2*s := by
    dsimp only [nH,s,RetainedHorizontalContourGeometry.rowCount]
    rw [eval_monus,eval_mul,eval_two]
    exact_mod_cast (Nat.sub_le (2*termValue S e) (termValue L e))
  have top (v : ℝ) (hv : Z ≤ |v|) : slopeH v ≤ 8*Z^2*d*bH^2 := by
    obtain ⟨h₁,h₂⟩ := horizontal_kernel_bounds y₀ h₀ hh v hv
    exact (weighted_slope_bound d bH ηH _ _ (6*Z^2) (2*Z^2) hd bH₁ hηH hpay h₁ h₂
      (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))).trans_eq (by ring)
  have both : slopeH (-t)/s^2+slopeH t/s^2 ≤ 16*Z^2*d*bH^2/s^2 := by
    have hv : Z ≤ |t| := by rw [abs_of_nonneg ht₀]; exact hZ ▸ ht₁
    have h₁ := div_le_div_of_nonneg_right (top (-t) (by simpa only [abs_neg] using hv)) (sq_nonneg s)
    have h₂ := div_le_div_of_nonneg_right (top t hv) (sq_nonneg s)
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have Hbound : nH*(slopeH (-t)/s^2+slopeH t/s^2) ≤ 32*Z^2*d*bH^2/s := by
    have nn : 0 ≤ 16*Z^2*d*bH^2/s^2 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hd) (sq_nonneg _)) (sq_nonneg _)
    have bound := (mul_le_mul_of_nonneg_left both (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hN nn)
    exact bound.trans_eq (by field_simp; ring)
  have Ls : slopeL ≤ 144*Z^3*d*bL^2 := by
    obtain ⟨h₁,h₂⟩ := left_kernel_bounds y₀ h₀ hh
    exact (weighted_slope_bound d bL η _ _ (128*Z^3) (16*Z^3) hd bL₁ hη hηD h₁ h₂
      (mul_nonneg (by norm_num) (pow_nonneg hz₀ _)) (mul_nonneg (by norm_num) (pow_nonneg hz₀ _))).trans_eq (by ring)
  have Rs : slopeR ≤ 7*Z^4*d*bR^2 := by
    have bound := right_slope_le_cap y h q ordinal J k H e hh
    simpa only [hZ] using bound
  have left_nonneg : 0 ≤ 144*Z^3*d*bL^2/s :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz₀ _)) hd) (sq_nonneg _)) hs.le
  have right_nonneg : 0 ≤ 7*Z^4*d*bR^2/s :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hz₀ _)) hd) (sq_nonneg _)) hs.le
  have two_nonneg : (0 : ℝ) ≤ 2 := by norm_num
  have Lbound : (2*u)*(slopeL/s^2) ≤ 288*J₁*Z^3*d*bL^2/s := by
    have eq : (2*u)*(slopeL/s^2) = (2*t)*(slopeL/s) := by rw [ht]; change (2*u)*(slopeL/s^2) = (2*(u/s))*(slopeL/s); ring
    rw [eq]
    exact ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Ls hs.le) (mul_nonneg two_nonneg ht₀)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ two_nonneg) left_nonneg)).trans_eq (by ring)
  have Rbound : (2*t)*(slopeR/s) ≤ 14*J₁*Z^4*d*bR^2/s :=
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Rs hs.le) (mul_nonneg two_nonneg ht₀)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ two_nonneg) right_nonneg)).trans_eq (by ring)
  change nH*(slopeH (-t)/s^2+slopeH t/s^2)+(2*t)*(slopeR/s)+(2*u)*(slopeL/s^2) ≤ _
  refine (add_le_add (add_le_add Hbound Rbound) Lbound).trans_eq ?_
  simp only [meshNumerator,horizontalNumerator,leftNumeratorBudget,rightNumerator,eval_add,eval_mul,
    eval_succ,eval_pw,eval_zero,eval_numeral,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,hZ]
  dsimp only [s,d,J₁,bH,bL,bR,R,T]
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedMeshPayment
