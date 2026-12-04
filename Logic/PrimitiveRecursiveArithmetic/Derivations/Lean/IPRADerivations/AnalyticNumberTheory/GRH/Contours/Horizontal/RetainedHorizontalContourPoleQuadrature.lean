import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourPoleQuadrature
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Explicit horizontal kernel and returned-pole quadrature bounds -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourPoleQuadrature

open Set
open OneSidedHorizontalError (smoothingKernel)
open RetainedRightContourPoleQuadrature (mul_difference inv_difference inv_cap)
open scoped BigOperators Interval

private noncomputable def line (T x : ℝ) : ℂ := (x : ℂ)+(T : ℂ)*Complex.I

private theorem line_eq (T x : ℝ) : line T x = ⟨x,T⟩ := by
  apply Complex.ext <;> simp [line,Complex.mul_re,Complex.mul_im]

private theorem line_diff_norm (T x u : ℝ) : ‖line T x-line T u‖ = |x-u| := by
  rw [show line T x-line T u = ((x-u : ℝ) : ℂ) by simp only [line,Complex.ofReal_sub]; ring,
    Complex.norm_real,Real.norm_eq_abs]

private noncomputable def power (N : ℕ) (T x : ℝ) : ℂ := (N : ℂ)^(line T x+1)

private theorem power_cap (N : ℕ) (hN : 0 < N) (T x : ℝ) (hx : x ≤ 2) :
    ‖power N T x‖ ≤ (N : ℝ)^3 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hre : (line T x+1).re = x+1 := by rw [line_eq]; simp [Complex.add_re]
  rw [power,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hn,hre]
  exact (Real.rpow_le_rpow_of_exponent_le hn₁ (show x+1 ≤ (3 : ℝ) by linarith)).trans_eq
    (Real.rpow_natCast _ 3)

private theorem power_change (N : ℕ) (hN : 0 < N) (T x u : ℝ)
    (hx : x ∈ Icc 0 2) (hu : u ∈ Icc 0 2) :
    ‖power N T x-power N T u‖ ≤ (N : ℝ)^4*|x-u| := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hn' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd (v : ℝ) : HasDerivAt (power N T) (power N T v*Complex.log (N : ℂ)) v := by
    have a : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 v := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using! Complex.ofRealCLM.hasDerivAt (x := v)
    have c := (((a.add_const ((T : ℂ)*Complex.I)).add_const (1 : ℂ)).const_mul
      (Complex.log (N : ℂ))).cexp
    have eq : power N T = fun x : ℝ => Complex.exp (Complex.log (N : ℂ)*((x : ℂ)+(T : ℂ)*Complex.I+1)) := by
      funext x
      rw [power,Complex.cpow_def_of_ne_zero hn,line]
    rw [eq]
    simpa only [mul_one] using c
  have hlog : ‖Complex.log (N : ℂ)‖ ≤ (N : ℝ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_log hn'.le,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hn₁)]
    linarith [Real.log_le_sub_one_of_pos hn']
  have cap (v : ℝ) (hv : v ∈ Icc 0 2) :
      ‖power N T v*Complex.log (N : ℂ)‖ ≤ (N : ℝ)^4 := by
    rw [norm_mul]
    exact (mul_le_mul (power_cap N hN T v hv.2) hlog (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hd v).hasDerivWithinAt) cap hu hx

private noncomputable def reciprocalPair (T x : ℝ) : ℂ := (line T x)⁻¹*(line T x+1)⁻¹

private theorem line_lower (T x : ℝ) :
    |T| ≤ ‖line T x‖ ∧ |T| ≤ ‖line T x+1‖ := by
  rw [line_eq]
  refine ⟨Complex.abs_im_le_norm (⟨x,T⟩ : ℂ),?_⟩
  simpa only [Complex.add_im,Complex.one_im,_root_.add_zero] using Complex.abs_im_le_norm ((⟨x,T⟩ : ℂ)+1)

private theorem reciprocal_caps (T x : ℝ) (hT : T ≠ 0) :
    ‖(line T x)⁻¹‖ ≤ 1/|T| ∧ ‖(line T x+1)⁻¹‖ ≤ 1/|T| :=
  ⟨inv_cap _ _ (abs_pos.2 hT) (line_lower T x).1,inv_cap _ _ (abs_pos.2 hT) (line_lower T x).2⟩

private theorem reciprocal_pair_cap (T x : ℝ) (hT : T ≠ 0) :
    ‖reciprocalPair T x‖ ≤ 1/(|T|^2) := by
  rw [reciprocalPair,norm_mul]
  have h := reciprocal_caps T x hT
  exact (mul_le_mul h.1 h.2 (norm_nonneg _) (by positivity)).trans_eq
    (by rw [pow_two,one_div_mul_one_div])

private theorem reciprocal_pair_change (T x u : ℝ) (hT : T ≠ 0) :
    ‖reciprocalPair T x-reciprocalPair T u‖ ≤ (2/(|T|^3))*|x-u| := by
  have ht := abs_pos.2 hT
  have a := inv_difference (line T x) (line T u) _ ht (line_lower T x).1 (line_lower T u).1
  have b := inv_difference (line T x+1) (line T u+1) _ ht (line_lower T x).2 (line_lower T u).2
  rw [line_diff_norm] at a
  rw [show line T x+1-(line T u+1) = line T x-line T u by ring,line_diff_norm] at b
  calc
    _ ≤ ‖(line T x)⁻¹-(line T u)⁻¹‖*‖(line T x+1)⁻¹‖+
      ‖(line T u)⁻¹‖*‖(line T x+1)⁻¹-(line T u+1)⁻¹‖ := mul_difference _ _ _ _
    _ ≤ (|x-u|/(|T|^2))*(1/|T|)+(1/|T|)*(|x-u|/(|T|^2)) := add_le_add
      (mul_le_mul a (reciprocal_caps T x hT).2 (norm_nonneg _) (by positivity))
      (mul_le_mul (reciprocal_caps T u hT).1 b (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem kernel_split (y h : ℕ) (T x : ℝ) :
    smoothingKernel y (y+h : ℕ) h (line T x) =
      ((power (y+h) T x-power y T x)*reciprocalPair T x)/(h : ℂ) := by
  simp only [smoothingKernel,power,reciprocalPair,Complex.ofReal_natCast,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Kernel amplitude on one complete horizontal edge. -/
noncomputable def kernelCap (y h : ℕ) (T : ℝ) : ℝ :=
  (((y+h : ℕ) : ℝ)^3+(y : ℝ)^3)/((h : ℝ)*|T|^2)

/-- Kernel modulus in the real abscissa, for either sign of the height. -/
noncomputable def kernelSlope (y h : ℕ) (T : ℝ) : ℝ :=
  ((((y+h : ℕ) : ℝ)^4+(y : ℝ)^4)/|T|^2+
    2*(((y+h : ℕ) : ℝ)^3+(y : ℝ)^3)/|T|^3)/(h : ℝ)

theorem kernel_cap (y h : ℕ) (hy : 0 < y) (T x : ℝ) (hT : T ≠ 0) (hx : x ≤ 2) :
    ‖smoothingKernel y (y+h : ℕ) h ⟨x,T⟩‖ ≤ kernelCap y h T := by
  rw [← line_eq,kernel_split,norm_div,norm_mul,Complex.norm_natCast]
  have hY := Nat.add_pos_left hy h
  have cap := (norm_sub_le (power (y+h) T x) (power y T x)).trans
    (add_le_add (power_cap _ hY T x hx) (power_cap _ hy T x hx))
  calc
    _ ≤ ((((y+h : ℕ) : ℝ)^3+(y : ℝ)^3)*(1/|T|^2))/(h : ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul cap (reciprocal_pair_cap T x hT) (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by dsimp only [kernelCap]; ring

theorem kernel_change (y h : ℕ) (hy : 0 < y) (T x u : ℝ) (hT : T ≠ 0)
    (hx : x ∈ Icc 0 2) (hu : u ∈ Icc 0 2) :
    ‖smoothingKernel y (y+h : ℕ) h ⟨x,T⟩-smoothingKernel y (y+h : ℕ) h ⟨u,T⟩‖ ≤
      kernelSlope y h T*|x-u| := by
  let Y := y+h
  let A := fun v => power Y T v-power y T v
  have hY : 0 < Y := Nat.add_pos_left hy h
  have c : ‖A u‖ ≤ (Y : ℝ)^3+(y : ℝ)^3 :=
    (norm_sub_le _ _).trans (add_le_add (power_cap Y hY T u hu.2) (power_cap y hy T u hu.2))
  have a : ‖A x-A u‖ ≤ ((Y : ℝ)^4+(y : ℝ)^4)*|x-u| := by
    rw [show A x-A u = (power Y T x-power Y T u)-(power y T x-power y T u) by dsimp only [A]; ring]
    exact (norm_sub_le _ _).trans ((add_le_add (power_change Y hY T x u hx hu)
      (power_change y hy T x u hx hu)).trans_eq (by ring))
  rw [← line_eq,← line_eq,kernel_split,kernel_split,← sub_div,norm_div,Complex.norm_natCast]
  calc
    _ ≤ (‖A x-A u‖*‖reciprocalPair T x‖+‖A u‖*‖reciprocalPair T x-reciprocalPair T u‖)/(h : ℝ) :=
      div_le_div_of_nonneg_right (mul_difference _ _ _ _) (by positivity)
    _ ≤ ((((Y : ℝ)^4+(y : ℝ)^4)*|x-u|) *(1/|T|^2)+
        ((Y : ℝ)^3+(y : ℝ)^3)*((2/|T|^3)*|x-u|))/(h : ℝ) :=
      div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul a (reciprocal_pair_cap T x hT) (norm_nonneg _) (by positivity))
          (mul_le_mul c (reciprocal_pair_change T x u hT) (norm_nonneg _) (by positivity))) (by positivity)
    _ = _ := by dsimp only [Y,kernelSlope]; ring


open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_le eval_mul eval_two)
open StandardGaussian (readGaussian)
open ComplexQuarticTableReading (imaginaryArgument)
open RetainedHorizontalContourFoldReading (horizontalPoleSum sampledHorizontal read_retained_horizontal_quotientFold)
open RetainedHorizontalContourQuadrature (sampled_horizontal_error)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourFold (queryRows weightRows)
open RetainedRightContourRootSum (quotientFold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem root_distance (R J a b S : PTm n) (e : Fin n → ℕ) (x η : ℝ) (i : ℕ)
    (h : η ≤ |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
      (readGaussian (entry R (num i)) e).im|) :
    let T := imaginaryArgument (termValue a e) (termValue b e) (termValue S e)
    let A := QuarticTaylorApproximation.anchor (termValue J e)
    η ≤ ‖line T x-(readGaussian (entry R (num i)) e+(A : ℂ))‖ := by
  dsimp only
  rw [line_eq]
  apply h.trans
  simpa only [Complex.sub_im,Complex.add_im,Complex.natCast_im,_root_.add_zero] using
    Complex.abs_im_le_norm
      ((⟨x,imaginaryArgument (termValue a e) (termValue b e) (termValue S e)⟩ : ℂ)-
        (readGaussian (entry R (num i)) e+(QuarticTaylorApproximation.anchor (termValue J e) : ℂ)))

theorem pole_cap (R J a b S : PTm n) (e : Fin n → ℕ) (x η : ℝ) (hη : 0 < η)
    (hc : ∀ i < termValue (length R) e,
      η ≤ |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
        (readGaussian (entry R (num i)) e).im|) :
    ‖horizontalPoleSum R J a b S e x‖ ≤ (termValue (length R) e : ℝ)/η := by
  let T := imaginaryArgument (termValue a e) (termValue b e) (termValue S e)
  let A := QuarticTaylorApproximation.anchor (termValue J e)
  let z := line T x
  let r := fun i => readGaussian (entry R (num i)) e+(A : ℂ)
  let N := termValue (length R) e
  have hline : (⟨x,T⟩ : ℂ) = z := (line_eq T x).symm
  change ‖∑ i ∈ Finset.range N, ((⟨x,T⟩ : ℂ)-r i)⁻¹‖ ≤ _
  rw [hline]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ‖(z-r i)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, 1/η := Finset.sum_le_sum fun i hi =>
      inv_cap _ _ hη (root_distance R J a b S e x η i (hc i (Finset.mem_range.1 hi)))
    _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv,N]

theorem pole_change (R J a b S : PTm n) (e : Fin n → ℕ) (x u η : ℝ) (hη : 0 < η)
    (hc : ∀ i < termValue (length R) e,
      η ≤ |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
        (readGaussian (entry R (num i)) e).im|) :
    ‖horizontalPoleSum R J a b S e x-horizontalPoleSum R J a b S e u‖ ≤
      ((termValue (length R) e : ℝ)/η^2)*|x-u| := by
  let T := imaginaryArgument (termValue a e) (termValue b e) (termValue S e)
  let A := QuarticTaylorApproximation.anchor (termValue J e)
  let r := fun i => readGaussian (entry R (num i)) e+(A : ℂ)
  let N := termValue (length R) e
  change ‖(∑ i ∈ Finset.range N, ((⟨x,T⟩ : ℂ)-r i)⁻¹)-
    ∑ i ∈ Finset.range N, ((⟨u,T⟩ : ℂ)-r i)⁻¹‖ ≤ _
  rw [← line_eq,← line_eq,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ‖(line T x-r i)⁻¹-(line T u-r i)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, |x-u|/η^2 := Finset.sum_le_sum fun i hi => by
      have h := hc i (Finset.mem_range.1 hi)
      simpa only [sub_sub_sub_cancel_right,line_diff_norm] using inv_difference _ _ _ hη
        (root_distance R J a b S e x η i h) (root_distance R J a b S e u η i h)
    _ = _ := by simp only [N,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

/-- The standard horizontal pole quadrature inherits explicit amplitude
and Lipschitz bounds from the absolute root clearance. -/
theorem sampled_horizontal_poles_error (p y h R J S L a b : PTm n) (e : Fin n → ℕ)
    (η : ℝ) (hη : 0 < η)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hL : termValue L e ≤ 2*termValue S e) (ht : termValue a e ≠ termValue b e)
    (hex : ∀ i < termValue (length R) e,
      η ≤ |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
        (readGaussian (entry R (num i)) e).im|) :
    let s := termValue S e
    let left := (termValue L e : ℝ)/s
    let t := imaginaryArgument (termValue a e) (termValue b e) s
    let N := termValue (rowCount S L) e
    let Y := termValue y e+termValue h e
    let g := horizontalPoleSum R J a b S e
    let F := fun x => smoothingKernel (termValue y e) Y (termValue h e) ⟨x,t⟩*g x
    let P := (termValue (length R) e : ℝ)/η
    let C := kernelSlope (termValue y e) (termValue h e) t*P+
      kernelCap (termValue y e) (termValue h e) t*((termValue (length R) e : ℝ)/η^2)
    ‖(∫ x in left..2, F x)-sampledHorizontal p y h S L a b e g‖ ≤
      (N : ℝ)*(C/(s : ℝ)^2+
        2*P*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          ((termValue h e : ℝ)*s*t^2*(2 : ℝ)^(termValue p e))) := by
  let s := termValue S e
  let left := (termValue L e : ℝ)/s
  let t := imaginaryArgument (termValue a e) (termValue b e) s
  let Y := termValue y e+termValue h e
  let K := fun x => smoothingKernel (termValue y e) Y (termValue h e) ⟨x,t⟩
  let g := horizontalPoleSum R J a b S e
  let F := fun x => K x*g x
  let P := (termValue (length R) e : ℝ)/η
  let c := kernelSlope (termValue y e) (termValue h e) t
  let d := kernelCap (termValue y e) (termValue h e) t
  let C := c*P+d*((termValue (length R) e : ℝ)/η^2)
  have ht' : t ≠ 0 := div_ne_zero (sub_ne_zero.2 (by exact_mod_cast ht)) (by positivity)
  have hc : 0 ≤ c := by dsimp only [c,kernelSlope]; positivity
  have hd : 0 ≤ d := by dsimp only [d,kernelCap]; positivity
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hc (div_nonneg (Nat.cast_nonneg _) hη.le))
    (mul_nonneg hd (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  have hleft : 0 ≤ left := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hg (x : ℝ) (_ : x ∈ Icc left 2) : ‖g x‖ ≤ P := pole_cap R J a b S e x η hη hex
  have lip (x : ℝ) (hx : x ∈ Icc left 2) (u : ℝ) (hu : u ∈ Icc left 2) :
      ‖F x-F u‖ ≤ C*|x-u| := by
    have hx' : x ∈ Icc 0 2 := ⟨hleft.trans hx.1,hx.2⟩
    have hu' : u ∈ Icc 0 2 := ⟨hleft.trans hu.1,hu.2⟩
    calc
      _ ≤ ‖K x-K u‖*‖g x‖+‖K u‖*‖g x-g u‖ := mul_difference _ _ _ _
      _ ≤ (c*|x-u|)*P+d*(((termValue (length R) e : ℝ)/η^2)*|x-u|) := add_le_add
        (mul_le_mul (kernel_change _ _ hy t x u ht' hx' hu') (hg x hx) (norm_nonneg _) (mul_nonneg hc (abs_nonneg _)))
        (mul_le_mul (kernel_cap _ _ hy t u ht' hu.2) (pole_change R J a b S e x u η hη hex)
          (norm_nonneg _) hd)
      _ = _ := by dsimp only [C]; ring
  have continuous : ContinuousOn F (Icc left 2) := by
    apply (show LipschitzOnWith ⟨C,hC⟩ F (Icc left 2) from ?_).continuousOn
    exact lipschitzOnWith_iff_dist_le_mul.2 (fun x hx u hu => by
      change dist (F x) (F u) ≤ C*dist x u
      simpa only [dist_eq_norm,Real.norm_eq_abs] using lip x hx u hu)
  exact sampled_horizontal_error p y h S L a b e g P C hy hh hS hL ht hC continuous lip hg

/-- The actual horizontal quotient fold approximates the smoothing
integral of the returned pole sum. The signed height clearance pays both
the pole amplitude and its variation along the exact edge. -/
theorem horizontal_quotient_error (p y h q ordinal J k S L a b A B : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (ht : termValue a e ≠ termValue b e)
    (hex : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, (termValue A e : ℝ)/termValue B e ≤
        |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
          (readGaussian (entry R (num i)) e).im|) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let s := termValue S e
    let left := (termValue L e : ℝ)/s
    let t := imaginaryArgument (termValue a e) (termValue b e) s
    let N := termValue (rowCount S L) e
    let Y := termValue y e+termValue h e
    let η := (termValue A e : ℝ)/termValue B e
    let F := fun x => smoothingKernel (termValue y e) Y (termValue h e) ⟨x,t⟩*
      horizontalPoleSum R J a b S e x
    let W := weightRows p y h S L a b
    let V := queryRows J S L a b
    let P := (termValue (length R) e : ℝ)/η
    let C := kernelSlope (termValue y e) (termValue h e) t*P+
      kernelCap (termValue y e) (termValue h e) t*((termValue (length R) e : ℝ)/η^2)
    ‖(∫ x in left..2, F x)-readGaussian (quotientFold (buffer q ordinal J k) V W (rowCount S L)) e‖ ≤
      (N : ℝ)*(C/(s : ℝ)^2+
        2*P*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          ((termValue h e : ℝ)*s*t^2*(2 : ℝ)^(termValue p e))) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let η := (termValue A e : ℝ)/termValue B e
  have hs' : 0 < termValue S e := (holds_le _ _ e).1 (naturalTerms_sound hS e valid)
  have ha' : 0 < termValue A e := (holds_le _ _ e).1 (naturalTerms_sound hA e valid)
  have hb' : 0 < termValue B e := (holds_le _ _ e).1 (naturalTerms_sound hB e valid)
  have hL' : termValue L e ≤ 2*termValue S e := by
    have h := (holds_le _ _ e).1 (naturalTerms_sound hL e valid)
    simpa only [eval_mul,eval_two] using h
  have hη : 0 < η := div_pos (by exact_mod_cast ha') (by exact_mod_cast hb')
  have quad := sampled_horizontal_poles_error p y h R J S L a b e η hη hy hh hs' hL' ht hex
  have read := read_retained_horizontal_quotientFold p y h q ordinal J k S L a b A B e valid hS hA hB hs hex
  dsimp only at read ⊢
  rw [read]
  exact quad

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourPoleQuadrature
