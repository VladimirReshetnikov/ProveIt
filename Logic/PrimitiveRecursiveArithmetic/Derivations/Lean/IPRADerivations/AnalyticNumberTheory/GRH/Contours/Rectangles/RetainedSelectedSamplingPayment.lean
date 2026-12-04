import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedMeshSchedule
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Integer payment of the sampling cost of the four-edge verifier -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedSamplingPayment

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_add eval_mul eval_pw eval_succ eval_two eval_monus)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots leading)
open RetainedRectangleRootSelection (physicalRoot crossingCount read_crossing_count)
open RetainedRectangleMeshCap (sizeBase rightReciprocalCap read_right_cap)
open RetainedSelectedMeshPayment (kernel_power_bounds)
open RetainedSelectedRectangleVerifier (errorBudgets)
open RetainedRightContourIntegration (errorNumerators)
open scoped BigOperators

variable {n : ℕ}

/-- One integer upper certificate for every sampling numerator in the
signed verifier. Its clearance data and returned split are fixed when
the common edge mesh is refined. -/
def samplingNumerator (y h q ordinal J k H B D : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let d := length R
  let Z := sizeBase y h
  let cubics := pw Z (num 3)
  let K := rightReciprocalCap q ordinal J k H
  num 16*Z*d*B+num 4*succ J*cubics*d*K+num 32*succ J*cubics*d*D+num 128*cubics*d

set_option maxRecDepth 1920 in
set_option maxHeartbeats 250000 in
/-- The phase numerator per unit length of the right side, paid from the
same reciprocal clearance certificate as its mesh cost. -/
theorem right_phase_le_cap (y h q ordinal J k H : PTm n) (e : Fin n → ℕ) (hh : 0 < termValue h e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let Z := (termValue (sizeBase y h) e : ℝ)
    let K := (termValue (rightReciprocalCap q ordinal J k H) e : ℝ)
    (errorNumerators y h q ordinal J k H e).2 ≤ 2*Z^3*(termValue (length R) e : ℝ)*K := by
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
  let C := (Y : ℝ)^3+(y₀ : ℝ)^3
  obtain ⟨hM,hVK⟩ := read_right_cap q ordinal J k H e
  change 1 ≤ M at hM
  change V ≤ K at hVK
  have hV : 0 ≤ V := mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hM) _)
  have hh₁ : (1 : ℝ) ≤ h₀ := Nat.one_le_cast.2 hh
  have hden : (1 : ℝ) ≤ 6*(h₀ : ℝ) := by linarith only [hh₁]
  have hC₀ : 0 ≤ C := add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hC : C ≤ 2*Z^3 := by
    simpa only [C,Z,sizeBase,eval_succ,eval_add,Nat.cast_add,Nat.cast_one,Y,y₀,h₀] using (kernel_power_bounds y₀ h₀).1
  have shape : (errorNumerators y h q ordinal J k H e).2 = ((d : ℝ)*V*C)/(6*(h₀ : ℝ)) := by
    simp only [errorNumerators,T,R,d,Y,y₀,h₀,V,M,α,b,C,physicalRoot,Finset.card_range,one_div,div_inv_eq_mul]
  rw [shape]
  have hdk := mul_le_mul_of_nonneg_left hVK (Nat.cast_nonneg (α := ℝ) d)
  exact ((div_le_self (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hV) hC₀) hden).trans
    (mul_le_mul hdk hC hC₀ (mul_nonneg (Nat.cast_nonneg _) (hV.trans hVK)))).trans_eq (by ring)

private theorem crossing_count_le (J S L U R : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    termValue (crossingCount J S L U R) e ≤ termValue (length R) e := by
  classical
  rw [read_crossing_count J S L U R e hS]
  unfold OneSidedRectangleResidues.crossed
  exact (Finset.card_filter_le (Finset.range (termValue (length R) e)) _).trans_eq (Finset.card_range _)

/-- Separate the four ordinary real inequalities from the exact coded
inputs. Here `r` is the right-side phase numerator per unit length. -/
private theorem sampling_arithmetic (Z c h s u t J₁ nH d PH P r dCross bH bL bR : ℝ)
    (hZ : 0 < Z) (hc₀ : 0 ≤ c) (hc : c ≤ 2*Z^3) (hh : 1 ≤ h) (hS : 0 < s)
    (hnH : nH ≤ 2*s) (hd : 0 ≤ d)
    (ht : t = u/s) (ht₁ : Z ≤ t) (ht₂ : t ≤ J₁)
    (hPH₀ : 0 ≤ PH) (hPH : PH ≤ d*bH) (hP₀ : 0 ≤ P) (hP : P ≤ d*bL)
    (hbR : 0 ≤ bR) (hr : r ≤ 2*Z^3*d*bR) (hCross₀ : 0 ≤ dCross) (hCross : dCross ≤ d) :
    nH*(2*PH*c/(h*s*(-t)^2)+2*PH*c/(h*s*t^2))+(2*t)*r+
      (2*u)*(8*c/(h*s))*P+2*Real.pi*(dCross*(8*c/h)) ≤
      16*Z*d*bH+4*J₁*Z^3*d*bR+32*J₁*Z^3*d*bL+128*Z^3*d := by
  have ht₀ : 0 ≤ t := hZ.le.trans ht₁
  have hJ₁ : 0 ≤ J₁ := ht₀.trans ht₂
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have h8 : (0 : ℝ) ≤ 8 := by norm_num
  have c₁ : c/h ≤ 2*Z^3 := (div_le_self hc₀ hh).trans hc
  have c₂ : c/t^2 ≤ 2*Z := by
    calc
      _ ≤ (2*Z^3)/Z^2 := div_le_div₀ (mul_nonneg h2 (pow_nonneg hZ.le _)) hc (sq_pos_of_ne_zero hZ.ne') (pow_le_pow_left₀ hZ.le ht₁ 2)
      _ = _ := by field_simp
  have upper : 8*c/h ≤ 16*Z^3 := by
    calc
      _ = 8*(c/h) := by ring
      _ ≤ 8*(2*Z^3) := mul_le_mul_of_nonneg_left c₁ h8
      _ = _ := by ring
  have cb : c/t^2/h ≤ 2*Z := (div_le_self (div_nonneg hc₀ (sq_nonneg _)) hh).trans c₂
  have hbH : 0 ≤ d*bH := hPH₀.trans hPH
  have hbL : 0 ≤ d*bL := hP₀.trans hP
  have hor : nH*(2*PH*c/(h*s*(-t)^2)+2*PH*c/(h*s*t^2)) ≤ 16*Z*d*bH := by
    rw [show nH*(2*PH*c/(h*s*(-t)^2)+2*PH*c/(h*s*t^2)) = (nH/s)*(4*PH*(c/t^2/h)) by
      simp only [neg_sq,div_eq_mul_inv,mul_inv_rev]
      ring]
    have hl : nH/s ≤ 2 := (div_le_iff₀ hS).2 hnH
    have nonneg : 0 ≤ 4*PH*(c/t^2/h) :=
      mul_nonneg (mul_nonneg (by norm_num) hPH₀) (div_nonneg (div_nonneg hc₀ (sq_nonneg _)) (zero_le_one.trans hh))
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hPH (by norm_num : (0 : ℝ) ≤ 4)) cb
      (div_nonneg (div_nonneg hc₀ (sq_nonneg _)) (zero_le_one.trans hh)) (mul_nonneg (by norm_num) hbH)
    exact (mul_le_mul hl hprod nonneg h2).trans_eq (by ring)
  have rgt : (2*t)*r ≤ 4*J₁*Z^3*d*bR := by
    exact ((mul_le_mul_of_nonneg_left hr (mul_nonneg h2 ht₀)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ h2)
        (mul_nonneg (mul_nonneg (mul_nonneg h2 (pow_nonneg hZ.le _)) hd) hbR))).trans_eq (by ring)
  have lft : (2*u)*(8*c/(h*s))*P ≤ 32*J₁*Z^3*d*bL := by
    rw [show (2*u)*(8*c/(h*s))*P = (2*t)*(8*c/h)*P by rw [ht]; simp only [div_eq_mul_inv,mul_inv_rev]; ring]
    have hterm := mul_le_mul (mul_le_mul_of_nonneg_left ht₂ h2) upper
      (div_nonneg (mul_nonneg h8 hc₀) (zero_le_one.trans hh)) (mul_nonneg h2 hJ₁)
    exact (mul_le_mul hterm hP hP₀ (mul_nonneg (mul_nonneg h2 hJ₁)
      (mul_nonneg (by norm_num) (pow_nonneg hZ.le _)))).trans_eq (by ring)
  have res : 2*Real.pi*(dCross*(8*c/h)) ≤ 128*Z^3*d := by
    have hmul := mul_le_mul hCross upper (div_nonneg (mul_nonneg h8 hc₀) (zero_le_one.trans hh)) hd
    have hπ : 2*Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
    exact (mul_le_mul hπ hmul (mul_nonneg hCross₀ (div_nonneg (mul_nonneg h8 hc₀) (zero_le_one.trans hh))) h8).trans_eq (by ring)
  exact add_le_add (add_le_add (add_le_add hor rgt) lft) res

/-- The actual signed verifier's complete sampling numerator is bounded
by the primitive-recursive certificate, on any common mesh of this
same rectangle. -/
theorem sampling_bound (y h q ordinal J k H S L U A B D : PTm n) (e : Fin n → ℕ) (t η : ℝ)
    (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hA : 0 < termValue A e) (hB : 0 < termValue B e)
    (ht : t = (termValue U e : ℝ)/termValue S e)
    (ht₁ : (termValue (sizeBase y h) e : ℝ) ≤ t) (ht₂ : t ≤ (termValue J e : ℝ)+1)
    (hη : 0 < η) (hηD : 1/η ≤ (termValue D e : ℝ)) :
    (errorBudgets y h q ordinal J k H S L U A B e t η).2 ≤
      (termValue (samplingNumerator y h q ordinal J k H B D) e : ℝ) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let d := (termValue (length R) e : ℝ)
  let s := (termValue S e : ℝ)
  let u := (termValue U e : ℝ)
  let y₀ := termValue y e
  let h₀ := termValue h e
  let Y := y₀+h₀
  let Z := (termValue (sizeBase y h) e : ℝ)
  let bH := (termValue B e : ℝ)
  let bL := (termValue D e : ℝ)
  let bR := (termValue (rightReciprocalCap q ordinal J k H) e : ℝ)
  let ηH := (termValue A e : ℝ)/bH
  let PH := d/ηH
  let P := d/η
  let nH := (termValue (RetainedHorizontalContourGeometry.rowCount S L) e : ℝ)
  let dCross := (termValue (crossingCount J S L U R) e : ℝ)
  let cubics := (Y : ℝ)^3+(y₀ : ℝ)^3
  have Zread : Z = (Y : ℝ)+1 := by simp only [Z,sizeBase,eval_succ,eval_add,Nat.cast_add,Nat.cast_one,Y,y₀,h₀]
  have hZ : 0 < Z := by rw [Zread]; exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hc₀ : 0 ≤ cubics := by dsimp only [cubics]; positivity
  have hC : cubics ≤ 2*Z^3 := by rw [Zread]; exact (kernel_power_bounds y₀ h₀).1
  have hηH : 0 < ηH := div_pos (Nat.cast_pos.2 hA) (Nat.cast_pos.2 hB)
  have ha₁ : (1 : ℝ) ≤ termValue A e := Nat.one_le_cast.2 hA
  have hpay : 1/ηH ≤ bH := by dsimp only [ηH]; rw [one_div_div]; exact div_le_self (Nat.cast_nonneg _) ha₁
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hPH : PH ≤ d*bH := by dsimp only [PH]; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hpay hd
  have hP : P ≤ d*bL := by dsimp only [P]; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hηD hd
  have hN : nH ≤ 2*s := by
    dsimp only [nH,s,RetainedHorizontalContourGeometry.rowCount]
    rw [eval_monus,eval_mul,eval_two]
    exact_mod_cast Nat.sub_le (2*termValue S e) (termValue L e)
  have hR := right_phase_le_cap y h q ordinal J k H e hh
  have hCross : dCross ≤ d := Nat.cast_le.2 (crossing_count_le J S L U R e hS)
  have total := sampling_arithmetic Z cubics (h₀ : ℝ) s u t ((termValue J e : ℝ)+1) nH d PH P
    (errorNumerators y h q ordinal J k H e).2 dCross bH bL bR hZ hc₀ hC (Nat.one_le_cast.2 hh)
    (Nat.cast_pos.2 hS) hN hd ht ht₁ ht₂ (div_nonneg hd hηH.le) hPH
    (div_nonneg hd hη.le) hP (Nat.cast_nonneg _) hR (Nat.cast_nonneg _) hCross
  refine total.trans_eq ?_
  simp only [samplingNumerator,eval_add,eval_numeral,eval_succ,eval_mul,eval_pw,
    Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  dsimp only [Z,d,bH,bL,bR,R,T]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedSamplingPayment
