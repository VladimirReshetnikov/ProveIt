import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedScore
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportCharge

/-!
# One common denominator for all signed-bin charges

Round the established upper logarithm enclosure upward in units of
one sixteenth. The common charge can pay the original disk membership
count using the native logarithm channel of that bin.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000
set_option maxRecDepth 2800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftCommonCharge

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open RetainedHorizontalReportCharge
  (denominator lowerNumerator upperNumerator subst_denominator subst_upperNumerator
   denominator_positive lower_charge_at_least_one charge_enclosure)
open RetainedLeftWeightedScore (binCaps)
open StandardArithmetic (holds_le holds_lt eval_mul eval_add)
open StandardGaussianFiniteFolds (eval_numeral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chargeDenominator : PTm n := num 16

private def nativeDenominator (q j : PTm n) : PTm n := denominator q j chargeDenominator
private def nativeUpper (q j : PTm n) : PTm n := upperNumerator q j chargeDenominator

def chargeNumerator (q j : PTm n) : PTm n :=
  succ (quo (chargeDenominator*nativeUpper q j) (nativeDenominator q j))

ipra_subst chargeNumerator [nativeDenominator, nativeUpper, chargeDenominator, subst_denominator,
  subst_upperNumerator, quo, subst_ap2, PTm.subst_num, PTm.subst_succ]

def chargeBody : PTm 2 := chargeNumerator (var 1) (var 0)

theorem charge_body_at (q j : PTm n) :
    Γ ⊢[PRAAx] inst2 chargeBody j q ≐ chargeNumerator q j := by
  simp only [chargeBody, inst2, subst_chargeNumerator, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

private theorem native_positive (q j : PTm n) : Γ ⊢[PRAAx] le one (nativeDenominator q j) :=
  denominator_positive q j chargeDenominator (Common.one_le_succ (num 15))

private theorem native_upper_ge_denominator (q j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (nativeDenominator q j) (nativeUpper q j) := by
  exact le_trans (lower_charge_at_least_one q j hq)
    (by unfold nativeUpper upperNumerator; exact le_add_right _ _)

private theorem round_strict (q j : PTm n) :
    Γ ⊢[PRAAx] lt (chargeDenominator*nativeUpper q j) (nativeDenominator q j*chargeNumerator q j) :=
  Division.lt_mul_succ_quo (Common.pos_of_one_le (native_positive q j))

private theorem round_le_add (q j : PTm n) :
    Γ ⊢[PRAAx] le (nativeDenominator q j*chargeNumerator q j)
      (chargeDenominator*nativeUpper q j+nativeDenominator q j) := by
  let B := nativeDenominator q j
  let U := chargeDenominator*nativeUpper q j
  have floor := Division.mul_quo_le (Γ := Γ) (x := U) (Common.pos_of_one_le (native_positive q j))
  exact le_congr (mul_succ B (quo U B)).eqSymm (.eqRefl _) (add_le_add_right B floor)

theorem charge_pays_one (q j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le chargeDenominator (chargeNumerator q j) := by
  have paid := mul_le_mul_left (chargeDenominator : PTm n) (native_upper_ge_denominator q j hq)
  have swapped := le_congr (mul_comm chargeDenominator (nativeDenominator q j)) (.eqRefl _) paid
  have div := Division.le_quo_of_mul_le (Common.pos_of_one_le (native_positive q j)) swapped
  exact le_trans div (le_succ_self _)

/-- Transfer the count estimate from the exact native bin enclosure to
the common charge denominator used by the weighted score. -/
theorem count_le_common_charge_at (q j k C : PTm n)
    (h : Γ ⊢[PRAAx] le (denominator q j (num 16)*k) (C*upperNumerator q j (num 16))) :
    Γ ⊢[PRAAx] le (chargeDenominator*k) (C*chargeNumerator q j) := by
  let B := nativeDenominator q j
  let U := nativeUpper q j
  let D : PTm n := chargeDenominator
  let V := chargeNumerator q j
  have native : Γ ⊢[PRAAx] le (B*k) (C*U) := h
  have scaled := mul_le_mul_left D native
  have nativeRound : Γ ⊢[PRAAx] lt (D*U) (B*V) := round_strict q j
  have rounded := mul_le_mul_left (C) (le_of_lt nativeRound)
  have pay : Γ ⊢[PRAAx] le (B*(D*k)) (B*(C*V)) := by
    exact le_trans (le_congr (by ipra_ring) (by ipra_ring) scaled)
      (le_congr (.eqRefl _) (by ipra_ring) rounded)
  exact Common.mul_cancel_le (native_positive q j) pay

theorem count_le_common_charge (q j k : PTm n)
    (h : Γ ⊢[PRAAx] le (denominator q j (num 16)*k) (num 45*upperNumerator q j (num 16))) :
    Γ ⊢[PRAAx] le (chargeDenominator*k) (num 45*chargeNumerator q j) :=
  count_le_common_charge_at q j k (num 45) h

/-- The source count bound in each live bin supplies the precise
hypothesis of the weighted same-mark receiver. -/
theorem bin_caps_of_native_count (mask : PTm 2) (q J R p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (succ (Syn.shift J)) ⟶ le
      (denominator (Syn.shift q) (var 0) (num 16)*
        ap2 (sumF mask) (length (Syn.shift R)) (entry (Syn.shift p) (var 0)))
      (num 45*upperNumerator (Syn.shift q) (var 0) (num 16)))) :
    Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q p := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (succ (s J)) :: Γ.map Fm.shift
  have qpos : Δ ⊢[PRAAx] le one (s q) := by
    simpa only [Δ, s, Fm.shift, Syn.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] using hq.shift.wk
  have hbin := h.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt j (succ (s J)))
  have eq := charge_body_at (Γ := Δ) (s q) j
  have pay := le_congr (.eqRefl _) eq.eqSymm (charge_pays_one (s q) j qpos)
  have count := le_congr (.eqRefl _) (congrMul (.eqRefl (num 45)) eq.eqSymm)
    (count_le_common_charge (s q) j (ap2 (sumF mask) (length (s R)) (entry (s p) j)) hbin)
  simpa only [s, j, Δ, Syn.shift, chargeDenominator, PTm.subst_num] using Prf.andI pay count

private theorem read_round_bounds (q j : PTm n) (e : Fin n → ℕ) :
    let B : ℝ := termValue (nativeDenominator q j) e
    let U : ℝ := termValue (nativeUpper q j) e
    let V : ℝ := termValue (chargeNumerator q j) e
    16*U < B*V ∧ B*V ≤ 16*U+B := by
  have cast (B U V : ℕ) (h : 16*U < B*V ∧ B*V ≤ 16*U+B) :
      16*(U : ℝ) < (B : ℝ)*V ∧ (B : ℝ)*V ≤ 16*(U : ℝ)+B := by exact_mod_cast h
  have h := naturalTerms_sound (.andI (round_strict (Γ := []) q j) (round_le_add q j)) e (by simp)
  change naturalTerms.Holds (lt _ _) e ∧ naturalTerms.Holds (le _ _) e at h
  apply cast
  simpa only [holds_lt, holds_le, eval_add, eval_mul, chargeDenominator, eval_numeral] using h

private theorem round_real (B U V : ℝ) (hB : 0 < B)
    (up : 16*U < B*V) (down : B*V ≤ 16*U+B) :
    U/B ≤ V/16 ∧ V/16 ≤ U/B+1/16 := by
  refine ⟨(div_le_div_iff₀ hB (by norm_num)).2 (by nlinarith), ?_⟩
  rw [show U/B+1/16 = (16*U+B)/(16*B) by field_simp [hB.ne']]
  exact (div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) hB)).2 (by nlinarith)

/-- The literal logarithm is below the rounded charge, and the combined
enclosure and rounding error is at most one eighth. -/
theorem read_common_charge (q j : PTm n) (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    let d := Real.log (1600*(termValue q e : ℝ)*((termValue j e : ℝ)+8)^2)
    let u := (termValue (chargeNumerator q j) e : ℝ)/16
    d ≤ u ∧ u ≤ d+1/8 ∧ u ≤ (9/8)*d := by
  intro d u
  let B := nativeDenominator q j
  let U := nativeUpper q j
  let b : ℝ := termValue B e
  let v : ℝ := termValue (chargeNumerator q j) e
  let a : ℝ := termValue U e
  have D := (charge_enclosure q j (num 16) e hq (by rw [eval_numeral]; decide))
  have enc : 0 < b ∧
      (termValue (lowerNumerator q j (num 16)) e : ℝ)/b ≤ d ∧
      d ≤ a/b ∧ a/b-(termValue (lowerNumerator q j (num 16)) e : ℝ)/b = 1/16 := by
    simpa only [d, B, U, b, a, nativeDenominator, nativeUpper, chargeDenominator, eval_numeral, Nat.cast_ofNat] using D
  have bounds := read_round_bounds q j e
  have cap := round_real b a v enc.1 bounds.1 bounds.2
  have atLeast : (1 : ℝ) ≤ d := by
    have paid := (holds_le B (lowerNumerator q j (num 16)) e).1
      (naturalTerms_sound (lower_charge_at_least_one (Γ := [le one q]) q j Prf.hyp0) e (by
        intro φ hφ
        simp only [List.mem_singleton] at hφ
        subst φ
        exact (holds_le one q e).2 hq))
    have paidReal : b ≤ (termValue (lowerNumerator q j (num 16)) e : ℝ) := Nat.cast_le.mpr paid
    exact _root_.le_trans ((le_div_iff₀ enc.1).2 ((_root_.one_mul b).trans_le paidReal)) enc.2.1
  have upper : u ≤ d+1/8 := by
    change v/16 ≤ _
    linarith [cap.2, enc.2.1, enc.2.2.2]
  refine ⟨_root_.le_trans enc.2.2.1 cap.1, upper, ?_⟩
  linarith

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftCommonCharge
