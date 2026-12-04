import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportChargeVariation

/-! The dyadic suffix indices that pay a given original report bin. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportDyadicLevel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal subst_binaryLength)
open RetainedLeftCommonCharge (chargeNumerator)
open RetainedReportChargeVariation (rounded_charge_dyadic_increment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Number of dyadic starts at or below a bin `j` in the positive-width tail. -/
def level (H j : PTm n) : PTm n := binaryLength (succ (quo j H))

ipra_subst level [subst_binaryLength,quo,subst_ap2]

/-- A finite report through `J` has enough suffix indices for every bin it contains. -/
theorem level_within (J H j : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hj : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] le (level H j) (succ J) :=
  le_trans (binary_length_correct (succ (quo j H))).andE₂
    (Order.succ_le_succ (le_trans (Division.quo_le_self (Common.pos_of_one_le hH)) hj))

/-- Every dyadic start strictly below the level of `j` actually contributes at `j`. -/
theorem start_by_bin (H j k : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hk : Γ ⊢[PRAAx] lt k (level H j)) : Γ ⊢[PRAAx] le (unit k*H) j := by
  have p : Γ ⊢[PRAAx] le (unit k) (quo j H) := Common.le_of_lt_succ
    (.orE (lt_or_le (unit k) (succ (quo j H))) Prf.hyp0
      (.botE _ (.impE (binary_length_minimal (succ (quo j H)) k hk).wk Prf.hyp0)))
  exact le_congr (mul_comm _ _) (.eqRefl _) (Division.mul_le_of_le_quo (Common.pos_of_one_le hH) p)

/-- The computed number of dyadic starts pays the literal relative charge. -/
theorem charge_by_level (q H j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H)
    (hj : Γ ⊢[PRAAx] le H j) :
    Γ ⊢[PRAAx] le (chargeNumerator q j) (chargeNumerator q H+num 32*level H j) := by
  let L := level H j
  let U := unit L
  have height : Γ ⊢[PRAAx] le j (U*H) := by
    have next : Γ ⊢[PRAAx] lt j (H*succ (quo j H)) := Division.lt_mul_succ_quo (Common.pos_of_one_le hH)
    exact le_trans (le_of_lt next) (le_congr (.eqRefl _) (mul_comm _ _)
      (mul_le_mul_left H (binary_length_correct (succ (quo j H))).andE₁))
  have offset : Γ ⊢[PRAAx] le (j+num 8) (U*(H+num 8)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ height
      (le_congr (one_mul (num 8)) (.eqRefl _) (mul_le_mul_right (num 8) (unit_positive L))))
  exact rounded_charge_dyadic_increment q H j L hq hj offset

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportDyadicLevel
