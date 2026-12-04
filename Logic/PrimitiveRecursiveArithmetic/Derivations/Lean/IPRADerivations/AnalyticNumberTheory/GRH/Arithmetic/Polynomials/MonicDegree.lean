import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.DivUnique

/-!
# GRH in iPRA, step 35: remainder and quotient bounds for monic division

Step (c) of the plan for `factorWordBound` follows the bounded inverse search of the report
(formal chapter, `frm:bezout-supplier`): the residues `A_n` of `U_n · G` modulo the monic `H`
are scanned for the value `1`. Its least-degree argument needs the degree arithmetic of words,
which this module supplies:

* `rem_of_low`: a word below the divisor degree is its own remainder, by `DivUnique.rem_eq_of_split`;
* `quot_small`: a dividend below `p^{e+v}` has a quotient below `p^v`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Shifts -/

theorem shf_pmul (p N a b : PTm k) :
    Syn.shift (pmul p N a b) = pmul (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift b) :=
  shift_four mulProg p N a b

/-- A word below `p^e` is its own remainder. -/
theorem rem_of_low (p e K D R : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (hR : Γ ⊢[PRAAx] lt R (pw p e)) : Γ ⊢[PRAAx] remAt p e K D R K ≐ R := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hRN : Γ ⊢[PRAAx] lt R (pw p (e + K)) := lt_of_lt_of_le hR (pw_le_pw_exp hp (le_add_right e K))
  refine rem_eq_of_split p e K D R zero R hp2 hD hRN (zero_lt_pw hp K) hR ?_
  exact (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (pmul_zero_left _ _ _ hp)).eqTrans
    (padd_zero_right _ _ hp hRN)

/-! ## The size of the quotient -/

/-- A dividend below `p^{e+v}`, `v ≤ K`, has its quotient below `p^v`. -/
theorem quot_small (p e K D A v : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e))
    (hv : Γ ⊢[PRAAx] le v K) (hA : Γ ⊢[PRAAx] lt A (pw p (e + v))) :
    Γ ⊢[PRAAx] lt (divQuot p e K D A) (pw p v) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hev := add_le_add_left e hv
  have hAN : Γ ⊢[PRAAx] lt A (pw p (e + K)) := lt_of_lt_of_le hA (pw_le_pw_exp hp hev)
  have hQF : Γ ⊢[PRAAx] pmul p (e + K) (divQuot p e K D A) (fullWord p e D) ≐
      padd p (e + K) A (pneg p (e + K) (remAt p e K D A K)) :=
    sub_of_add hp (pmul_lt _ _ _ _ hp) (long_division p e K D A hp2 hD hAN)
  have hRv := lt_of_lt_of_le (rem_lt_low p e K D A hp hAN) (pw_le_pw_exp hp (le_add_right e v))
  have hS := padd_low hp hA (pneg_low hp hRv hev) hev
  exact lt_of_mul_monic hp2 hD (quot_lt p e K D A hp) hv (le_congr (.eqRefl _) (add_comm K e) (le_refl _))
    (lt_congr hQF.eqSymm (.eqRefl _) hS)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
