import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthLocalDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticCharacterReading
import IPRADerivations.AnalyticNumberTheory.Riemann.ArithmeticReading

/-!
# Arithmetic for the source index-prime support

The cutoff is the natural ceiling of the source cutoff. The conductor
in the modular order is the base conductor. The level is inserted
independently of the exceptional-prime test.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceIndexArithmetic

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms_sound)
open PacketLanguage (primeCode value value_primeCode)
open StandardArithmetic (eval_add eval_mul eval_zero eval_succ eval_monus eval_rem eval_pw eval_two holds_le)
open StandardEuclideanReading (eval_eqb)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open HeckeColengthLocalDegree (markedLocalDegree marked_local_degree_reads)

set_option autoImplicit false
set_option maxHeartbeats 820000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def strictBit (a b : PTm k) : PTm k := eqb (monus (succ a) b) zero

private def notDivides (m a : PTm k) : PTm k := monus one (eqb (rem a m) zero)

private def primeBit (p : PTm k) : PTm k := eqb (ap1 primeCode p) one

private def exceptionalBit (p cutoff d q m : PTm k) : PTm k :=
  let r := markedLocalDegree p q
  primeBit p * strictBit p cutoff * inst2 quadM p d *
    notDivides m (monus p one) * notDivides m (succ p) *
    eqb (rem r two) one * strictBit (pw p (monus r one)) m

/-- Membership in the index-prime support, from the level, cutoff,
quadratic discriminant prime, base conductor and number of lifts. -/
def supportBit (p N cutoff d q m : PTm k) : PTm k :=
  let level := eqb p N
  level + monus one level * exceptionalBit p cutoff d q m

/-- The natural prime-power factor at a position in the index product.
The input exponent is the rounded half-loss cap. -/
def factor (p N cutoff d q m exponent : PTm k) : PTm k :=
  pw p (supportBit p N cutoff d q m * exponent)

ipra_subst strictBit [subst_eqb, subst_ap2]
ipra_subst notDivides [subst_eqb, subst_ap2]
ipra_subst primeBit [subst_eqb, subst_ap1]
ipra_subst exceptionalBit [HeckeColengthLocalDegree.subst_markedLocalDegree, subst_primeBit,
  subst_strictBit, subst_notDivides, subst_inst2, subst_eqb, subst_ap2, PTm.subst_mul]
ipra_subst supportBit [subst_exceptionalBit, subst_eqb, subst_ap2, PTm.subst_add, PTm.subst_mul]
ipra_subst factor [subst_supportBit, subst_ap2, PTm.subst_mul]

private theorem read_strict (a b : PTm k) (e : Fin k → ℕ) :
    termValue (strictBit a b) e = if termValue a e < termValue b e then 1 else 0 := by
  simp only [strictBit, eval_eqb, eval_monus, eval_succ, eval_zero, Nat.sub_eq_zero_iff_le]
  rfl

private theorem read_notDivides (m a : PTm k) (e : Fin k → ℕ) (hm : 0 < termValue m e) :
    termValue (notDivides m a) e = if termValue m e ∣ termValue a e then 0 else 1 := by
  simp only [notDivides, eval_monus, eval_eqb, eval_rem _ _ _ hm, eval_succ, eval_zero,
    Nat.dvd_iff_mod_eq_zero]
  split <;> decide

private theorem read_prime (p : PTm k) (e : Fin k → ℕ) :
    termValue (primeBit p) e = if (termValue p e).Prime then 1 else 0 := by
  have eval : termValue (ap1 primeCode p) e = value primeCode
      (fun _ ↦ termValue p e) := by
    rw [ap1, termValue]
    congr 1
    funext i
    fin_cases i
    rfl
  simp only [primeBit, eval_eqb, eval_succ, eval_zero, Nat.zero_add, eval, value_primeCode,
    Nat.prime_def_lt', Nat.dvd_iff_mod_eq_zero]

/-- The literal negative quadratic bit is exactly the negative value of
the quadratic character of the prime field. -/
theorem read_quad_negative (p d : PTm k) (e : Fin k → ℕ) (hd : Nat.Prime (termValue d e)) :
    termValue (inst2 quadM p d) e = if
      QuadraticCharacterReading.character (termValue d e) hd (termValue p e : ℕ) = -1 then 1 else 0 := by
  have hSign := QuadraticCharacterReading.read_signed d p e hd
  have hObj : ([] : List (Fm PTm k)) ⊢[PRAAx] le (inst2 quadP p d + inst2 quadM p d) one :=
    le_congr (qc_quad_split p d).eqSymm (.eqRefl _) (Common.eqb_le_one _ _)
  have hBound := (holds_le _ _ e).1 (naturalTerms_sound hObj e (by simp))
  rw [eval_add, eval_succ, eval_zero] at hBound
  by_cases h : QuadraticCharacterReading.character (termValue d e) hd (termValue p e : ℕ) = -1
  · rw [if_pos h]
    rw [h] at hSign
    have hInt : (termValue (inst2 quadP p d) e : ℤ) - (termValue (inst2 quadM p d) e : ℤ) = -1 := by
      exact_mod_cast hSign
    omega
  · rw [if_neg h]
    by_contra hNonzero
    have hp0 : termValue (inst2 quadP p d) e = 0 := by omega
    have hm1 : termValue (inst2 quadM p d) e = 1 := by omega
    exact h (by simpa only [hp0, hm1, Nat.cast_zero, Nat.cast_one, zero_sub] using hSign.symm)

open Classical in
/-- Standard reading of the exact iPRA support program. The sole field
input concerns the unit represented by `-p` at an inert prime. -/
theorem read_support (p N cutoff d q m : PTm k) (e : Fin k → ℕ)
    (hd : Nat.Prime (termValue d e)) (hq : 1 < termValue q e) (hm : 0 < termValue m e)
    (hUnit : (termValue p e).Prime →
      QuadraticCharacterReading.character (termValue d e) hd (termValue p e : ℕ) = -1 →
      ∃ U : (ZMod (termValue q e))ˣ, (U : ZMod (termValue q e)) = -(termValue p e : ZMod (termValue q e))) :
    termValue (supportBit p N cutoff d q m) e = if
      termValue p e = termValue N e ∨ ((termValue p e).Prime ∧
        termValue p e < termValue cutoff e ∧
        QuadraticCharacterReading.character (termValue d e) hd (termValue p e : ℕ) = -1 ∧
        ¬termValue m e ∣ termValue p e - 1 ∧ ¬termValue m e ∣ termValue p e + 1 ∧
        ∃ U : (ZMod (termValue q e))ˣ, (U : ZMod (termValue q e)) = -(termValue p e : ZMod (termValue q e)) ∧
          Odd (orderOf U) ∧ termValue p e ^ (orderOf U - 1) < termValue m e) then 1 else 0 := by
  classical
  by_cases level : termValue p e = termValue N e
  · simp [supportBit, eval_eqb, level]
  by_cases prime : (termValue p e).Prime
  · by_cases inert : QuadraticCharacterReading.character (termValue d e) hd (termValue p e : ℕ) = -1
    · obtain ⟨U, hU⟩ := hUnit prime inert
      have hOrder := marked_local_degree_reads p q e hq U hU
      have hSame (V : (ZMod (termValue q e))ˣ)
          (hV : (V : ZMod (termValue q e)) = -(termValue p e : ZMod (termValue q e))) : V = U :=
        Units.ext (hV.trans hU.symm)
      have hExists : (∃ V : (ZMod (termValue q e))ˣ,
          (V : ZMod (termValue q e)) = -(termValue p e : ZMod (termValue q e)) ∧
          Odd (orderOf V) ∧ termValue p e ^ (orderOf V - 1) < termValue m e) ↔
          Odd (orderOf U) ∧ termValue p e ^ (orderOf U - 1) < termValue m e := by
        exact ⟨fun ⟨V, hV, hTail⟩ ↦ hSame V hV ▸ hTail, fun h ↦ ⟨U, hU, h⟩⟩
      rw [hExists]
      have hTwo : 0 < termValue (two : PTm k) e := by rw [eval_two]; decide
      simp only [supportBit, exceptionalBit, eval_add, eval_mul, eval_monus, eval_eqb,
        eval_succ, eval_zero, level, if_false, Nat.sub_zero, Nat.one_mul, Nat.zero_add,
        read_prime, prime, if_true, read_strict, read_quad_negative p d e hd, inert,
        read_notDivides _ _ e hm, eval_rem _ _ e hTwo,
        eval_pw, hOrder, true_and, false_or, Nat.odd_iff]
      split_ifs <;> simp_all
    · simp [supportBit, exceptionalBit, eval_eqb, level, read_quad_negative p d e hd, inert]
  · simp [supportBit, exceptionalBit, eval_eqb, level, read_prime, prime]

/-- Outside the computed support the actual object factor is one. -/
theorem factor_outside {p N cutoff d q m exponent : PTm k}
    (h : Γ ⊢[PRAAx] supportBit p N cutoff d q m ≐ zero) :
    Γ ⊢[PRAAx] factor p N cutoff d q m exponent ≐ one := by
  exact (congrPw (.eqRefl p) (mul_eq_zero_of_left h)).eqTrans (pw_zero p)

/-- Inside the computed support the actual object factor is the
original prime raised to the supplied cap. -/
theorem factor_inside {p N cutoff d q m exponent : PTm k}
    (h : Γ ⊢[PRAAx] supportBit p N cutoff d q m ≐ one) :
    Γ ⊢[PRAAx] factor p N cutoff d q m exponent ≐ pw p exponent := by
  exact congrPw (.eqRefl p) ((congrMul h (.eqRefl exponent)).eqTrans (one_mul exponent))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceIndexArithmetic
