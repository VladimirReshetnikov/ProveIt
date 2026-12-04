import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralCharacterBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralPrimeProductEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharacterExponentTables
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalRightGridCompleteness

/-!
# Standard-model character bounds from zero-free report boxes

On each fixed report box, zero-freeness yields an actual finite rational
certificate. The literal principal and arbitrary nonprincipal splitters
then supply all character estimates required by the comparator transfer.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralCharacterBoundsOfZeroFree

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open DirichletCharacter
open scoped Fm
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticBoxCover (InBox)
open OneSidedReportScale (reportJ reportL)
open OneSidedCharacterTransfer (HasCharacterBounds log_comparator_difference_le comparator)
open LiteralCharacterBounds (hasCharacterBounds_of_gridEvidence NonprincipalEvidence characterAtNumeral
  characterAtNumeral_ne_one characterAtNumeral_LFunction)

/-- The exact analytic zero-free hypotheses on the two boxes for each divisor of the report modulus. -/
def ReportBoxesZeroFree (m n : ℕ) : Prop :=
  ∀ q, ∀ hq : q ∈ m.divisors,
    letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
    ∀ y, y = n ∨ y = 2*n →
      (∀ z, InBox (reportL n) (reportJ q y+8) z → LFunctionTrivChar₁ q z ≠ 0) ∧
      (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ z, InBox (reportL n) (reportJ q y+8) z → χ.LFunction z ≠ 0)

private theorem certified_exponent_table_of_zero_free {k : ℕ} (q h J L H : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : termValue h e = (termValue q e).totient) (hL : 0 < termValue L e) (hHJ : termValue H e ≤ termValue J e+8)
    (hz : ∀ z, InBox (termValue L e) (termValue H e) z → χ.LFunction z ≠ 0) :
    ∃ C : PTm k, ∃ D : ℕ, 0 < D ∧ NonprincipalExponentCoefficient.TableMatches C q h e χ ∧
      naturalTerms.Holds (NonprincipalExponentGridFormula.gridFormula C q h J L H (num D)) e := by
  obtain ⟨C,hC⟩ := CharacterExponentTables.exists_exponentTable q h e χ hh
  have horder : 0 < termValue h e := by
    rw [hh]
    exact Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  obtain ⟨D,hD,hgrid⟩ := (NonprincipalRightGridCompleteness.exists_gridFormula_iff_zero_free
    C q h J L H e χ hχ horder hC hL hHJ).2 hz
  exact ⟨C,D,hD,hC,hgrid⟩

/-- The comparator's character hypothesis follows in Lean from the
corresponding standard-model zero-free report boxes. -/
theorem hasCharacterBounds_of_zero_free (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hn : 100 ≤ n)
    (hz : ReportBoxesZeroFree m n) : HasCharacterBounds m n 6500 (reportL n : ℝ) := by
  refine hasCharacterBounds_of_gridEvidence m n hm hmn hn ?_ ?_
  · intro q hq y hy
    letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
    have hL : 0 < reportL n := Nat.succ_pos _
    exact (PrincipalRightGridCompleteness.exists_gridCertified_iff_zero_free q (reportJ q y)
      (reportL n) (reportJ q y+8) hL le_rfl).2 (hz q hq y hy).1
  · intro q hq χ hχ y hy
    let e : Fin 0 → ℕ := Fin.elim0
    let qT : PTm 0 := num q
    let hT : PTm 0 := num q.totient
    let JT : PTm 0 := num (reportJ q y)
    let LT : PTm 0 := num (reportL n)
    let HT : PTm 0 := num (reportJ q y+8)
    have hq' : 0 < q := Nat.pos_of_mem_divisors hq
    letI : NeZero q := ⟨hq'.ne'⟩
    letI : NeZero (termValue qT e) := ⟨by simpa only [qT,eval_numeral] using hq'.ne'⟩
    let χT := characterAtNumeral χ
    have hh : 0 < q.totient := Nat.totient_pos.2 hq'
    have hLT : 0 < termValue LT e := by simp only [LT,eval_numeral,reportL,Nat.succ_pos]
    have hHT : termValue HT e ≤ termValue JT e+8 := by
      simp only [HT,JT,eval_numeral]
      exact Nat.le_refl _
    have hχT : χT ≠ 1 := characterAtNumeral_ne_one χ hχ
    have hzT (z : ℂ) (hw : InBox (termValue LT e) (termValue HT e) z) : χT.LFunction z ≠ 0 := by
      change (characterAtNumeral χ).LFunction z ≠ 0
      rw [characterAtNumeral_LFunction]
      exact (hz q hq y hy).2 χ hχ z (by simpa only [LT,HT,eval_numeral] using hw)
    obtain ⟨C,D,hD,hC,hgrid⟩ := certified_exponent_table_of_zero_free qT hT JT LT HT e χT hχT
      (by simp only [qT,hT,eval_numeral]) hLT hHT hzT
    exact ⟨C,q.totient,D,hh,hD,hC,hgrid⟩

/-- The analytic comparator difference at the two literal cutoffs. -/
theorem log_comparator_difference_le_of_zero_free (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hn : 100 ≤ n) (hz : ReportBoxesZeroFree m n) :
    |Real.log (comparator m (2*n) : ℝ)-2*Real.log (comparator m n : ℝ)| ≤
      6500*(2+Real.sqrt 2)*(m : ℝ)*Real.sqrt n*(reportL n : ℝ)^2 :=
  log_comparator_difference_le m n 6500 (reportL n : ℝ) hm
    (hasCharacterBounds_of_zero_free m n hm hmn hn hz)

/-- At fixed report numerals, the standard-model zero-free hypotheses
supply a closed iPRA proof of the original matrix instance. -/
theorem prove_grh_matrix_at_numerals_of_zero_free (d t : ℕ) (hmn : d+1 ≤ t+100)
    (hz : ReportBoxesZeroFree (d+1) (t+100)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RHHierarchy.atom
        LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.excess (num d) zero zero (succ zero) (num t) :=
  LiteralPrimeProductEndpoint.prove_grh_matrix_at_numerals d t
    (hasCharacterBounds_of_zero_free (d+1) (t+100) (Nat.succ_pos _) hmn (by omega) hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralCharacterBoundsOfZeroFree
