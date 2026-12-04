import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxGridPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxCountedGridPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralCharacterBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralPrimeProductEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharacterExponentTables

/-!
# Wider zero exclusion at the two literal report cutoffs

Each character and cutoff uses its explicit Harnack resolution. The two
grid producers feed the existing finite character and numeral receivers.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxReportEndpoint

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open DirichletCharacter
open scoped Fm
open StandardGaussianFiniteFolds (eval_numeral)
open OneSidedReportScale (reportJ reportL)
open OneSidedCharacterTransfer (HasCharacterBounds)
open LiteralCharacterBounds (hasCharacterBounds_of_gridEvidence characterAtNumeral
  characterAtNumeral_ne_one characterAtNumeral_LFunction)
open WiderBoxMargin (InWiderBox)
open NonprincipalExponentCoefficient (TableMatches)

/-- Qualitative exclusion on the report's wider rectangles at the two actual cutoffs. -/
def ReportWiderBoxesZeroFree (m n : ℕ) : Prop :=
  ∀ q, ∀ hq : q ∈ m.divisors,
    letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
    ∀ y, y = n ∨ y = 2*n →
      (∀ z, InWiderBox (reportL n) (reportJ q y+8) z → LFunctionTrivChar₁ q z ≠ 0) ∧
      (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ z, InWiderBox (reportL n) (reportJ q y+8) z → χ.LFunction z ≠ 0)

private theorem hasCharacterBounds_at_resolution (resolution : ℕ → ℕ → ℕ → ℕ)
    (resolution_pos : ∀ q L H, 0 < resolution q L H)
    (principal_grid : ∀ (q J L H : ℕ) [NeZero q], 0 < L → H ≤ J+8 →
      (∀ z, InWiderBox L H z → LFunctionTrivChar₁ q z ≠ 0) →
        PrincipalRightRationalGrid.GridCertified q J L H (resolution q L H))
    (nonprincipal_grid : ∀ (C q h J L H : PTm 0) (e : Fin 0 → ℕ)
      [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)), χ ≠ 1 →
      0 < termValue h e → TableMatches C q h e χ → 0 < termValue L e →
      termValue H e ≤ termValue J e+8 →
      (∀ z, InWiderBox (termValue L e) (termValue H e) z → χ.LFunction z ≠ 0) →
        naturalTerms.Holds (NonprincipalExponentGridFormula.gridFormula C q h J L H
          (num (resolution (termValue q e) (termValue L e) (termValue H e)))) e)
    (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hn : 100 ≤ n) (hz : ReportWiderBoxesZeroFree m n) :
    HasCharacterBounds m n 6500 (reportL n : ℝ) := by
  refine hasCharacterBounds_of_gridEvidence m n hm hmn hn ?_ ?_
  · intro q hq y hy
    letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
    let H := reportJ q y+8
    have hL : 0 < reportL n := Nat.succ_pos _
    exact ⟨resolution q (reportL n) H,resolution_pos q (reportL n) H,
      principal_grid q (reportJ q y) (reportL n) H hL le_rfl
        (hz q hq y hy).1⟩
  · intro q hq χ hχ y hy
    let e : Fin 0 → ℕ := Fin.elim0
    let qT : PTm 0 := num q
    let hT : PTm 0 := num q.totient
    let JT : PTm 0 := num (reportJ q y)
    let LT : PTm 0 := num (reportL n)
    let H := reportJ q y+8
    let HT : PTm 0 := num H
    have hq' := Nat.pos_of_mem_divisors hq
    letI : NeZero q := ⟨hq'.ne'⟩
    letI : NeZero (termValue qT e) := ⟨by simpa only [qT,eval_numeral] using hq'.ne'⟩
    let χT := characterAtNumeral χ
    obtain ⟨C,hC⟩ := CharacterExponentTables.exists_exponentTable qT hT e χT
      (by simp only [qT,hT,eval_numeral])
    have hh := Nat.totient_pos.2 hq'
    have hhT : 0 < termValue hT e := by simpa only [hT,eval_numeral] using hh
    have hLT : 0 < termValue LT e := by simpa only [LT,eval_numeral] using
      (show 0 < reportL n from Nat.succ_pos _)
    have hHT : termValue HT e ≤ termValue JT e+8 := by simp only [HT,JT,eval_numeral,H,Nat.le_refl]
    have hχT : χT ≠ 1 := characterAtNumeral_ne_one χ hχ
    have hzT (z : ℂ) (hw : InWiderBox (termValue LT e) (termValue HT e) z) : χT.LFunction z ≠ 0 := by
      change (characterAtNumeral χ).LFunction z ≠ 0
      rw [characterAtNumeral_LFunction]
      exact (hz q hq y hy).2 χ hχ z (by simpa only [LT,HT,eval_numeral] using hw)
    have hg := nonprincipal_grid C qT hT JT LT HT e χT hχT
      hhT hC hLT hHT hzT
    refine ⟨C,q.totient,resolution q (reportL n) H,hh,resolution_pos q (reportL n) H,hC,?_⟩
    simpa only [qT,LT,HT,eval_numeral] using hg

/-- The divisor-family character bound obtained with the explicit Harnack resolution. -/
theorem hasCharacterBounds_of_wider_zero_free (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hn : 100 ≤ n) (hz : ReportWiderBoxesZeroFree m n) : HasCharacterBounds m n 6500 (reportL n : ℝ) :=
  hasCharacterBounds_at_resolution WiderBoxMargin.resolution WiderBoxMargin.resolution_pos
    WiderBoxGridPrecision.principal_gridCertified WiderBoxGridPrecision.nonprincipal_holds_gridFormula
    m n hm hmn hn hz

/-- The divisor-family character bound obtained with the sharper Jensen resolution. -/
theorem hasCharacterBounds_at_counted_precision (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hn : 100 ≤ n) (hz : ReportWiderBoxesZeroFree m n) : HasCharacterBounds m n 6500 (reportL n : ℝ) :=
  hasCharacterBounds_at_resolution WiderBoxCountedMargin.resolution WiderBoxCountedMargin.resolution_pos
    WiderBoxCountedGridPrecision.principal_gridCertified
    WiderBoxCountedGridPrecision.nonprincipal_holds_gridFormula m n hm hmn hn hz

/-- Each fixed numeral instance in the report range has a closed iPRA proof
under the standard-model wider-box zero-free hypotheses. -/
theorem prove_grh_matrix_at_numerals_of_wider_zero_free (d t : ℕ) (hmn : d+1 ≤ t+100)
    (hz : ReportWiderBoxesZeroFree (d+1) (t+100)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      RHHierarchy.atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) :=
  LiteralPrimeProductEndpoint.prove_grh_matrix_at_numerals d t
    (hasCharacterBounds_of_wider_zero_free (d+1) (t+100) (Nat.succ_pos _) hmn (by omega) hz)

/-- The same closed iPRA instance using the sharper resolution at both cutoffs. -/
theorem prove_grh_matrix_at_numerals_at_counted_precision (d t : ℕ) (hmn : d+1 ≤ t+100)
    (hz : ReportWiderBoxesZeroFree (d+1) (t+100)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      RHHierarchy.atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) :=
  LiteralPrimeProductEndpoint.prove_grh_matrix_at_numerals d t
    (hasCharacterBounds_at_counted_precision (d+1) (t+100) (Nat.succ_pos _) hmn (by omega) hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxReportEndpoint
