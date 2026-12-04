import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.QuarticOneSidedPrimeBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticGridSchedule

/-!
# Use the same scheduled right-hand grid in the quartic endpoint

A supplied positive margin selects a finite denominator. Its computed
grid accepts inside iPRA at the four report numerals, and the same grid
is used by the standard-model prime-power estimate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticOneSidedGridReading

open_ipra
open scoped BigOperators
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open ComplexQuarticBoxCover (InBox)
open ComplexQuarticGridSchedule (scheduledGridBit prove_scheduled_grid_at_numerals)
open ComplexQuarticGridCertificate (certified_grid_of_margin exists_certified_grid_iff_zero_free)
open OneSidedReportScale (reportL reportJ)
open QuarticCharacterReading (character)
open QuarticOneSidedPrimeBound (quartic_primePower_bound)
open StandardGaussianFiniteFolds (eval_numeral)

private theorem transport_margin {m m' L H D : ℕ}
    (hm : Nat.Prime (4*m+1)) (hm' : Nat.Prime (4*m'+1)) (eq : m' = m)
    (h : ∀ z, InBox L H z → (3 : ℝ)/D ≤ ‖(character m hm).LFunction z‖) :
    ∀ z, InBox L H z → (3 : ℝ)/D ≤ ‖(character m' hm').LFunction z‖ := by
  subst m'
  exact h

/-- At either report cutoff, the quantitative margin gives a closed object
grid proof and supplies the very same certified grid to the quartic bound. -/
theorem quartic_bound_and_grid_proof_of_margin (m n y : ℕ)
    (hn : 100 ≤ n) (hy : y = n ∨ y = 2*n) (hm : Nat.Prime (4*m+1)) (hq : 4*m+1 ≤ n)
    {μ : ℝ} (hμ : 0 < μ)
    (margin : ∀ z, InBox (reportL n) (reportJ (4*m+1) y+8) z → μ ≤ ‖(character m hm).LFunction z‖) :
    ∃ D, 0 < D ∧
      (([] : List (Fm PTm 0)) ⊢[PRAAx] scheduledGridBit
        (num m) (num (reportL n)) (num (reportJ (4*m+1) y+8)) (num D) ≐ one) ∧
      ‖∑ a ∈ Finset.range (y+1), (character m hm) a*(ArithmeticFunction.vonMangoldt a : ℝ)‖ ≤
        6500*Real.sqrt y*(reportL n : ℝ)^2 := by
  let L := reportL n
  let H := reportJ (4*m+1) y+8
  obtain ⟨D,hD⟩ := exists_nat_gt (3/μ)
  have Dreal : (0 : ℝ) < D := (show (0 : ℝ) < 3/μ by positivity).trans hD
  have Dpos : 0 < D := by exact_mod_cast Dreal
  have Lpos : 0 < L := Nat.succ_pos _
  have pay : (3 : ℝ)/D ≤ μ := by
    apply (div_le_iff₀ Dreal).2
    simpa only [_root_.mul_comm μ] using ((div_lt_iff₀ hμ).1 hD).le
  have h : ∀ z, InBox L H z → (3 : ℝ)/D ≤ ‖(character m hm).LFunction z‖ :=
    fun z hz => pay.trans (margin z hz)
  let e : Fin 0 → ℕ := Fin.elim0
  have hmp : Nat.Prime (4*termValue (num m) e+1) := by rwa [eval_numeral]
  have hL : 0 < termValue (num L) e := by rwa [eval_numeral]
  have hD' : 0 < termValue (num D) e := by rwa [eval_numeral]
  have h' : ∀ z, InBox (termValue (num L) e) (termValue (num H) e) z →
      (3 : ℝ)/termValue (num D) e ≤ ‖(character (termValue (num m) e) hmp).LFunction z‖ := by
    simpa only [eval_numeral] using transport_margin hm hmp (eval_numeral m e) h
  have obj := prove_scheduled_grid_at_numerals (num m) (num L) (num H) (num D) e hmp hL hD' h'
  have id : (fun i => num (e i)) = (var : Fin 0 → PTm 0) := funext fun i => i.elim0
  rw [id, Fm.subst_id] at obj
  exact ⟨D, Dpos, obj, quartic_primePower_bound m n y D hn hy hm hq Dpos
    (certified_grid_of_margin m L H D hm Lpos Dpos h)⟩

/-- Standard-model zero-freeness on the exact right box also suffices,
by the checked compactness construction of a positive grid certificate. -/
theorem quartic_bound_of_zero_free (m n y : ℕ)
    (hn : 100 ≤ n) (hy : y = n ∨ y = 2*n) (hm : Nat.Prime (4*m+1)) (hq : 4*m+1 ≤ n)
    (zeroFree : ∀ z, InBox (reportL n) (reportJ (4*m+1) y+8) z → (character m hm).LFunction z ≠ 0) :
    ‖∑ a ∈ Finset.range (y+1), (character m hm) a*(ArithmeticFunction.vonMangoldt a : ℝ)‖ ≤
      6500*Real.sqrt y*(reportL n : ℝ)^2 := by
  have Lpos : 0 < reportL n := Nat.succ_pos _
  obtain ⟨D, Dpos, grid⟩ :=
    (exists_certified_grid_iff_zero_free m (reportL n) (reportJ (4*m+1) y+8) hm Lpos).2 zeroFree
  exact quartic_primePower_bound m n y D hn hy hm hq Dpos grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticOneSidedGridReading
