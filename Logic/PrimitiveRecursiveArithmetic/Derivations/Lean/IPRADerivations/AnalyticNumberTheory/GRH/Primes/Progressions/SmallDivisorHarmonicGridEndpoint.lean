import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorHarmonicLogTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalReportGridAcceptance

/-!
# Accepted report grids supply the actual harmonic check at numerals

Only the positive divisors within the square-root cutoff are used. For a
nonprincipal character the accepted grids must concern the same exponent
table that matches that character.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallDivisorHarmonicGridEndpoint

open_ipra
open Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open StandardArithmetic
open StandardGaussianFiniteFolds (eval_numeral)
open LiteralCharacterBounds (PrincipalEvidence NonprincipalEvidence characterAtNumeral
  nonprincipalReportGrid hasCharacterBounds_of_gridEvidence)
open ComparatorHarmonicLogTransfer (HasSmallDivisorCharacterBounds reportSmallDivisorHarmonicSyntax
  prove_small_divisor_harmonic_at_numerals)
open OneSidedReportScale (reportJ reportL)
open OneSidedReportScaleTerms (reportJT reportLT read_reportJT read_reportLT)
open ReportGridAcceptance (principalAt read_principalAt)
open NonprincipalReportGridAcceptance (nonprincipalAt read_nonprincipalAt)
open CountedGridResolutionTerm (resolutionT read_resolutionT)
open WiderBoxCountedMargin (resolution resolution_pos)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentRightBox (GridCertified vertexGuard_iff)
open NonprincipalExponentTaylorTable (computedApproximant)
open PrincipalRightGridFormula (denominatorT samplingPrecisionT read_denominatorT read_samplingPrecisionT)
open PrincipalRightBoxGrid (denominator meshBase first vertex)
open PrincipalApproximantBounds (derivativeCap)

variable {k : ℕ}

/-- Reading the mesh as a family of inequalities depends only on the natural input values. -/
theorem gridAt_values (C q h J L H D : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e) :
    let S := denominator (termValue q e) (termValue L e) (termValue H e) (termValue D e)
    GridCertified C q h J L H D e ↔
      ∀ i j : ℕ, i < 4*S+1 → j < 2*termValue H e*S+1 →
        first (termValue q e) (termValue L e) (termValue H e) (termValue D e) ≤ i →
        1/(termValue D e : ℝ) ≤ ‖(computedApproximant C q h J (samplingPrecisionT D) e).eval
          (vertex S (termValue H e) i j)‖ := by
  let S := denominatorT q L H D
  have hS : 0 < termValue S e := by
    rw [show termValue S e = denominator (termValue q e) (termValue L e) (termValue H e)
      (termValue D e) from read_denominatorT _ _ _ _ _]
    unfold denominator meshBase derivativeCap
    positivity
  constructor
  · intro hg i j hi hj ha
    have p := hg ⟨i,hi⟩ ⟨j,hj⟩ ha
    have a := (vertexGuard_iff C q h J (samplingPrecisionT D) D S H (num i) (num j) e hD hS).1 p
    simpa only [S, read_denominatorT, eval_numeral] using a
  · intro hg i j ha
    have p := hg i.val j.val i.isLt j.isLt ha
    apply (vertexGuard_iff C q h J (samplingPrecisionT D) D S H (num i.val) (num j.val) e hD hS).2
    simpa only [S, read_denominatorT, eval_numeral] using p

private theorem gridAt_congr_schedule (C q h J L H D J' L' H' D' : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e)
    (j : termValue J e = termValue J' e) (l : termValue L e = termValue L' e)
    (a : termValue H e = termValue H' e) (d : termValue D e = termValue D' e) :
    GridCertified C q h J L H D e ↔ GridCertified C q h J' L' H' D' e := by
  have x := gridAt_values C q h J L H D e hq hL hD
  have y := gridAt_values C q h J' L' H' D' e hq (l ▸ hL) (d ▸ hD)
  dsimp only at x y
  rw [x,y]
  simp only [computedApproximant, read_samplingPrecisionT, j,l,a,d]

/-- A principal bit accepted at the scheduled resolution is the literal
principal grid evidence used in the contour bound. -/
theorem principalEvidence_of_report_acceptance (q n y : ℕ) (hq : 0 < q)
    (h : termValue (principalAt (num q) (num n) (num y) : PTm 0) Fin.elim0 = 1) :
    PrincipalEvidence q n y := by
  let J := reportJ q y
  let L := reportL n
  have nq : 0 < termValue (num q : PTm 0) Fin.elim0 := by rwa [eval_numeral]
  have cert := (read_principalAt (num q) (num n) (num y) Fin.elim0 nq).1 h
  refine ⟨resolution q L (J+8), resolution_pos _ _ _, ?_⟩
  simpa only [eval_numeral, J, L] using cert

set_option maxRecDepth 1500 in
/-- A nonprincipal bit provides the scheduled grid for the same matching
exponent table. The computed and literal schedule terms have identical values. -/
theorem nonprincipalEvidence_of_report_acceptance {q n y h : ℕ} (χ : DirichletCharacter ℂ q)
    (C : PTm 0) (hq : 0 < q) (hh : 0 < h)
    (hm : TableMatches C (num q) (num h) Fin.elim0 (characterAtNumeral χ))
    (hb : termValue (nonprincipalAt C (num q) (num h) (num n) (num y)) Fin.elim0 = 1) :
    NonprincipalEvidence χ n y := by
  let e : Fin 0 → ℕ := Fin.elim0
  let Q : PTm 0 := num q
  let A : PTm 0 := num h
  let J := reportJT Q (num y)
  let L := reportLT (num n : PTm 0)
  let H := J+num 8
  let D := resolutionT Q L H
  let δ := resolution q (reportL n) (reportJ q y+8)
  have qr : 0 < termValue Q e := by rwa [eval_numeral]
  have jr : termValue J e = reportJ q y := by simp only [J, Q, read_reportJT, eval_numeral]
  have lr : termValue L e = reportL n := by simp only [L, read_reportLT, eval_numeral]
  have hr : termValue H e = reportJ q y+8 := by simp only [H, eval_add, eval_numeral, jr]
  have dr : termValue D e = δ := by simp only [D, δ, Q, read_resolutionT, eval_numeral, lr, hr]
  have hL : 0 < termValue L e := by rw [lr]; exact Nat.succ_pos _
  have hδ : 0 < δ := resolution_pos _ _ _
  have hD : 0 < termValue D e := by rwa [dr]
  have cert := (read_nonprincipalAt C Q A (num n) (num y) e qr).1 hb
  have sch := gridAt_congr_schedule C Q A J L H D (num (reportJ q y))
    (num (reportL n)) (num (reportJ q y+8)) (num δ) e qr hL hD
    (jr.trans (eval_numeral _ e).symm) (lr.trans (eval_numeral _ e).symm)
    (hr.trans (eval_numeral _ e).symm) (dr.trans (eval_numeral _ e).symm)
  refine ⟨C,h,δ,hh,hδ,hm,?_⟩
  have hlit : 0 < termValue (num (reportL n) : PTm 0) e := (eval_numeral _ e).symm ▸ Nat.succ_pos _
  have dlit : 0 < termValue (num δ : PTm 0) e := (eval_numeral _ e).symm ▸ hδ
  exact (NonprincipalExponentGridFormula.holds_gridFormula_iff C Q A (num (reportJ q y)) (num (reportL n))
    (num (reportJ q y+8)) (num δ) e qr hlit dlit).2 (sch.1 cert)

/-- Applying the full divisor-family contour receiver to each small
modulus only uses evidence for small divisors of the original modulus. -/
theorem hasSmallDivisorCharacterBounds_of_gridEvidence (m n : ℕ) (hn : 100 ≤ n)
    (hp : ∀ q, 0 < q → q ≤ n.sqrt → q ∣ m →
      ∀ y : ℕ, y = n ∨ y = 2*n → PrincipalEvidence q n y)
    (hnp : ∀ q, 0 < q → q ≤ n.sqrt → q ∣ m →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ y : ℕ, y = n ∨ y = 2*n → NonprincipalEvidence χ n y) :
    HasSmallDivisorCharacterBounds m n := by
  intro q hq hqSmall hqm
  have hr (r : ℕ) (h : r ∈ q.divisors) : 0 < r ∧ r ≤ n.sqrt ∧ r ∣ m := by
    have hrq := Nat.dvd_of_mem_divisors h
    exact ⟨Nat.pos_of_mem_divisors h, (Nat.le_of_dvd hq hrq).trans hqSmall, hrq.trans hqm⟩
  have hc := hasCharacterBounds_of_gridEvidence q n hq (hqSmall.trans (Nat.sqrt_le_self _)) hn
    (fun r h y hy => hp r (hr r h).1 (hr r h).2.1 (hr r h).2.2 y hy)
    (fun r h χ hχ y hy => hnp r (hr r h).1 (hr r h).2.1 (hr r h).2.2 χ hχ y hy)
  exact hc q (Nat.mem_divisors.mpr ⟨dvd_rfl,hq.ne'⟩)

/-- Accepted literal grids and matching exponent tables for the small
divisor moduli suffice for a closed iPRA proof of the bounded harmonic
check at the given inputs. The same table is used at both cutoffs. -/
theorem prove_small_divisor_harmonic_of_accepted_grids (d t : ℕ)
    (hp : ∀ q, 0 < q → q ≤ (t+100).sqrt → q ∣ d+1 →
      ∀ y : ℕ, y = t+100 ∨ y = 2*(t+100) →
        termValue (principalAt (num q) (num (t+100)) (num y) : PTm 0) Fin.elim0 = 1)
    (hnp : ∀ q, 0 < q → q ≤ (t+100).sqrt → q ∣ d+1 →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∃ (C : PTm 0) (h : ℕ), 0 < h ∧
          TableMatches C (num q) (num h) Fin.elim0 (characterAtNumeral χ) ∧
          ∀ y : ℕ, y = t+100 ∨ y = 2*(t+100) →
            termValue (nonprincipalAt C (num q) (num h) (num (t+100)) (num y)) Fin.elim0 = 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (formula reportSmallDivisorHarmonicSyntax).subst (fun i => num (![t,d] i)) := by
  apply prove_small_divisor_harmonic_at_numerals
  refine hasSmallDivisorCharacterBounds_of_gridEvidence (d+1) (t+100) (by omega) ?_ ?_
  · intro q hq hsmall hd y hy
    exact principalEvidence_of_report_acceptance q (t+100) y hq (hp q hq hsmall hd y hy)
  · intro q hq hsmall hd χ hχ y hy
    obtain ⟨C,h,hh,hm,hbits⟩ := hnp q hq hsmall hd χ hχ
    exact nonprincipalEvidence_of_report_acceptance χ C hq hh hm (hbits y hy)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallDivisorHarmonicGridEndpoint
