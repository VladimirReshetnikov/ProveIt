import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedCharacterTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.PrincipalOneSidedPrimeBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentPrimeBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentGridFormula

/-!
# The actual divisor family from finite character grids

For each divisor modulus and each of the two report cutoffs, principal
and nonprincipal characters use their respective literal split
receivers. The grid evidence is for the same exponent table as the
nonprincipal splitter. The resulting ordinary bounds can be reflected
at fixed numerals by the existing GRH matrix receiver.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralCharacterBounds

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open OneSidedCharacterTransfer (HasCharacterBounds primePowerSum principalCoefficient)
open OneSidedReportScale (reportJ reportL reportH)
open NonprincipalExponentCoefficient (TableMatches)
open StandardGaussianFiniteFolds (eval_numeral)
open DirichletCharacter
open scoped Fm BigOperators

private def castCharacter {d q : ℕ} (h : d = q) (χ : DirichletCharacter ℂ d) :
    DirichletCharacter ℂ q := h ▸ χ

private theorem castCharacter_apply_nat {d q : ℕ} (h : d = q) (χ : DirichletCharacter ℂ d) (a : ℕ) :
    castCharacter h χ a = χ a := by
  subst q
  rfl

private theorem castCharacter_ne_one {d q : ℕ} (h : d = q) (χ : DirichletCharacter ℂ d)
    (hn : χ ≠ 1) : castCharacter h χ ≠ 1 := by
  subst q
  exact hn

private theorem castCharacter_LFunction {d q : ℕ} [NeZero d] [NeZero q]
    (h : d = q) (χ : DirichletCharacter ℂ d) :
    (castCharacter h χ).LFunction = χ.LFunction := by
  subst q
  rfl

/-- Read a fixed modulus through its literal object numeral. -/
def characterAtNumeral {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (termValue (num q : PTm 0) Fin.elim0) :=
  castCharacter (eval_numeral q (Fin.elim0 : Fin 0 → ℕ)).symm χ

@[simp] theorem characterAtNumeral_apply_nat {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ) :
    characterAtNumeral χ a = χ a :=
  castCharacter_apply_nat _ χ a

theorem characterAtNumeral_ne_one {q : ℕ} (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) :
    characterAtNumeral χ ≠ 1 :=
  castCharacter_ne_one _ χ hn

theorem characterAtNumeral_LFunction {q : ℕ} [NeZero q]
    [NeZero (termValue (num q : PTm 0) Fin.elim0)] (χ : DirichletCharacter ℂ q) :
    (characterAtNumeral χ).LFunction = χ.LFunction :=
  castCharacter_LFunction _ χ

/-- The grid formula at the original report numerals for a principal factor. -/
noncomputable abbrev principalReportGrid (q n y D : ℕ) : Fm PTm 0 :=
  PrincipalRightGridFormula.gridFormula (num q) (num (reportJ q y)) (num (reportL n))
    (num (reportJ q y+8)) (num D)

/-- The grid formula at the original report numerals for the supplied exponent table. -/
noncomputable abbrev nonprincipalReportGrid (C : PTm 0) (q h n y D : ℕ) : Fm PTm 0 :=
  NonprincipalExponentGridFormula.gridFormula C (num q) (num h) (num (reportJ q y)) (num (reportL n))
    (num (reportJ q y+8)) (num D)

def PrincipalEvidence (q n y : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ PrincipalRightRationalGrid.GridCertified q (reportJ q y) (reportL n) (reportJ q y+8) D

def NonprincipalEvidence {q : ℕ} (χ : DirichletCharacter ℂ q) (n y : ℕ) : Prop :=
  ∃ (C : PTm 0) (h D : ℕ), 0 < h ∧ 0 < D ∧
    TableMatches C (num q) (num h) Fin.elim0 (characterAtNumeral χ) ∧
    naturalTerms.Holds (nonprincipalReportGrid C q h n y D) Fin.elim0

private theorem nonprincipal_bound_at_numerals {q n y : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0 < q) (hq₀ : q ≤ n) (hχ : χ ≠ 1) (hn : 100 ≤ n) (hy : y = n ∨ y = 2*n)
    (h : NonprincipalEvidence χ n y) :
    ‖primePowerSum χ y‖ ≤ 6500*Real.sqrt y*(reportL n : ℝ)^2 := by
  obtain ⟨C,h,D,hh,hD,hrows,hcert⟩ := h
  let e : Fin 0 → ℕ := Fin.elim0
  let Q : PTm 0 := num q
  let A : PTm 0 := num h
  let J : PTm 0 := num (reportJ q y)
  let L : PTm 0 := num (reportL n)
  let H : PTm 0 := num (reportJ q y+8)
  let E : PTm 0 := num D
  let Y : PTm 0 := num (y+reportH y)
  let ψ := characterAtNumeral χ
  have hqe : 0 < termValue Q e := by simpa only [Q,eval_numeral] using hq
  letI : NeZero (termValue Q e) := ⟨hqe.ne'⟩
  have hLe : 0 < termValue L e := by simp only [L,eval_numeral,reportL,Nat.succ_pos]
  have hDe : 0 < termValue E e := by simpa only [E,eval_numeral] using hD
  have hg := (NonprincipalExponentGridFormula.holds_gridFormula_iff C Q A J L H E e hqe hLe hDe).1 hcert
  have hA : 0 < termValue A e := by simpa only [A,eval_numeral] using hh
  have hq' : termValue Q e ≤ n := by simpa only [Q,eval_numeral] using hq₀
  have hJ : termValue J e = reportJ (termValue Q e) y := by simp only [J,Q,eval_numeral]
  have hL : termValue L e = reportL n := eval_numeral _ _
  have hH : termValue H e = termValue J e+8 := by simp only [H,J,eval_numeral]
  have hY : termValue Y e = y+reportH y := eval_numeral _ _
  have hb := NonprincipalExponentPrimeBound.report_primePower_bound C Q A J L H E Y e n y ψ
    (characterAtNumeral_ne_one χ hχ) hA hrows hn hy hq' hJ hL hH hDe hY hg
  change ‖primePowerSum ψ y‖ ≤ _ at hb
  have hs : primePowerSum ψ y = primePowerSum χ y := by
    unfold primePowerSum
    exact Finset.sum_congr rfl fun a _ => by rw [characterAtNumeral_apply_nat]
  rwa [hs,hL] at hb

/-- For every character of every divisor, the matching finite grids
at the two literal cutoffs supply the ordinary centered bounds. -/
theorem hasCharacterBounds_of_gridEvidence (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hn : 100 ≤ n)
    (hp : ∀ q ∈ m.divisors, ∀ y : ℕ, y = n ∨ y = 2*n → PrincipalEvidence q n y)
    (hnp : ∀ q ∈ m.divisors, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ y : ℕ, y = n ∨ y = 2*n → NonprincipalEvidence χ n y) :
    HasCharacterBounds m n 6500 (reportL n : ℝ) := by
  classical
  intro q hqmem χ y hy
  have hq := Nat.pos_of_mem_divisors hqmem
  have hqn := (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hqmem)).trans hmn
  by_cases hχ : χ = 1
  · subst χ
    obtain ⟨D,hD,hgrid⟩ := hp q hqmem y hy
    have hb := PrincipalOneSidedPrimeBound.principal_primePower_bound q n y D hn hy hq hqn hD hgrid
    simpa only [principalCoefficient,if_pos rfl,ite_true,MulOneClass.one_mul,primePowerSum] using hb
  · simpa only [principalCoefficient,if_neg hχ,MulZeroClass.zero_mul,sub_zero] using
      nonprincipal_bound_at_numerals χ hq hqn hχ hn hy (hnp q hqmem χ hχ y hy)

/-- A closed object proof of the principal grid formula supplies the
finite grid evidence consumed by the ordinary contour. -/
theorem principalEvidence_of_proof {q n y D : ℕ} (hq : 0 < q) (hD : 0 < D)
    (h : ([] : List (Fm PTm 0)) ⊢[PRAAx] principalReportGrid q n y D) :
    PrincipalEvidence q n y := by
  let e : Fin 0 → ℕ := Fin.elim0
  have he := (PrincipalRightGridFormula.holds_gridFormula_iff (num q) (num (reportJ q y))
    (num (reportL n)) (num (reportJ q y+8)) (num D) e (by rwa [eval_numeral])
    (by simp only [eval_numeral,reportL,Nat.succ_pos]) (by rwa [eval_numeral])).1
    (naturalTerms_sound h e (by simp))
  exact ⟨D,hD,by simpa only [eval_numeral] using he⟩

/-- Exact exponent-table matching and a closed proof of its grid formula
supply evidence for the nonprincipal contour. -/
theorem nonprincipalEvidence_of_proof {q n y h D : ℕ} (χ : DirichletCharacter ℂ q) (C : PTm 0)
    (hh : 0 < h) (hD : 0 < D) (hrows : TableMatches C (num q) (num h) Fin.elim0 (characterAtNumeral χ))
    (hgrid : ([] : List (Fm PTm 0)) ⊢[PRAAx] nonprincipalReportGrid C q h n y D) :
    NonprincipalEvidence χ n y :=
  ⟨C,h,D,hh,hD,hrows,naturalTerms_sound hgrid Fin.elim0 (by simp)⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralCharacterBounds
