import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthPairingDiagonalProvider

/-! Compute the original one-copy Schur moment coefficient weight at
prime-power precision, at the source exponent `rank² * f`. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageMomentWeight

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthDiagonalWeights (pairingWeight pairing_weight_mul_denominator)
open HeckeColengthExponentReading (exponentEquiv)
open HeckeColengthExponentWords (exponentProfile subst_exponentProfile degree letterCount variableCount exponentCount exponentWords)
open HeckeColengthPairingDiagonalProvider (pairing_weight_mul_cofactor)
open HeckeColengthPairingMultinomial (pairingDenominator retained_pairing_denominator_budget retained_pairing_denominator_reads)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- One generic matrix has exactly `K*K` variables and degree `d`. -/
def momentProfile (K d : PTm k) : PTm k := exponentProfile one (K*K) d
ipra_subst momentProfile [subst_exponentProfile, PTm.subst_mul, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

/-- The original multinomial at one retained generic-matrix monomial. -/
def momentDenominator (K d i : PTm k) : PTm k :=
  let P := momentProfile K d
  pairingDenominator P (entry (exponentWords P) i)

/-- The original `η = p^(K²*f) / multinomial`, at the working precision. -/
def momentWeight (K d i p h f : PTm k) : PTm k :=
  pairingWeight p h (K*K*f) (momentDenominator K d i)

/-- The one-copy denominator has positive value and costs at most `K²*f`
prime digits, exactly the original `exists_isAverage` payment. -/
theorem moment_denominator_budget (K d i p f : PTm k) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (exponentCount (momentProfile K d))) (hdeg : Γ ⊢[PRAAx] lt d (pw p f)) :
    let b := momentDenominator K d i
    Γ ⊢[PRAAx] (b ≐ succ (pred b)) ⋏ le (val p b) (K*K*f) := by
  intro b
  let P := momentProfile K d
  have label := fst_pair (Γ := Γ) (pairT one (K*K)) d
  have oneLetter : Γ ⊢[PRAAx] letterCount P ≐ one := label.fstE
  have count : Γ ⊢[PRAAx] variableCount P ≐ K*K := label.sndE
  have degreeRead : Γ ⊢[PRAAx] degree P ≐ d := snd_pair (pairT one (K*K)) d
  have hw := retained_pairing_denominator_budget P i p f hp hi (lt_congr degreeRead.eqSymm (.eqRefl _) hdeg)
  have budget := (congrMul oneLetter (congrMul count (.eqRefl f))).eqTrans (one_mul (K*K*f))
  exact .andI hw.andE₁ (le_congr (.eqRefl _) budget hw.andE₂)

/-- At each live monomial ordinal the computed weight pays the exact
one-copy scalar at the original prime-power precision. -/
theorem moment_weight_mul (K d i p h f : PTm k) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (exponentCount (momentProfile K d))) (hdeg : Γ ⊢[PRAAx] lt d (pw p f)) :
    Γ ⊢[PRAAx] rem (momentWeight K d i p h f * momentDenominator K d i) (pw p h) ≐
      rem (pw p (K*K*f)) (pw p h) := by
  have budget := moment_denominator_budget K d i p f hp hi hdeg
  exact pairing_weight_mul_denominator p h (K*K*f) (momentDenominator K d i) hp budget.andE₁ budget.andE₂

/-- The cofactor identity specifies the reduced integral quotient even
when the multinomial is not a unit modulo the working precision. -/
theorem moment_weight_mul_cofactor (K d i p h f : PTm k) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (exponentCount (momentProfile K d))) (hdeg : Γ ⊢[PRAAx] lt d (pw p f)) :
    let b := momentDenominator K d i
    let t := val p b
    Γ ⊢[PRAAx] rem (momentWeight K d i p h f * quo b (pw p t)) (pw p h) ≐
      rem (pw p (monus (K*K*f) t)) (pw p h) := by
  intro b t
  exact pairing_weight_mul_cofactor p h (K*K*f) b hp (moment_denominator_budget K d i p f hp hi hdeg).andE₁

/-- The read denominator is a single multinomial, using the original
monomial's retained coefficient coordinates. -/
theorem moment_denominator_reads (K d : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue (exponentCount (momentProfile K d)) e)) :
    let P := momentProfile K d
    let A := exponentEquiv P e i
    ∃ s : Fin (termValue (letterCount P) e), s.val = 0 ∧
      termValue (momentDenominator K d (num i.val)) e = Nat.multinomial Finset.univ (A.val s) := by
  intro P A
  have label : ([] : List (Fm PTm k)) ⊢[PRAAx] letterCount P ≐ one := (fst_pair (pairT one (K*K)) d).fstE
  have hN := StandardArithmetic.eval_eq e label
  rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e] at hN
  let s : Fin (termValue (letterCount P) e) := ⟨0, by omega⟩
  refine ⟨s, rfl, (retained_pairing_denominator_reads P e i).trans ?_⟩
  exact Finset.prod_eq_single s (fun t _ ht => False.elim (ht (Fin.ext (by have hb := t.isLt; dsimp [s]; omega))))
    (fun hs => False.elim (hs (Finset.mem_univ s)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageMomentWeight
