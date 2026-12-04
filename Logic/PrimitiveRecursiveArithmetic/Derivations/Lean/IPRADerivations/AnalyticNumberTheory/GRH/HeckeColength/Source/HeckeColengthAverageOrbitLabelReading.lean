import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitGeneratorReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageMonomialReading

/-! The complete generated orbit table uses exactly the original tensor
letters and original one-copy monomials as its ordinal labels. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitLabelReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthAverageMomentWeight (momentProfile)
open HeckeColengthAverageMonomialReading (MomentMonomials momentMonomialEquiv moment_monomial_equiv_reads)
open HeckeColengthAverageOrbitGeneratorReading (average_orbit_generator_cell_reads)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix)
open HeckeColengthExponentReading (word_eq_of_digits)
open HeckeColengthExponentWords (exponentCount exponentWords)
open RuntimeDeterminantPermutationReading (digits_of_list eval_entry)
open StandardArithmetic (eval_pw eval_mul eval_quo eval_rem)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {k : ℕ}

/-- The radix ordinal lists every tensor word in the source tensor basis. -/
noncomputable def tensorWordEquiv (K d : ℕ) (hK : 1 < K) : Fin (K^d) ≃ (Fin d → Fin K) := by
  let decode (v : Fin (K^d)) (l : Fin d) : Fin K := ⟨(v.val / K^l.val) % K, Nat.mod_lt _ (by omega)⟩
  refine Equiv.ofBijective decode ⟨?_, ?_⟩
  · intro i j h
    exact Fin.ext (word_eq_of_digits (by omega) i.isLt j.isLt fun l => congrArg Fin.val (congrFun h l))
  · intro x
    let L : List ℕ := List.ofFn fun l => (x l).val
    have small (u : ℕ) (h : u ∈ L) : u < K := by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp h
      exact (x l).isLt
    let i : Fin (K^d) := ⟨Nat.ofDigits K L, by
      simpa only [L, List.length_ofFn] using Nat.ofDigits_lt_base_pow_length hK small⟩
    refine ⟨i, funext fun l => Fin.ext ?_⟩
    have h := digits_of_list K hK L l.val (by simpa only [L, List.length_ofFn] using l.isLt) small
    simpa only [L, List.getElem_ofFn, i, decode] using h

/-- The actual row label of a generated orbit table. -/
noncomputable def orbitRowLabel (K d : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e) :
    Fin (termValue (pw K d) e) ≃ (Fin (termValue d e) → Fin (termValue K e)) :=
  (finCongr (eval_pw K d e)).trans (tensorWordEquiv (termValue K e) (termValue d e) hK)

/-- The actual column labels, including ineligible tensor words whose
columns are all zero. -/
noncomputable def orbitColumnLabel (K d : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e) :
    Fin (termValue (pw K d * exponentCount (momentProfile K d)) e) ≃
      (Fin (termValue d e) → Fin (termValue K e)) × MomentMonomials (termValue K e) (termValue d e) :=
  (finCongr (eval_mul (pw K d) (exponentCount (momentProfile K d)) e)).trans
    (finProdFinEquiv.symm.trans ((orbitRowLabel K d e hK).prodCongr (momentMonomialEquiv K d e)))

/-- After decoding the actual tested row and column ordinals, a generated
entry is the original padded integer orbit coefficient. -/
theorem average_orbit_generator_matches_source (K d a r t I w : PTm k) (e : Fin k → ℕ)
    (hK : 1 < termValue K e)
    (hI : termValue I e < termValue (pw K d) e)
    (hw : termValue w e < termValue (pw K d * exponentCount (momentProfile K d)) e) :
    let K' := termValue K e
    let d' := termValue d e
    let i := orbitRowLabel K d e hK ⟨termValue I e, hI⟩
    let col := orbitColumnLabel K d e hK ⟨termValue w e, hw⟩
    let j := col.1
    let γ := col.2.val
    let τ (b : Fin K') : ℕ := if b.val < termValue r e then 0 else 1
    let ρ (b : Fin K') : ℤ := (if b.val = termValue r e then 1 else 0) - (if b.val = termValue a e then 1 else 0)
    termValue (cell (orbitGeneratorMatrix K d a r t) I w) e =
      if (termValue t e : ℤ) < ∑ l : Fin d', ρ (j l) ∧
        (∀ z, (∑ l : Fin d', Finsupp.single (j l, i l) (1 : ℕ)) z = γ z) ∧
        (∀ l : Fin d', τ (i l) = τ (j l)) then 1 else 0 := by
  intro K' d' i col j γ τ ρ
  have positive : 0 < termValue K e := by omega
  let P := momentProfile K d
  let n := exponentCount P
  let s := termValue (pw K d) e
  have hn : 0 < termValue n e := by
    have hp : 0 < s * termValue n e := by simpa only [s, n, P, eval_mul] using Nat.zero_lt_of_lt hw
    by_contra! e0
    have zeroN : termValue n e = 0 := by omega
    rw [zeroN, Nat.mul_zero] at hp
    exact Nat.lt_irrefl _ hp
  let u : Fin (s * termValue n e) := ⟨termValue w e, by simpa only [s, n, P, eval_mul] using hw⟩
  let pair := (finProdFinEquiv.symm u : Fin s × Fin (termValue n e))
  have jp : pair.1.val = termValue (quo w n) e := by rw [eval_quo _ _ e hn]; rfl
  have mp : pair.2.val = termValue (rem w n) e := by rw [eval_rem _ _ e hn]; rfl
  have jLabel : j = orbitRowLabel K d e hK pair.1 := rfl
  have γLabel : γ = (momentMonomialEquiv K d e pair.2).val := rfl
  let dec (X : PTm k) (l : Fin d') : Fin K' := ⟨(termValue X e / K'^l.val) % K', Nat.mod_lt _ positive⟩
  have hi (l : Fin d') : dec I l = i l := by apply Fin.ext; rfl
  have hj (l : Fin d') : dec (quo w n) l = j l := by
    rw [jLabel]
    apply Fin.ext
    change (termValue (quo w n) e / K'^l.val) % K' = (pair.1.val / K'^l.val) % K'
    rw [jp]
  have hg (z : Fin K' × Fin K') :
      (termValue (entry (exponentWords P) (rem w n)) e / (d'+2)^(finProdFinEquiv z).val) % (d'+2) = γ z := by
    rw [γLabel, moment_monomial_equiv_reads]
    simp only [P, d', eval_entry, eval_numeral, mp]
  have direct := average_orbit_generator_cell_reads K d a r t I w e positive hI hw
  change termValue (cell (orbitGeneratorMatrix K d a r t) I w) e =
    if (termValue t e : ℤ) < ∑ l : Fin d', ρ (dec (quo w n) l) ∧
      (∀ z : Fin K' × Fin K', (∑ l : Fin d', Finsupp.single (dec (quo w n) l, dec I l) (1 : ℕ)) z =
        (termValue (entry (exponentWords P) (rem w n)) e / (d'+2)^(finProdFinEquiv z).val) % (d'+2)) ∧
      (∀ l : Fin d', τ (dec I l) = τ (dec (quo w n) l)) then 1 else 0 at direct
  simpa only [hi, hj, hg] using direct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitLabelReading
