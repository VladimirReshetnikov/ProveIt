import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussian
import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminantTerms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Standard reading of the runtime determinant sign

The two primitive recursive inversion sums read the ordinary
inversion count of the permutation represented by the source word.
The two actual Gaussian sign branches then give the complex scalar
used by Mathlib's determinant.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RuntimeDeterminantSignReading

open_ipra
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (digit data inversionBit inversionColumn inversionRow inversionPrefix inversion_reflection inversion_cases
    inversion_column_at inversion_row_at inversions rowPrefix parity parity_cases)
open StandardArithmetic
  (eval_zero eval_succ eval_sumF eval_inst2 eval_eq eval_eq_single eval_two eval_add eval_mul holds_lt)
open StandardGaussian
  (readGaussian readGaussian_subst readGaussian_represented read_code readInteger readInteger_nat)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalMetric (qnegative qnegative_represents)
open GaussianPolynomialDeterminantTerms (signPoint sign_even sign_odd)

open scoped Fm BigOperators

variable {k : ℕ}

private theorem read_numeral (j : ℕ) (e : Fin k → ℕ) : termValue (num j) e = j := by
  induction j with
  | zero => exact eval_zero e
  | succ j ih => simp only [num, eval_succ, ih]

private theorem read_one (e : Fin k → ℕ) : termValue (one : PTm k) e = 1 :=
  (eval_succ zero e).trans (congrArg Nat.succ (eval_zero e))

private theorem eval_inversion_bit (m w i j : PTm k) (e : Fin k → ℕ) :
    termValue (inversionBit m w i j) e =
      if termValue i e < termValue j e ∧ termValue (digit m w j) e < termValue (digit m w i) e
      then 1 else 0 := by
  have he := naturalTerms_sound (inversion_reflection (Γ := []) m w i j) e (by simp)
  let P := termValue i e < termValue j e ∧ termValue (digit m w j) e < termValue (digit m w i) e
  have hP : naturalTerms.Holds (lt i j ⋏ lt (digit m w j) (digit m w i)) e ↔ P :=
    and_congr (holds_lt i j e) (holds_lt _ _ e)
  have hbit : termValue (inversionBit m w i j) e = 1 ↔ P := by
    have h : termValue (inversionBit m w i j) e = termValue one e ↔
        naturalTerms.Holds (lt i j ⋏ lt (digit m w j) (digit m w i)) e := ⟨he.1, he.2⟩
    rw [read_one e] at h
    exact h.trans hP
  have hc := naturalTerms_sound (inversion_cases (Γ := []) m w i j) e (by simp)
  change termValue (inversionBit m w i j) e = termValue zero e ∨
    termValue (inversionBit m w i j) e = termValue one e at hc
  rw [eval_zero e, read_one e] at hc
  by_cases h : P
  · simpa only [P, if_pos h] using hbit.mpr h
  · simpa only [P, if_neg h] using hc.resolve_right (fun hb => h (hbit.mp hb))

/-- Read the original two nested inversion sums from the numerical word. -/
theorem eval_inversions (m w : PTm k) (e : Fin k → ℕ) (σ : Equiv.Perm (Fin (termValue m e)))
    (hd : ∀ i : Fin (termValue m e), termValue (digit m w (num i.val)) e = (σ i).val) :
    termValue (inversions m w) e =
      ∑ i : Fin (termValue m e), ∑ j : Fin (termValue m e), if i < j ∧ σ j < σ i then 1 else 0 := by
  unfold inversions inversionPrefix
  rw [eval_sumF, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have outer := (eval_inst2 inversionRow (num i.val) (data m w) e).symm.trans
    (eval_eq e (inversion_row_at m w (num i.val)))
  simp only [read_numeral] at outer
  rw [outer, rowPrefix, eval_sumF, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have inner := (eval_inst2 inversionColumn (num j.val) (pairT (num i.val) (data m w)) e).symm.trans
    (eval_eq e (inversion_column_at m w (num i.val) (num j.val)))
  simp only [read_numeral] at inner
  rw [inner, eval_inversion_bit, hd i, hd j, read_numeral, read_numeral]
  rfl

private theorem inversion_sum_pairs {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j ∧ σ j < σ i then 1 else 0) =
      ∑ x ∈ Equiv.Perm.finPairsLT N, if σ x.1 < σ x.2 then 1 else 0 := by
  classical
  rw [Finset.sum_comm, Finset.sum_sigma', Finset.univ_sigma_univ]
  have hPairs : Equiv.Perm.finPairsLT N =
      (Finset.univ : Finset (Σ _ : Fin N, Fin N)).filter (fun x => x.2 < x.1) := by
    ext x
    simp only [Equiv.Perm.mem_finPairsLT, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hPairs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x.2 < x.1 <;> simp [hx]

private theorem signAux3_eq_signAux {N : ℕ} (σ : Equiv.Perm (Fin N))
    (s : Multiset (Fin N)) (hs : ∀ i, i ∈ s) :
    Equiv.Perm.signAux3 σ hs = Equiv.Perm.signAux σ := by
  revert hs
  refine Quotient.inductionOn s ?_
  intro l hl
  change Equiv.Perm.signAux2 l σ = Equiv.Perm.signAux σ
  symm
  simpa using Equiv.Perm.signAux_eq_signAux2 l σ (Equiv.refl _) (fun i _ => hl i)

private theorem sign_eq_inversion_power {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ (∑ i : Fin N, ∑ j : Fin N, if i < j ∧ σ j < σ i then 1 else 0) := by
  classical
  have h : Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
    unfold Equiv.Perm.sign
    exact signAux3_eq_signAux σ (Finset.univ : Finset (Fin N)).val (fun i => Finset.mem_univ i)
  rw [h, inversion_sum_pairs, ← Finset.prod_pow_eq_pow_sum, Equiv.Perm.signAux]
  apply Finset.prod_congr rfl
  intro x hx
  have hlt := Equiv.Perm.mem_finPairsLT.mp hx
  have hne : σ x.1 ≠ σ x.2 := fun h => hlt.ne (σ.injective h).symm
  by_cases h : σ x.1 < σ x.2
  · simp [h, h.le]
  · have h' : ¬ σ x.1 ≤ σ x.2 := fun a => h (lt_of_le_of_ne a hne)
    simp [h, h']

private theorem read_eq_of_eval_eq (e : Fin k → ℕ) {a b : PTm k}
    (h : termValue a e = termValue b e) : readGaussian a e = readGaussian b e := by
  have read_from_value (q : PTm k) :
      readGaussian q e = readGaussian (var 0 : PTm 1) (fun _ => termValue q e) := by
    simpa only [Syn.subst_var] using (readGaussian_subst (var 0 : PTm 1) (fun _ => q) e)
  rw [read_from_value a, read_from_value b, h]

private theorem read_qone (e : Fin k → ℕ) : readGaussian (qone : PTm k) e = 1 := by
  rw [qone, ComplexLogarithmRemainder.oneCode, StandardGaussian.read_ofGaussian _ _ _ e (le_refl _),
    readInteger_nat, readInteger_nat, eval_zero, read_one e]
  apply Complex.ext <;> simp

private theorem read_negative_qone (e : Fin k → ℕ) : readGaussian (qnegative (qone : PTm k)) e = -1 := by
  let a : PTm k := ComplexLogarithmRemainder.oneCode
  have repr : ([] : List (Fm PTm k)) ⊢[PRAAx] GaussianRationalHorner.represents qone a one :=
    GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _)
  have repr' := qnegative_represents qone a one repr
  rw [readGaussian_represented _ _ _ e repr' (by rw [read_one e]; decide),
    ComplexLogarithmRemainder.neg]
  have h := read_code (-ComplexLogarithmRemainder.re a) (-ComplexLogarithmRemainder.im a) e
  rw [h.1, h.2, read_one e]
  have h₀ := read_code (ZT.ofNat (one : PTm k)) (ZT.ofNat zero) e
  change readInteger (ComplexLogarithmRemainder.re a) e = _ ∧
    readInteger (ComplexLogarithmRemainder.im a) e = _ at h₀
  rw [readInteger_nat, readInteger_nat, read_one e, eval_zero] at h₀
  have neg_read (u : ZT k) : readInteger (-u) e = -readInteger u e := by
    unfold readInteger
    change (termValue u.neg e : ℝ) - termValue u.pos e = _
    ring
  rw [neg_read, neg_read, h₀.1, h₀.2]
  apply Complex.ext <;> simp

private theorem read_sign_point_power (m w : PTm k) (e : Fin k → ℕ) :
    readGaussian (signPoint m w) e = (-1 : ℂ) ^ termValue (inversions m w) e := by
  have h := eval_eq e (half_par (inversions m w))
  rw [eval_add, eval_mul, eval_two] at h
  change termValue (inversions m w) e = 2 * termValue (half (inversions m w)) e + termValue (parity m w) e at h
  rw [h, pow_add, pow_mul]
  have cases := naturalTerms_sound (parity_cases (Γ := []) m w) e (by simp)
  change termValue (parity m w) e = termValue zero e ∨ termValue (parity m w) e = termValue one e at cases
  rcases cases with h₀ | h₁
  · rw [read_eq_of_eval_eq e (eval_eq_single (A := parity m w ≐ zero) e h₀ (sign_even m w Prf.hyp0)), read_qone,
      h₀, eval_zero]
    norm_num
  · rw [read_eq_of_eval_eq e (eval_eq_single (A := parity m w ≐ one) e h₁ (sign_odd m w Prf.hyp0)), read_negative_qone,
      h₁, read_one e]
    norm_num

/-- The same coded parity gives the integral sign before choosing a
coefficient ring for the determinant. -/
theorem sign_eq_parity_power (m w : PTm k) (e : Fin k → ℕ)
    (σ : Equiv.Perm (Fin (termValue m e)))
    (hd : ∀ i : Fin (termValue m e), termValue (digit m w (num i.val)) e = (σ i).val) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ termValue (parity m w) e := by
  have h := eval_eq e (half_par (inversions m w))
  rw [eval_add, eval_mul, eval_two] at h
  change termValue (inversions m w) e =
    2 * termValue (half (inversions m w)) e + termValue (parity m w) e at h
  rw [sign_eq_inversion_power, ← eval_inversions m w e σ hd, h]
  push_cast
  rw [pow_add, pow_mul]
  norm_num

/-- The actual Gaussian sign at a word representing a permutation is
the complex scalar used by Mathlib's determinant. -/
theorem read_signPoint_eq_sign (m w : PTm k) (e : Fin k → ℕ) (σ : Equiv.Perm (Fin (termValue m e)))
    (hd : ∀ i : Fin (termValue m e), termValue (digit m w (num i.val)) e = (σ i).val) :
    readGaussian (signPoint m w) e = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  rw [read_sign_point_power, eval_inversions m w e σ hd, sign_eq_inversion_power]
  push_cast
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RuntimeDeterminantSignReading
