import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminant
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.GroupTheory.Perm.Finite

/-!
# The standard permutation of each retained determinant word
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RuntimeDeterminantPermutationReading

open_ipra
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (holds_le holds_lt eval_inst2 eval_pw eval_monus eval_succ eval_zero eval_quo eval_rem eval_var eval_shift)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count words words_nonempty digit word tuple range distinct distinctFrom entriesEqual permutation retained_valid retained_bound
    retained_position_unique word_lookup word_length horizon listed position encode encode_word word_unique)

open scoped Fm

variable {k : ℕ}

def entryValue (p i : ℕ) : ℕ := termValue (entry (var 0 : PTm 2) (var 1)) ![p,i]

theorem eval_entry (P i : PTm k) (e : Fin k → ℕ) :
    termValue (entry P i) e = entryValue (termValue P e) (termValue i e) := by
  have eq : inst2 (entry (var 0 : PTm 2) (var 1)) P i = entry P i := by
    simp only [inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← eq,eval_inst2]
  rfl

private theorem tuple_iff (P m : PTm k) (e : Fin k → ℕ) :
    naturalTerms.Holds (tuple P m) e ↔
      termValue (length P) e = termValue m e ∧
      (∀ i < termValue m e, entryValue (termValue P e) i < termValue m e) ∧
      (∀ i < termValue m e, ∀ j < i, entryValue (termValue P e) i ≠ entryValue (termValue P e) j) := by
  simp only [tuple,range,distinct,distinctFrom,neg,lt,le,TermModel.Holds,naturalTerms,
    eval_entry,eval_shift,eval_var,eval_monus,eval_succ,eval_zero,Fin.cases_zero,Nat.sub_eq_zero_iff_le,Nat.succ_le_iff]

private theorem entries_equal_iff (P Q m : PTm k) (e : Fin k → ℕ) :
    naturalTerms.Holds (entriesEqual P Q m) e ↔
      ∀ i < termValue m e, entryValue (termValue P e) i = entryValue (termValue Q e) i := by
  change (∀ i, naturalTerms.Holds (lt (var 0) (Syn.shift m)) (Fin.cases i e) →
    termValue (entry (Syn.shift P) (var 0)) (Fin.cases i e) =
      termValue (entry (Syn.shift Q) (var 0)) (Fin.cases i e)) ↔ _
  simp only [holds_lt,eval_entry,eval_shift,eval_var,Fin.cases_zero]

private theorem word_entry (m w : PTm k) (e : Fin k → ℕ) (i : ℕ) (hi : i < termValue m e) :
    entryValue (termValue (word m w) e) i = termValue (digit m w (num i)) e := by
  have gate : ([] : List (Fm PTm k)) ⊢[PRAAx]
      lt (num i : PTm k) m ⟶ entry (word m w) (num i) ≐ digit m w (num i) :=
    .impI (word_lookup m w (num i) Prf.hyp0)
  have e' := naturalTerms_sound gate e (by simp) ((holds_lt _ _ e).2 (by
    simpa only [eval_numeral] using hi))
  change termValue (entry (word m w) (num i)) e = termValue (digit m w (num i)) e at e'
  simpa only [eval_entry,eval_numeral] using e'

private theorem retained_tuple (m : PTm k) (e : Fin k → ℕ) (s : Fin (termValue (count m) e)) :
    naturalTerms.Holds (tuple (word m (wordCode m (num s.val))) m) e :=
  naturalTerms_sound
    (.impI (retained_valid (Γ := [lt (num s.val) (count m)]) m (num s.val) Prf.hyp0))
    e (by simp) ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using s.isLt))

private theorem retained_digit_lt (m : PTm k) (e : Fin k → ℕ)
    (s : Fin (termValue (count m) e)) (i : Fin (termValue m e)) :
    termValue (digit m (wordCode m (num s.val)) (num i.val)) e < termValue m e := by
  rw [← word_entry m _ e _ i.isLt]
  exact ((tuple_iff _ _ e).1 (retained_tuple m e s)).2.1 _ i.isLt

private theorem retained_digits_injective (m : PTm k) (e : Fin k → ℕ) (s : Fin (termValue (count m) e)) :
    Function.Injective (fun i : Fin (termValue m e) =>
      ⟨termValue (digit m (wordCode m (num s.val)) (num i.val)) e,retained_digit_lt m e s i⟩ :
        Fin (termValue m e) → Fin (termValue m e)) := by
  intro i j eq
  have h := congrArg Fin.val eq
  have dist := ((tuple_iff _ _ e).1 (retained_tuple m e s)).2.2
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact False.elim (dist j.val j.isLt i.val hlt ((word_entry m _ e _ j.isLt).trans
      (h.symm.trans (word_entry m _ e _ i.isLt).symm)))
  · exact he
  · exact False.elim (dist i.val i.isLt j.val hgt ((word_entry m _ e _ i.isLt).trans
      (h.trans (word_entry m _ e _ j.isLt).symm)))

/-- Decode the actual retained word as a permutation, with no missing rows. -/
noncomputable def retainedPermutation (m : PTm k) (e : Fin k → ℕ)
    (s : Fin (termValue (count m) e)) : Equiv.Perm (Fin (termValue m e)) :=
  Equiv.ofBijective _ ⟨retained_digits_injective m e s, Finite.injective_iff_surjective.mp (retained_digits_injective m e s)⟩

theorem retainedPermutation_digit (m : PTm k) (e : Fin k → ℕ)
    (s : Fin (termValue (count m) e)) (i : Fin (termValue m e)) :
    (retainedPermutation m e s i).val = termValue (digit m (wordCode m (num s.val)) (num i.val)) e := rfl

private theorem numerical_digit (m w i : PTm k) (e : Fin k → ℕ) (hm : 0 < termValue m e) :
    termValue (digit m w i) e = (termValue w e / termValue m e ^ termValue i e) % termValue m e := by
  have hp : 0 < termValue (pw m i) e := by rw [eval_pw]; exact Nat.pow_pos hm
  rw [digit,eval_rem _ _ e hm,eval_quo _ _ e hp,eval_pw]

private theorem retained_within (m : PTm k) (e : Fin k → ℕ) (s : Fin (termValue (count m) e)) :
    naturalTerms.Holds (lt (wordCode m (num s.val)) (horizon m)) e :=
  naturalTerms_sound
    (.impI (retained_bound (Γ := [lt (num s.val) (count m)]) m (num s.val) Prf.hyp0)) e
    (by simp) ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using s.isLt))

theorem retainedPermutation_injective (m : PTm k) (e : Fin k → ℕ) :
    Function.Injective (retainedPermutation m e) := by
  intro s t same
  let w := wordCode m (num s.val)
  let v := wordCode m (num t.val)
  have sameEntries : naturalTerms.Holds (entriesEqual (word m w) (word m v) m) e := by
    refine (entries_equal_iff _ _ _ e).2 fun j hj => ?_
    rw [word_entry m w e j hj,word_entry m v e j hj]
    exact congrArg Fin.val (congrFun (congrArg Equiv.toFun same) ⟨j,hj⟩)
  have pr : ([] : List (Fm PTm k)) ⊢[PRAAx] lt w (horizon m) ⟶ lt v (horizon m) ⟶
      entriesEqual (word m w) (word m v) m ⟶ w ≐ v :=
    .impI (.impI (.impI (word_unique m w v Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))
  have sameValue := naturalTerms_sound pr e (by simp) (retained_within m e s) (retained_within m e t) sameEntries
  have pos : ([] : List (Fm PTm k)) ⊢[PRAAx] lt (num s.val) (count m) ⟶ lt (num t.val) (count m) ⟶
      w ≐ v ⟶ (num s.val : PTm k) ≐ num t.val :=
    .impI (.impI (.impI (retained_position_unique m (num s.val) (num t.val)
      Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))
  have result := naturalTerms_sound pos e (by simp) ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using s.isLt))
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using t.isLt)) sameValue
  apply Fin.ext
  change termValue (num s.val : PTm k) e = termValue (num t.val : PTm k) e at result
  simpa only [eval_numeral] using result

/-- Read the indexed digit of a bounded list in ordinary radix notation. -/
theorem digits_of_list (b : ℕ) (hb : 1 < b) (xs : List ℕ) (j : ℕ) (hj : j < xs.length)
    (hd : ∀ x ∈ xs, x < b) :
    (Nat.ofDigits b xs / b ^ j) % b = xs[j] := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop j (by omega) xs hd, Nat.ofDigits_mod_eq_head!]
  have hdrop : 0 < (xs.drop j).length := by simp only [List.length_drop]; omega
  rw [List.head!_eq_getElem!, getElem!_pos (xs.drop j) 0 hdrop, List.getElem_drop]
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt (hd _ (List.getElem_mem hj))

theorem retainedPermutation_surjective (m : PTm k) (e : Fin k → ℕ) :
    Function.Surjective (retainedPermutation m e) := by
  intro σ
  let b := termValue m e
  by_cases hb : 1 < b
  · let xs := List.ofFn (fun i : Fin b => (σ i).val)
    let W : PTm k := num (Nat.ofDigits b xs)
    let P := word m W
    have digitBound (x : ℕ) (hx : x ∈ xs) : x < b := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (σ i).isLt
    have digitAt (i : Fin b) : termValue (digit m W (num i.val)) e = (σ i).val := by
      rw [numerical_digit _ _ _ e (by omega), eval_numeral, eval_numeral]
      have h := digits_of_list b hb xs i.val (by simpa only [xs,List.length_ofFn] using i.isLt) digitBound
      simpa only [xs,List.getElem_ofFn] using h
    have wordAt (i : ℕ) (hi : i < b) : entryValue (termValue P e) i = (σ ⟨i,hi⟩).val :=
      (word_entry m W e i hi).trans (digitAt ⟨i,hi⟩)
    have good : naturalTerms.Holds (tuple P m) e := by
      refine (tuple_iff _ _ _).2 ⟨StandardArithmetic.eval_eq e (word_length m W), ?_, ?_⟩
      · intro i hi
        rw [wordAt i hi]
        exact (σ ⟨i,hi⟩).isLt
      · intro i hi j hj hEq
        have jh : j < b := Nat.lt_trans hj hi
        rw [wordAt i hi, wordAt j jh] at hEq
        have same := congrArg Fin.val (σ.injective (Fin.ext hEq))
        exact (Nat.ne_of_gt hj) same
    have bound : naturalTerms.Holds (lt W (horizon m)) e := by
      refine (holds_lt _ _ e).2 ?_
      unfold horizon W
      rw [eval_numeral,eval_pw]
      simpa only [xs,List.length_ofFn] using Nat.ofDigits_lt_base_pow_length hb digitBound
    have found : ([] : List (Fm PTm k)) ⊢[PRAAx] tuple P m ⟶
      lt (position P m) (count m) ⋏ (entry (words m) (position P m) ≐ encode P m) :=
      .impI (listed P m Prf.hyp0)
    have pick := naturalTerms_sound found e (by simp) good
    let s : Fin (termValue (count m) e) := ⟨termValue (position P m) e,(holds_lt _ _ e).1 pick.1⟩
    refine ⟨s, ?_⟩
    have encoded : ([] : List (Fm PTm k)) ⊢[PRAAx] lt W (horizon m) ⟶ encode P m ≐ W :=
      .impI (encode_word m W Prf.hyp0)
    have eq : termValue (wordCode m (num s.val)) e = termValue W e := by
      have pEq : termValue (entry (words m) (position P m)) e = termValue (encode P m) e := pick.2
      unfold wordCode
      rw [eval_entry,eval_numeral]
      change entryValue (termValue (words m) e) (termValue (position P m) e) = _
      rw [← eval_entry,pEq]
      exact naturalTerms_sound encoded e (by simp) bound
    ext i
    rw [retainedPermutation_digit, numerical_digit _ _ _ e (by omega), eq,
      ← numerical_digit _ _ _ e (by omega)]
    exact digitAt i
  · have h := naturalTerms_sound (words_nonempty (Γ := []) m) e (by simp)
    have hne : 0 < termValue (count m) e := (holds_le _ _ e).1 h
    refine ⟨⟨0,hne⟩,?_⟩
    ext i
    have lhs := (retainedPermutation m e ⟨0,hne⟩ i).isLt
    have rhs := (σ i).isLt
    change _ < b at lhs rhs
    omega

/-- The literal stored enumeration ranges over every permutation exactly once. -/
noncomputable def retainedEquiv (m : PTm k) (e : Fin k → ℕ) :
    Fin (termValue (count m) e) ≃ Equiv.Perm (Fin (termValue m e)) :=
  Equiv.ofBijective (retainedPermutation m e) ⟨retainedPermutation_injective m e,retainedPermutation_surjective m e⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RuntimeDeterminantPermutationReading
