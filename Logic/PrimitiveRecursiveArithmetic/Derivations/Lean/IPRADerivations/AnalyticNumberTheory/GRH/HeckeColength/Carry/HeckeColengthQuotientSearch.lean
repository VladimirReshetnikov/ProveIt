import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthQuotientWitness
import IPRADerivations.Foundations.BoundedPairSearch

/-!
# A bounded search for the selected Hecke colength minor

A length-`m` selector has radix `2*m` for the two augmented column
blocks. A length-`d` quotient word has radix the same residue
modulus used by the determinant and the quotient test.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthQuotientSearch

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue term_subst naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.BoundedPairSearch
  (search subst_search limit subst_limit search_accepted search_of_witness)
open StandardArithmetic (eval_add eval_pw holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (digits_of_list)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthSelectedDeterminant (residueWordVector read_residue_word_vector_at)
open HeckeColengthPackedMinor (modulus width order)
open HeckeColengthSelectedDeterminant (selectedDeterminant subst_selectedDeterminant)
open HeckeColengthQuotientWitness (quotientWitnessBit subst_quotientWitnessBit)

set_option autoImplicit false
set_option maxHeartbeats 250000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Exclusive bound for all length-`m` choices of augmented columns. -/
def selectorBound (P : PTm k) : PTm k := pw (order P + order P) (order P)

/-- Exclusive bound for all residue vectors of the original basis width. -/
def quotientBound (P : PTm k) : PTm k := pw (modulus P) (width P)

ipra_subst selectorBound [subst_fstT, subst_sndT]
ipra_subst quotientBound [subst_fstT, subst_sndT]

private def testData (P C v a : PTm k) : PTm k := pairT (pairT P C) (pairT v a)

ipra_subst testData [subst_pairT]

/-- Verify the assigned selection and quotient from the original packet. -/
def selectedQuotientBit (P C v a W U : PTm k) : PTm k :=
  quotientWitnessBit P C (selectedDeterminant P v W C) a U

ipra_subst selectedQuotientBit [subst_selectedDeterminant, subst_quotientWitnessBit]

private def test : PTm 3 :=
  selectedQuotientBit (fstT (fstT (var 2))) (sndT (fstT (var 2)))
    (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

private theorem test_at (P C v a W U : PTm k) :
    Γ ⊢[PRAAx] inst3 test W U (testData P C v a) ≐ selectedQuotientBit P C v a W U := by
  simp only [test, testData, inst3, subst_selectedQuotientBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT v a)
  have va := snd_pair (Γ := Γ) (pairT P C) (pairT v a)
  ipra_congr (selectedQuotientBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      (congrFst va).eqTrans (fst_pair v a), (congrSnd va).eqTrans (snd_pair v a),
      .eqRefl W, .eqRefl U]

/-- The failure sentinel for the search over both actual words. -/
def searchLimit (P : PTm k) : PTm k := limit (selectorBound P) (quotientBound P)

ipra_subst searchLimit [subst_limit, subst_selectorBound, subst_quotientBound]

/-- Select the first bounded passing pair, or the failure sentinel. -/
def selectedQuotientSearch (P C v a : PTm k) : PTm k :=
  search test (selectorBound P) (quotientBound P) (testData P C v a)

ipra_subst selectedQuotientSearch [subst_search, subst_selectorBound, subst_quotientBound, subst_testData]

/-- A successful bounded search returns the actual bounded selection
and quotient words, which pass the original determinant test. -/
theorem selected_quotient_search_accepted (P C v a : PTm k)
    (h : Γ ⊢[PRAAx] lt (selectedQuotientSearch P C v a) (searchLimit P)) :
    let result := selectedQuotientSearch P C v a
    Γ ⊢[PRAAx] lt (fstT result) (selectorBound P) ⋏
      (lt (sndT result) (quotientBound P) ⋏
        selectedQuotientBit P C v a (fstT result) (sndT result) ≐ one) := by
  let result := selectedQuotientSearch P C v a
  have accept := search_accepted test (selectorBound P) (quotientBound P) (testData P C v a) h
  exact .andI accept.andE₁ (.andI accept.andE₂.andE₁
    ((test_at P C v a (fstT result) (sndT result)).eqSymm.eqTrans accept.andE₂.andE₂))

/-- Any two in-range words that pass make the same search succeed. -/
theorem selected_quotient_search_of_witness (P C v a W U : PTm k)
    (hW : Γ ⊢[PRAAx] lt W (selectorBound P)) (hU : Γ ⊢[PRAAx] lt U (quotientBound P))
    (h : Γ ⊢[PRAAx] selectedQuotientBit P C v a W U ≐ one) :
    Γ ⊢[PRAAx] lt (selectedQuotientSearch P C v a) (searchLimit P) :=
  search_of_witness test (selectorBound P) (quotientBound P) (testData P C v a) W U hW hU
    ((test_at P C v a W U).eqTrans h)

theorem read_selector_bound (P : PTm k) (e : Fin k → ℕ) :
    termValue (selectorBound P) e = (termValue (order P) e + termValue (order P) e)^termValue (order P) e := by
  rw [selectorBound, eval_pw, eval_add]

theorem read_quotient_bound (P : PTm k) (e : Fin k → ℕ) :
    termValue (quotientBound P) e = (termValue (modulus P) e)^termValue (width P) e := by
  rw [quotientBound, eval_pw]

private theorem read_quotient_bit_num (P C v a W U : PTm k) (e : Fin k → ℕ) :
    termValue (selectedQuotientBit P C v a W U) e =
      termValue (selectedQuotientBit P C v a (num (termValue W e)) (num (termValue U e))) e := by
  let B : PTm 6 := selectedQuotientBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
  have read (x y : PTm k) :
      termValue (selectedQuotientBit P C v a x y) e =
        termValue B (fun i => termValue (![P,C,v,a,x,y] i) e) := by
    rw [← term_subst]
    simp only [B, subst_selectedQuotientBit, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rfl
  rw [read, read]
  congr 1
  funext i
  fin_cases i <;> simp [eval_numeral]

/-- At every assignment the actual search succeeds exactly when two
natural words pass at their explicit numeric bounds. -/
theorem read_selected_quotient_search (P C v a : PTm k) (e : Fin k → ℕ) :
    termValue (selectedQuotientSearch P C v a) e < termValue (searchLimit P) e ↔
      ∃ W < (termValue (order P) e + termValue (order P) e)^termValue (order P) e,
        ∃ U < (termValue (modulus P) e)^termValue (width P) e,
          termValue (selectedQuotientBit P C v a (num W) (num U)) e = 1 := by
  let ret := selectedQuotientSearch P C v a
  let target := searchLimit P
  have oneValue : termValue (one : PTm k) e = 1 := eval_numeral 1 e
  constructor
  · intro h
    have imp := (Prf.impI (selected_quotient_search_accepted (Γ := [lt ret target]) P C v a Prf.hyp0) :
      [] ⊢[PRAAx] lt ret target ⟶ _)
    have success := naturalTerms_sound imp e (by simp) ((holds_lt ret target e).2 h)
    have l := (holds_lt _ _ e).1 success.1
    have r := (holds_lt _ _ e).1 success.2.1
    rw [read_selector_bound] at l
    rw [read_quotient_bound] at r
    have pass : termValue (selectedQuotientBit P C v a (fstT ret) (sndT ret)) e = termValue one e :=
      success.2.2
    rw [read_quotient_bit_num, oneValue] at pass
    exact ⟨termValue (fstT ret) e, l, termValue (sndT ret) e, r, pass⟩
  · rintro ⟨W, hW, U, hU, h⟩
    let L := lt (num W : PTm k) (selectorBound P)
    let R := lt (num U : PTm k) (quotientBound P)
    let Pass := selectedQuotientBit P C v a (num W) (num U) ≐ one
    have imp : ([] : List (Fm PTm k)) ⊢[PRAAx] L ⟶ R ⟶ Pass ⟶ lt ret target :=
      .impI (.impI (.impI (selected_quotient_search_of_witness P C v a (num W) (num U)
        Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0)))
    have hLeft : naturalTerms.Holds L e :=
      (holds_lt _ _ e).2 (by simpa only [eval_numeral, read_selector_bound] using hW)
    have hRight : naturalTerms.Holds R e :=
      (holds_lt _ _ e).2 (by simpa only [eval_numeral, read_quotient_bound] using hU)
    have hPass : naturalTerms.Holds Pass e := h.trans oneValue.symm
    exact (holds_lt ret target e).1 (naturalTerms_sound imp e (by simp) hLeft hRight hPass)

/-- Pack any finite residue vector as one of the candidates searched.
The modulus exceeds one at the original prime-power precision. -/
theorem exists_quotient_word (P : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue (modulus P) e)
    (u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e)) :
    ∃ U < termValue (quotientBound P) e, ∀ l,
      (termValue (entry (residueWordVector (modulus P) (width P) (num U)) (num l.val)) e :
        ZMod (termValue (modulus P) e)) = u l := by
  let q := termValue (modulus P) e
  haveI : NeZero q := ⟨by omega⟩
  let xs := List.ofFn (fun l => (u l).val)
  have bounded : ∀ x ∈ xs, x < q := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ZMod.val_lt _
  refine ⟨Nat.ofDigits q xs, ?_, ?_⟩
  · rw [read_quotient_bound]
    simpa only [xs, List.length_ofFn] using Nat.ofDigits_lt_base_pow_length hq bounded
  · intro l
    rw [read_residue_word_vector_at _ _ _ e (by omega), eval_numeral]
    have hd := digits_of_list q hq xs l.val (by simpa only [xs, List.length_ofFn] using l.isLt) bounded
    rw [show (Nat.ofDigits q xs / q ^ l.val) % q = (u l).val from
      hd.trans (List.getElem_ofFn ..), ZMod.natCast_zmod_val]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthQuotientSearch
