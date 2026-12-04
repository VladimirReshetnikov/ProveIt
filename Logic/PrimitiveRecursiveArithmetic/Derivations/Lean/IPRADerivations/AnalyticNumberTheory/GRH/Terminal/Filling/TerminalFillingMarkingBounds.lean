import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkingReading

/-!
# Bounds for the finite source marking search

Each usable row code and each word height is bounded by the raw
diagram code. Constant native sequences bound the three nested
levels of the marking codec. The number of all possible filling
words bounds the cardinality of any distinct source family.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkingBounds

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry sequence subst_sequence stack stack_succ)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open StandardArithmetic (holds_le eval_succ eval_pw eval_mul eval_add eval_ap2)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalDiagramRadix (first_projection_le second_projection_le entry_le_code)
open TerminalFillingMarkingReading (Columns Filling Height Rows fillingFamilyCode)
open TerminalFillingProductAction (dimension height)
open TerminalSignedTableReading (vectorCode vector_le_constant)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exclusive bound on the cardinality of any distinct source family. -/
def markingCountBound (D d : PTm k) : PTm k :=
  succ (pw (pw (succ D) D) d)

ipra_subst markingCountBound [pw,subst_ap2,ConciseIPRA.PTm.subst_succ]

private def rowWordCap (D : PTm k) : PTm k := sequence (var 1) D D

private def fillingCodeCap (D d : PTm k) : PTm k := sequence (var 1) d (rowWordCap D)

/-- The exclusive code bound for the whole marking, at the computed row-count cap. -/
def markingCodeBound (D d : PTm k) : PTm k :=
  succ (sequence (var 1) (markingCountBound D d) (fillingCodeCap D d))

ipra_subst rowWordCap [subst_sequence]
ipra_subst fillingCodeCap [subst_sequence,subst_rowWordCap]
ipra_subst markingCodeBound [subst_sequence,subst_markingCountBound,subst_fillingCodeCap,
  ConciseIPRA.PTm.subst_succ]

private theorem heights_le_diagram (D d : PTm k) (e : Fin k → ℕ) (j : Columns d e) :
    termValue (height (entry D (num j.val))) e ≤ termValue D e := by
  let x := entry D (num j.val)
  have h : ([] : List (Fm PTm k)) ⊢[PRAAx] le (height x) D :=
    le_trans (second_projection_le (sndT x)) (le_trans (second_projection_le x) (entry_le_code D _))
  exact (holds_le _ _ e).1 (naturalTerms_sound h e (by simp))

private theorem dimensions_le_diagram (D d : PTm k) (e : Fin k → ℕ) (j : Columns d e) :
    termValue (dimension (entry D (num j.val))) e ≤ termValue D e := by
  let x := entry D (num j.val)
  have h : ([] : List (Fm PTm k)) ⊢[PRAAx] le (dimension x) D :=
    le_trans (first_projection_le (sndT x)) (le_trans (second_projection_le x) (entry_le_code D _))
  exact (holds_le _ _ e).1 (naturalTerms_sound h e (by simp))

/-- Count all possible filling words, with the height and alphabet of each column. -/
theorem filling_card_lt_marking_count_bound (D d : PTm k) (e : Fin k → ℕ) :
    Fintype.card (Filling D d e) < termValue (markingCountBound D d) e := by
  classical
  rw [markingCountBound, eval_succ, eval_pw, eval_pw, eval_succ, Nat.lt_succ_iff]
  unfold Filling
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _j : Columns d e, (termValue D e + 1) ^ termValue D e := by
      apply Finset.prod_le_prod' fun j _ => ?_
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact (Nat.pow_le_pow_left (Nat.le_succ_of_le (dimensions_le_diagram D d e j)) _).trans
        (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (heights_le_diagram D d e j))
    _ = _ := by simp [Columns]

/-- Any distinct family of fillings has count below the actual bound term. -/
theorem count_lt_marking_count_bound (D d count : PTm k) (e : Fin k → ℕ)
    (T : Fin (termValue count e) → Filling D d e) (hT : Function.Injective T) :
    termValue count e < termValue (markingCountBound D d) e := by
  have le := Fintype.card_le_of_injective T hT
  rw [Fintype.card_fin] at le
  exact le.trans_lt (filling_card_lt_marking_count_bound D d e)

/-- Raising the number of repetitions can only raise the coded stack. -/
private theorem repeat_stack_mono (x : PTm k) {a b : ℕ} (h : a ≤ b) :
    Γ ⊢[PRAAx] le (stack (var 1) (num a) x) (stack (var 1) (num b) x) := by
  induction h with
  | refl => exact le_refl _
  | @step b h ih =>
    let q := stack (var 1) (num b) x
    have step : Γ ⊢[PRAAx] stack (var 1) (num (b + 1)) x ≐ pairT x q := by
      simpa only [num,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,q] using
        stack_succ (var 1) (num b) x
    exact le_trans ih (le_congr (snd_pair x q) step.eqSymm (second_projection_le (pairT x q)))

private theorem bounded_vector_code {a b : ℕ} (v : Fin a → PTm k) (x : PTm k) (hab : a ≤ b)
    (hv : ∀ i, Γ ⊢[PRAAx] le (v i) x) :
    Γ ⊢[PRAAx] le (vectorCode v) (sequence (var 1) (num b) x) :=
  le_trans (vector_le_constant v x hv) (pairT_mono (num_le hab) (repeat_stack_mono x hab))

/-- The literal code of a source family within the count cap fits the computed code bound. -/
theorem family_code_lt_marking_code_bound (D d count : PTm k) (e : Fin k → ℕ)
    (T : Fin (termValue count e) → Filling D d e)
    (hcount : termValue count e ≤ termValue (markingCountBound D d) e) :
    termValue (fillingFamilyCode D d count e T) e < termValue (markingCodeBound D d) e := by
  let maxD : PTm k := num (termValue D e)
  let nd : PTm k := num (termValue d e)
  let nc : PTm k := num (termValue (markingCountBound D d) e)
  let words := sequence (var 1) maxD maxD
  let fillings := sequence (var 1) nd words
  have hcode : ([] : List (Fm PTm k)) ⊢[PRAAx] le (fillingFamilyCode D d count e T)
      (sequence (var 1) nc fillings) := by
    unfold fillingFamilyCode
    apply bounded_vector_code _ _ hcount
    intro i
    apply vector_le_constant
    intro j
    apply bounded_vector_code _ _ (heights_le_diagram D d e j)
    intro r
    exact num_le ((T i j r).isLt.le.trans (dimensions_le_diagram D d e j))
  have read := (holds_le _ _ e).1 (naturalTerms_sound hcode e (by simp))
  rw [markingCodeBound, eval_succ]
  apply Nat.lt_succ_of_le
  simpa only [nc,nd,maxD,fillings,words,fillingCodeCap,rowWordCap,Foundations.MasterCertificate.sequence,
    pairT,eval_add,eval_mul,eval_ap2,eval_numeral] using read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkingBounds
