import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingProjectedExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialMinor

/-!
# The restored-row choice in the actual determinant degree

The second coordinate of a paired variable label gives the only
position where it can occur in the word. The digit of a restored-row
label therefore detects the column selected by the inverse permutation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingSelectedLabel

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digit_bound
  distinct distinct_at count retained_valid checker_reflection permutationBit)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (digit_injective)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalBorderingColumns (heightAt shorterHeight removed shorter_height_balance)
open TerminalBorderingProjectedExponent (determinantWord selectedColumn selected_column_le
  selected_column_reads_restored_row)
open TerminalFillingKronecker (labelRange label_count_at_column)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord selected_label_at
  termAddress term_address_digit signedTermAtDegree signed_term_at_other_degree)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 260000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def labelRow (E R m r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift E) (Syn.shift r) (var 0) ≐
    pairT (entry (Syn.shift R) (Syn.shift r)) (var 0))

/-- The source row labels of the chosen prefix are stored in R. Each
label's second component is the prefix column. -/
def pairedPrefix (E R m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ labelRow (Syn.shift E) (Syn.shift R) (Syn.shift m) (var 0))

ipra_subst labelRow [Syn.subst_shift, Syn.shift_subst, subst_cell, subst_pairT, subst_entry]
ipra_subst pairedPrefix [Syn.subst_shift, Syn.shift_subst, subst_labelRow]

theorem paired_prefix_at (E R m r c : PTm n) (h : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] cell E r c ≐ pairT (entry R r) c := by
  have row : Γ ⊢[PRAAx] lt r m ⟶ labelRow E R m r := by
    unfold pairedPrefix at h
    ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_labelRow] using h.allE r
  have exactCell : Γ ⊢[PRAAx] lt c m ⟶ cell E r c ≐ pairT (entry R r) c := by
    have cells := Prf.impE row hr
    unfold labelRow at cells
    ipra_simpa_inst [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_cell, subst_pairT, subst_entry] using cells.allE c
  exact .impE exactCell hc

private theorem column_layout (E R m W : PTm n) (h : Γ ⊢[PRAAx] pairedPrefix E R m) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      sndT (entry (Syn.shift (selectedLabelWord E m W m)) (var 0)) ≐ var 0) := by
  refine .allI (.impI ?_)
  let E' := Syn.shift E
  let R' := Syn.shift R
  let m' := Syn.shift m
  let W' := Syn.shift W
  let c : PTm (n+1) := var 0
  let Δ := lt c m' :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] pairedPrefix E' R' m' := by
    simpa only [Δ, E', R', m', Fm.shift, Syn.shift, subst_pairedPrefix] using h.shift.wk
  have hc : Δ ⊢[PRAAx] lt c m' := Prf.hyp0
  have label := selected_label_at E' m' W' m' c hc
  have pair := paired_prefix_at E' R' m' (digit m' W' c) c hs (digit_bound m' W' c hc) hc
  simpa only [Δ, E', m', W', c, Syn.shift, subst_selectedLabelWord] using
    (congrSnd (label.eqTrans pair)).eqTrans (snd_pair (entry R' (digit m' W' c)) c)

theorem source_row_injective (R m i j : PTm n) (h : Γ ⊢[PRAAx] distinct R m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (same : Γ ⊢[PRAAx] entry R i ≐ entry R j) : Γ ⊢[PRAAx] i ≐ j := by
  refine .orE (lt_or_le i j) ?_ ?_
  · exact .botE _ (.impE (distinct_at R m j i h.wk hj.wk Prf.hyp0) same.wk.eqSymm)
  · refine .orE (lt_or_le j i) ?_ (le_antisymm Prf.hyp0 Prf.hyp1)
    exact .botE _ (.impE (distinct_at R m i j h.wk.wk hi.wk.wk Prf.hyp0) same.wk.wk)

private theorem restored_height (p w j : PTm n) (chosen : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] heightAt p j ≐ succ (shorterHeight p w j) :=
  (shorter_height_balance p w j).eqSymm.eqTrans
    ((congrAdd (.eqRefl _) chosen).eqTrans (succ_eq_add_one _).eqSymm)

private theorem chosen_place_bound (p w P j : PTm n) (chosen : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] lt (selectedColumn p w P j) (heightAt p j) :=
  lt_congr (.eqRefl _) (restored_height p w j chosen).eqSymm
    (Order.lt_succ_of_le (selected_column_le p w P j chosen))

/-- A retained word reads the paired label of the given row at
exactly the column assigned to it by its permutation. -/
theorem row_label_digit (E R m W s k c T N : PTm n)
    (perm : Γ ⊢[PRAAx] permutationBit m W ≐ one)
    (matchRow : Γ ⊢[PRAAx] digit m W k ≐ s)
    (hk : Γ ⊢[PRAAx] lt k m)
    (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (distinctRows : Γ ⊢[PRAAx] distinct R m)
    (range : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m W m) m N)
    (radix : Γ ⊢[PRAAx] le m T) (hc : Γ ⊢[PRAAx] lt c m)
    (ha : Γ ⊢[PRAAx] lt (pairT (entry R s) c) N) :
    Γ ⊢[PRAAx] dg (succ T) (pairT (entry R s) c) (termAddress E (succ T) m W m) ≐ eqb k c := by
  let a := pairT (entry R s) c
  let S := selectedLabelWord E m W m
  have hr := digit_bound m W c hc
  have hs := lt_congr matchRow (.eqRefl _) (digit_bound m W k hk)
  have coeff := term_address_digit E T m W m N a range radix ha
  have bucket := label_count_at_column S (succ T) m N a c ha hc (snd_pair _ _) (column_layout E R m W paired)
  have label := (selected_label_at E m W m c hc).eqTrans (paired_prefix_at E R m (digit m W c) c paired hr hc)
  refine coeff.eqTrans (bucket.eqTrans ((Common.congrEqb label (.eqRefl a)).eqTrans ?_))
  refine .orE (eq_or_ne k c) ?_ ?_
  · have dr : (k ≐ c) :: Γ ⊢[PRAAx] digit m W c ≐ s := by
      have h : (k ≐ c) :: Γ ⊢[PRAAx] digit m W c ≐ digit m W k := by
        ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl m, .eqRefl W, Prf.hyp0.eqSymm]
      exact h.eqTrans matchRow.wk
    exact (eqb_of_eq (congrPairT (entry_congr (.eqRefl R) dr) (.eqRefl c))).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · let Δ := neg (k ≐ c) :: Γ
    have noLabel : Δ ⊢[PRAAx] neg (pairT (entry R (digit m W c)) c ≐ a) := by
      refine .impI (.impE Prf.hyp1 ?_)
      have rowEq := (fst_pair (Γ := (pairT (entry R (digit m W c)) c ≐ a) :: Δ) (entry R (digit m W c)) c).eqSymm.eqTrans
        ((congrFst Prf.hyp0).eqTrans (fst_pair (entry R s) c))
      have choice := source_row_injective R m (digit m W c) s distinctRows.wk.wk hr.wk.wk hs.wk.wk rowEq
      exact digit_injective m W k c perm.wk.wk hk.wk.wk hc.wk.wk (matchRow.wk.wk.eqTrans choice.eqSymm)
    exact (eqb_of_ne noLabel).eqTrans (eqb_of_ne Prf.hyp0).eqSymm

/-- At each label of the restored row, the digit read from the full
Kronecker address is 1 precisely when the retained determinant word
selected that column. -/
theorem restored_row_digit (E R p w P j c T N : PTm n)
    (chosen : Γ ⊢[PRAAx] removed p w j ≐ one)
    (wordValid : Γ ⊢[PRAAx] lt (entry P j) (count (heightAt p j)))
    (paired : Γ ⊢[PRAAx] pairedPrefix E R (heightAt p j))
    (distinctRows : Γ ⊢[PRAAx] distinct R (heightAt p j))
    (range : Γ ⊢[PRAAx] labelRange
      (selectedLabelWord E (heightAt p j) (determinantWord p P j) (heightAt p j)) (heightAt p j) N)
    (radix : Γ ⊢[PRAAx] le (heightAt p j) T) (hc : Γ ⊢[PRAAx] lt c (heightAt p j))
    (ha : Γ ⊢[PRAAx] lt (pairT (entry R (shorterHeight p w j)) c) N) :
    Γ ⊢[PRAAx] dg (succ T) (pairT (entry R (shorterHeight p w j)) c)
      (termAddress E (succ T) (heightAt p j) (determinantWord p P j) (heightAt p j)) ≐
      eqb (selectedColumn p w P j) c :=
  row_label_digit E R (heightAt p j) (determinantWord p P j) (shorterHeight p w j)
    (selectedColumn p w P j) c T N
    ((checker_reflection _ _).iffMpr (retained_valid _ _ wordValid))
    (selected_column_reads_restored_row p w P j chosen wordValid) (chosen_place_bound p w P j chosen)
    paired distinctRows range radix hc ha

/-- A word placing the restored variable below the final column has
zero signed contribution at a degree with the final-column digit 1. -/
theorem lower_choice_word_zero (E R p w P j T N e : PTm n)
    (chosen : Γ ⊢[PRAAx] removed p w j ≐ one)
    (wordValid : Γ ⊢[PRAAx] lt (entry P j) (count (heightAt p j)))
    (paired : Γ ⊢[PRAAx] pairedPrefix E R (heightAt p j))
    (distinctRows : Γ ⊢[PRAAx] distinct R (heightAt p j))
    (range : Γ ⊢[PRAAx] labelRange
      (selectedLabelWord E (heightAt p j) (determinantWord p P j) (heightAt p j)) (heightAt p j) N)
    (radix : Γ ⊢[PRAAx] le (heightAt p j) T)
    (ha : Γ ⊢[PRAAx] lt (pairT (entry R (shorterHeight p w j)) (shorterHeight p w j)) N)
    (below : Γ ⊢[PRAAx] lt (selectedColumn p w P j) (shorterHeight p w j))
    (wanted : Γ ⊢[PRAAx] dg (succ T) (pairT (entry R (shorterHeight p w j)) (shorterHeight p w j)) e ≐ one) :
    Γ ⊢[PRAAx] signedTermAtDegree E (succ T) (heightAt p j) (entry P j) e ≐ qzero := by
  let m := heightAt p j
  let W := determinantWord p P j
  let s := shorterHeight p w j
  let a := pairT (entry R s) s
  let degree := termAddress E (succ T) m W m
  have hs : Γ ⊢[PRAAx] lt s m := lt_congr (.eqRefl _) (restored_height p w j chosen).eqSymm
    (Order.lt_succ_of_le (le_refl _))
  have actual : Γ ⊢[PRAAx] dg (succ T) a degree ≐ zero :=
    (restored_row_digit E R p w P j s T N chosen wordValid paired distinctRows range radix hs ha).eqTrans
      (eqb_zero_of_lt below)
  refine signed_term_at_other_degree E (succ T) m (entry P j) e (.impI ?_)
  let Δ := (degree ≐ e) :: Γ
  have eq : Δ ⊢[PRAAx] dg (succ T) a degree ≐ dg (succ T) a e :=
    congrAp2 remF (congrAp2 quoF Prf.hyp0 (.eqRefl _)) (.eqRefl _)
  exact succ_ne_zero (wanted.wk.eqSymm.eqTrans (eq.eqSymm.eqTrans actual.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingSelectedLabel
