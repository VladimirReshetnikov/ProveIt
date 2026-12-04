import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSpanRank
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSpanWeight
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantRowRank
import IPRADerivations.Foundations.BoundedSyntaxBackwardInduction

/-!
# Rank of a valid terminal row path

Induct backwards over the discarded radix digits of a fixed word.
The last suffix is empty. Each earlier suffix prepends its next
digit to the already checked suffix. The induction uses an
arithmetical formula with the actual path test and computed rank.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowRankInduction

open_ipra exports
open TerminalRowSpanRank (path_rank_of_child valid_parent_of_child)
open TerminalRowSpanPath (pathValid subst_pathValid path_cases)
open TerminalRowMinor (rowMinor subst_rowMinor rowSelectionTable subst_rowSelectionTable nonvanishingChoices)
open TerminalRowMultiplicity (digitRows subst_digitRows choiceRows rowBase rowLength)
open TerminalRowSpanWeight (validityB validityData validity_at path_extension_product_le_minor_support)
open TerminalRowExtensionBound (selectionData selectionMask selection_mask_at prefixWeight)
open TerminalRowWeights (extensions)
open TerminalRowMinorSupport (minorSupportWeightB)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank subst_rank rank_zero)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose subst_transpose)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantRowRank (scalar_det_nonzero_of_row_rank)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxBackwardInduction
  (backward_induction_at_of_local reverse_successor)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def selectedRank (A b N R v : PTm n) : PTm n :=
  rank (transpose (rowSelectionTable A (digitRows b R v) R N) R N) N R

ipra_subst selectedRank [subst_rank, subst_transpose, subst_rowSelectionTable, subst_digitRows]

private theorem selected_rank_congr (A b N : PTm n) {R S v w : PTm n}
    (rows : Γ ⊢[PRAAx] R ≐ S) (word : Γ ⊢[PRAAx] v ≐ w) :
    Γ ⊢[PRAAx] selectedRank A b N R v ≐ selectedRank A b N S w := by
  ipra_congr (selectedRank (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl A, .eqRefl b, .eqRefl N, rows, word] using [subst_selectedRank]

private theorem path_congr (A b N : PTm n) {R S v w : PTm n}
    (rows : Γ ⊢[PRAAx] R ≐ S) (word : Γ ⊢[PRAAx] v ≐ w) :
    Γ ⊢[PRAAx] pathValid A b N R v ≐ pathValid A b N S w := by
  ipra_congr (pathValid (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl A, .eqRefl b, .eqRefl N, rows, word] using [subst_pathValid]

private def suffixClaim (A b N R v j : PTm n) : Fm PTm n :=
  let d := monus R j
  let w := quo v (pw b j)
  pathValid A b N d w ≐ one ⟶ selectedRank A b N d w ≐ d

ipra_subst suffixClaim [subst_pathValid, subst_selectedRank, quo, pw, subst_ap2]

private def suffixSyntax (A b N R v : PTm n) : BFm (n+1) :=
  let d := monus (Syn.shift R) (var 0)
  let w := quo (Syn.shift v) (pw (Syn.shift b) (var 0))
  .imp (.eq (pathValid (Syn.shift A) (Syn.shift b) (Syn.shift N) d w) one)
    (.eq (selectedRank (Syn.shift A) (Syn.shift b) (Syn.shift N) d w) d)

private theorem suffix_formula (A b N R v : PTm n) :
    formula (suffixSyntax A b N R v) =
      suffixClaim (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift R) (Syn.shift v) (var 0) :=
  rfl

private theorem suffix_step (A b N R v j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j R)
    (ih : Γ ⊢[PRAAx] suffixClaim A b N R v (succ j)) :
    Γ ⊢[PRAAx] suffixClaim A b N R v j := by
  let d := monus R j
  let e := monus R (succ j)
  let u := quo v (pw b j)
  let w := quo v (pw b (succ j))
  let r := rem u b
  have depth : Γ ⊢[PRAAx] succ e ≐ d := reverse_successor R j hj
  have bPos := Common.pos_of_one_le hb
  have pPos := Common.pos_of_one_le (pw_one_le hb j)
  have quotient : Γ ⊢[PRAAx] w ≐ quo u b :=
    (congrAp2 quoF (.eqRefl v) (pw_succ b j)).eqTrans
      (Division.div_mod_mul (x := v) pPos bPos).andE₁
  have parts := div_mod_at (x := u) bPos
  have word : Γ ⊢[PRAAx] w*b+r ≐ u :=
    (congrAdd ((congrMul quotient (.eqRefl b)).eqTrans (mul_comm _ _)) (.eqRefl r)).eqTrans parts.andE₁.eqSymm
  refine .impI ?_
  have active : _ :: Γ ⊢[PRAAx] pathValid A b N (succ e) (w*b+r) ≐ one :=
    (path_congr A b N depth.wk word.wk).eqTrans Prf.hyp0
  have earlier := valid_parent_of_child A N e w hb.wk parts.andE₂.wk active
  have rankEarlier : _ :: Γ ⊢[PRAAx] selectedRank A b N e w ≐ e := .impE ih.wk earlier
  have rankChild : _ :: Γ ⊢[PRAAx] selectedRank A b N (succ e) (w*b+r) ≐ succ e :=
    path_rank_of_child A N e w hb.wk parts.andE₂.wk rankEarlier active
  exact (selected_rank_congr A b N depth.wk word.wk).eqSymm.eqTrans (rankChild.eqTrans depth.wk)

/-- Every path that passes the literal span checks has full computed row rank. -/
theorem rank_of_valid_path (A b N R v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (valid : Γ ⊢[PRAAx] pathValid A b N R v ≐ one) :
    Γ ⊢[PRAAx] rank (transpose (rowSelectionTable A (digitRows b R v) R N) R N) N R ≐ R := by
  let w := quo v (pw b R)
  have terminal : Γ ⊢[PRAAx] (formula (suffixSyntax A b N R v)).subst (Syn.inst R) := by
    simp only [suffix_formula, subst_suffixClaim, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
    have base : Γ ⊢[PRAAx] selectedRank A b N zero w ≐ zero := rank_zero _ _
    exact .impI (((selected_rank_congr A b N (monus_self R) (.eqRefl w)).eqTrans base).wk.eqTrans
      (monus_self R).wk.eqSymm)
  have result := backward_induction_at_of_local (suffixSyntax A b N R v) R zero terminal
    (by
      simp only [suffix_formula, subst_suffixClaim, subst_repl_shift, Syn.subst_var, Syn.repl_zero]
      exact suffix_step (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift R) (Syn.shift v) (var 0)
        (Order.shift_one_le hb).wk.wk Prf.hyp1 Prf.hyp0)
    (zero_le R)
  simp only [suffix_formula, subst_suffixClaim, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] at result
  have depth := monus_zero (Γ := Γ) R
  have qOne : Γ ⊢[PRAAx] quo v one ≐ v :=
    Division.quo_eq_mul (.eqRefl _) (one_mul v).eqSymm
  have word := (congrAp2 quoF (.eqRefl v) (pw_zero b)).eqTrans qOne
  have pass := (path_congr A b N depth word).eqTrans valid
  exact (selected_rank_congr A b N depth word).eqSymm.eqTrans ((Prf.impE result pass).eqTrans depth)

/-- An accepted square word has a nonzero actual minor. -/
theorem row_minor_nonzero_of_valid_path (A b N v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (valid : Γ ⊢[PRAAx] pathValid A b N N v ≐ one) :
    Γ ⊢[PRAAx] neg (scalarDet (rowMinor A (digitRows b N v) N) N ≐ qzero) :=
  scalar_det_nonzero_of_row_rank _ _ (rank_of_valid_path A b N N v hb valid)

private theorem terminal_nonvanishing_at (A b N x v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (active : Γ ⊢[PRAAx] neg (inst2 (selectionMask validityB) v (selectionData b N (validityData A b N x)) ≐ zero)) :
    Γ ⊢[PRAAx] neg (scalarDet (rowMinor A (choiceRows (selectionData b N (validityData A b N x)) v)
      (rowLength (selectionData b N (validityData A b N x)))) (rowLength (selectionData b N (validityData A b N x))) ≐ qzero) := by
  let d := validityData A b N x
  let y := selectionData b N d
  have read := (selection_mask_at (Γ := Γ) validityB b N d v).eqTrans (validity_at A b N x N v)
  have pass : Γ ⊢[PRAAx] pathValid A b N N v ≐ one :=
    .orE (path_cases A b N N v) (.botE _ (.impE active.wk (read.wk.eqTrans Prf.hyp0))) Prf.hyp0
  have nonzero := row_minor_nonzero_of_valid_path A b N v hb pass
  have base : Γ ⊢[PRAAx] rowBase y ≐ b := fst_pair _ _
  have dim : Γ ⊢[PRAAx] rowLength y ≐ N := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have det : Γ ⊢[PRAAx] scalarDet (rowMinor A (choiceRows y v) (rowLength y)) (rowLength y) ≐
      scalarDet (rowMinor A (digitRows b N v) N) N := by
    change Γ ⊢[PRAAx] scalarDet (rowMinor A (digitRows (rowBase y) (rowLength y) v) (rowLength y)) (rowLength y) ≐ _
    ipra_congr (scalarDet (rowMinor (var 0) (digitRows (var 1) (var 2) (var 3)) (var 2)) (var 2) : PTm 4)
      with [.eqRefl A, base, dim, .eqRefl v] using [subst_scalarDet, subst_rowMinor, subst_digitRows]
  exact .impI (.impE nonzero.wk (det.wk.eqSymm.eqTrans Prf.hyp0))

/-- Every active word in the terminal mask has a nonzero actual square minor. -/
theorem terminal_nonvanishing_of_path_mask (A b N x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] nonvanishingChoices (selectionMask validityB) A (selectionData b N (validityData A b N x)) := by
  refine .allI (.impI (.impI ?_))
  simpa only [neg, Syn.shift, selectionData, validityData, subst_pairT] using
    terminal_nonvanishing_at (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0)
      (Order.shift_one_le hb).wk.wk Prf.hyp0

/-- The terminal determinant support bound with the actual span-path mask needs only
the positive radix and the successive extension bounds. -/
theorem path_extension_product_bound (w bounds : PTm 2) (A b N x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      extensions (prefixWeight validityB w) bounds (var 0) (Syn.shift b)
        (Syn.shift (pairT b (validityData A b N x))))) :
    Γ ⊢[PRAAx] le (ap2 (prodF bounds) N (pairT b (pairT b (validityData A b N x))))
      (factorial N * ap2 (sumF (minorSupportWeightB w)) (pw b N)
        (pairT A (selectionData b N (validityData A b N x)))) :=
  path_extension_product_le_minor_support w bounds A b N x hb hs (terminal_nonvanishing_of_path_mask A b N x hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowRankInduction
