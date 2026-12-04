import IPRADerivations.Foundations.BoundedDecision
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingRowProjection

/-!
# The removed-row exponent of a supported source filling coefficient

Recover the retained ordinals in the original column order. The
projected degree of a nonzero coefficient is their original
removed-row code, and the interlacing bound applies to that degree.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSourceRowProjection

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count subst_count distinct subst_distinct retained_valid checker_reflection)
open TerminalBorderingColumns (columnCount subst_columnCount heightAt subst_heightAt exponentRadix subst_exponentRadix
  removed subst_removed shorterHeight subst_shorterHeight removed_le_one shorter_height_balance)
open TerminalBorderingProjectedExponent (determinantWord selectedColumn selected_column_reads_restored_row
  selected_column_le projectedAtom subst_projectedAtom projectedRowCode upperRowCode topChoices
  projected_row_code_congr_reflected projected_row_code_le top_of_projected_row_code_eq)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open TerminalFillingSupportTrace (traceWord subst_traceWord coefficientSupported subst_coefficientSupported trace_word_retained)
open TerminalFillingTraceLabelCounts (factorLabels factorHeight subst_factorLabels subst_factorHeight
  traceHeightSum traceLabelsBound trace_label_weight_sum_congr)
open TerminalFillingKronecker (weightedLabels subst_weightedLabels)
open TerminalFillingRowProjection (rowWeight wordRowProjection word_row_projection_at_selected_column
  word_row_projection_of_absent_row rowAbsent subst_rowAbsent degreeRowProjection supported_filling_row_projection)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def reverseIndex (d k : PTm n) : PTm n := monus d (succ k)

ipra_subst reverseIndex [PTm.subst_monus, ConciseIPRA.PTm.subst_succ]

private theorem reversed_index_lt (d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] lt (reverseIndex d k) d :=
  Common.monus_succ_lt d k hk

private theorem reversed_index_twice (d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] reverseIndex d (reverseIndex d k) ≐ k := by
  have ha := eq_add_of_le hk
  have hb := eq_add_of_le (reversed_index_lt d k hk)
  unfold reverseIndex at *
  ipra_lc natEq ha-natEq hb

private def ordinalData (F b d e : PTm n) : PTm n := pairT F (pairT b (pairT d e))
private def ordinalBody : PTm 2 :=
  let z := var 1
  let d := fstT (sndT (sndT z))
  traceWord (fstT z) (fstT (sndT z)) d (sndT (sndT (sndT z))) (reverseIndex d (var 0))

/-- The actual retained ordinals returned by the backward coefficient
trace, put in the original filling column order. -/
def traceOrdinals (F b d e : PTm n) : PTm n :=
  sequence ordinalBody d (ordinalData F b d e)

ipra_subst ordinalData [subst_pairT]
ipra_subst traceOrdinals [subst_sequence, subst_ordinalData]

private theorem trace_ordinal_at (F b d e j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (traceOrdinals F b d e) j ≐ traceWord F b d e (reverseIndex d j) := by
  refine (sequence_decode ordinalBody hj).eqTrans ?_
  simp only [ordinalBody, ordinalData, inst2, subst_traceWord, subst_reverseIndex, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) F (pairT b (pairT d e))
  have rest := tail.sndE
  ipra_congr (traceWord (var 0) (var 1) (var 2) (var 3) (reverseIndex (var 2) (var 4)) : PTm 5)
    with [fst_pair _ _, tail.fstE, rest.fstE, rest.sndE, .eqRefl j]

def factorLayout (F R p w u j : PTm n) : Fm PTm n :=
  let m := heightAt p j
  let rows := entry R j
  (sndT (entry F j) ≐ m) ⋏ (pairedPrefix (fstT (entry F j)) rows m ⋏ (distinct rows m ⋏
    (((removed p w j ≐ zero) ⟶ rowAbsent rows m u) ⋏
      ((removed p w j ≐ one) ⟶ entry rows (shorterHeight p w j) ≐ u))))

/-- Each actual factor has the profile's height and the paired
original labels of its row list. The shared removed row is absent
from a surviving factor and final in a restored factor. -/
def sourceRowLayout (F R p w u : PTm n) : Fm PTm n :=
  .all (lt (var 0) (columnCount (Syn.shift p)) ⟶
    factorLayout (Syn.shift F) (Syn.shift R) (Syn.shift p) (Syn.shift w) (Syn.shift u) (var 0))

ipra_subst factorLayout [subst_heightAt, subst_entry, subst_pairedPrefix, subst_distinct, subst_removed,
  subst_rowAbsent, subst_shorterHeight, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
ipra_subst sourceRowLayout [Syn.subst_shift, Syn.shift_subst, subst_lt, subst_columnCount, subst_factorLayout]

/-- Assemble the structural row certificate from its instances at
the finite numeral column indices. -/
theorem source_row_layout_from_numerals (F R p w u : PTm 0) (d : ℕ)
    (width : ([] : List (Fm PTm 0)) ⊢[PRAAx] columnCount p ≐ num d)
    (columns : ∀ j : Fin d, ([] : List (Fm PTm 0)) ⊢[PRAAx] factorLayout F R p w u (num j.val)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] sourceRowLayout F R p w u := by
  unfold sourceRowLayout
  refine .allI (.impI ?_)
  let F' := Syn.shift F
  let R' := Syn.shift R
  let p' := Syn.shift p
  let w' := Syn.shift w
  let u' := Syn.shift u
  let x : PTm 1 := var 0
  let Δ : List (Fm PTm 1) := [lt x (columnCount p')]
  have width' : Δ ⊢[PRAAx] columnCount p' ≐ num d := by
    simpa only [Δ, p', List.map_nil, Fm.shift, Syn.shift, Fm.subst_eq, subst_columnCount, PTm.subst_num] using width.shift.wk
  have ltWidth : Δ ⊢[PRAAx] lt x (num d) := lt_congr (.eqRefl _) width' Prf.hyp0
  have read : Δ ⊢[PRAAx] factorLayout F' R' p' w' u' x := by
    refine LeanProofs.IPRA.Foundations.BoundedDecision.cases_num d (LeanProofs.IPRA.le_of_lt ltWidth) ?_
    intro j hj
    refine .impI ?_
    let Ξ := (x ≐ num j) :: Δ
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · have original : Ξ ⊢[PRAAx] factorLayout F' R' p' w' u' (num j) := by
        simpa only [Ξ, Δ, F', R', p', w', u', List.map_nil, Fm.shift, Syn.shift, subst_factorLayout, PTm.subst_num] using
          (columns ⟨j, hj⟩).shift.wk.wk
      let φ : Fm PTm 2 := factorLayout (Syn.shift F') (Syn.shift R') (Syn.shift p') (Syn.shift w') (Syn.shift u') (var 0)
      have old : Ξ ⊢[PRAAx] φ.subst (Syn.inst (num j)) := by
        simpa only [φ, subst_factorLayout, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using original
      have eq (k : Fin 2) : Ξ ⊢[PRAAx] (Syn.inst (num j : PTm 1)) k ≐ (Syn.inst x) k := by
        fin_cases k
        · exact Prf.hyp0.eqSymm
        · exact .eqRefl _
      simpa only [φ, subst_factorLayout, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        Prf.eqSubst φ (Syn.inst (num j)) (Syn.inst x) eq old
    · exact .botE _ (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) ltWidth.wk))
  simpa only [Δ, F', R', p', w', u', x, List.map_nil] using read

private theorem factor_layout_at (F R p w u j : PTm n) (layout : Γ ⊢[PRAAx] sourceRowLayout F R p w u)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) : Γ ⊢[PRAAx] factorLayout F R p w u j := by
  have gate : Γ ⊢[PRAAx] lt j (columnCount p) ⟶ factorLayout F R p w u j := by
    unfold sourceRowLayout at layout
    ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_columnCount, subst_factorLayout] using layout.allE j
  exact .impE gate hj

private theorem factor_weight_is_projected_atom (F R p w u b e k : PTm n)
    (h : Γ ⊢[PRAAx] coefficientSupported F b (columnCount p) e)
    (layout : Γ ⊢[PRAAx] sourceRowLayout F R p w u) (hk : Γ ⊢[PRAAx] lt k (columnCount p)) :
    Γ ⊢[PRAAx] weightedLabels rowWeight (factorLabels F b (columnCount p) e k) (pairT u (exponentRadix p))
      (factorHeight F (columnCount p) k) ≐
        projectedAtom p w (traceOrdinals F b (columnCount p) e) (reverseIndex (columnCount p) k) := by
  let d := columnCount p
  let j := reverseIndex d k
  let P := traceOrdinals F b d e
  let B := exponentRadix p
  let E := fstT (entry F j)
  let m₀ := sndT (entry F j)
  let m := heightAt p j
  let t := traceWord F b d e k
  let W := determinantWord p P j
  let rows := entry R j
  let s := shorterHeight p w j
  let k' := selectedColumn p w P j
  have hj : Γ ⊢[PRAAx] lt j d := reversed_index_lt d k hk
  have info := factor_layout_at F R p w u j layout hj
  have sameHeight : Γ ⊢[PRAAx] m₀ ≐ m := info.andE₁
  have rankRead : Γ ⊢[PRAAx] entry P j ≐ t := by
    refine (trace_ordinal_at F b d e j hj).eqTrans ?_
    ipra_congr (traceWord (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl F, .eqRefl b, .eqRefl d, .eqRefl e, reversed_index_twice d k hk]
  have countRead : Γ ⊢[PRAAx] count m₀ ≐ count m := by
    ipra_congr (count (var 0) : PTm 1) with [sameHeight]
  have rankValid : Γ ⊢[PRAAx] lt (entry P j) (count m) :=
    lt_congr rankRead.eqSymm countRead (trace_word_retained F b d e k h hk)
  have wordRead : Γ ⊢[PRAAx] wordCode m₀ t ≐ W := by
    ipra_congr (wordCode (var 0) (var 1) : PTm 2) with [sameHeight, rankRead.eqSymm]
      using [W, determinantWord, wordCode]
  have projected : Γ ⊢[PRAAx] wordRowProjection E m₀ (wordCode m₀ t) u B ≐ wordRowProjection E m W u B := by
    ipra_congr (wordRowProjection (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl E, sameHeight, wordRead, .eqRefl u, .eqRefl B]
  refine projected.eqTrans ?_
  have paired : Γ ⊢[PRAAx] pairedPrefix E rows m := info.andE₂.andE₁
  have distinctRowLabels : Γ ⊢[PRAAx] distinct rows m := info.andE₂.andE₂.andE₁
  have absence := info.andE₂.andE₂.andE₂.andE₁
  have presence := info.andE₂.andE₂.andE₂.andE₂
  refine .orE (zero_or_succ (removed p w j)) ?_ ?_
  · exact (word_row_projection_of_absent_row E rows m W u B paired.wk (.impE absence.wk Prf.hyp0)).eqTrans
      (mul_eq_zero_of_left Prf.hyp0).eqSymm
  · let Δ := (removed p w j ≐ succ (pred (removed p w j))) :: Γ
    have restored : Δ ⊢[PRAAx] removed p w j ≐ one :=
      le_antisymm (removed_le_one p w j) (le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.one_le_succ _))
    have matched : Δ ⊢[PRAAx] LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit m W k' ≐ s :=
      selected_column_reads_restored_row p w P j restored rankValid.wk
    have height : Δ ⊢[PRAAx] m ≐ succ s :=
      (shorter_height_balance p w j).eqSymm.eqTrans
        ((congrAdd (.eqRefl _) restored).eqTrans (succ_eq_add_one _).eqSymm)
    have bound : Δ ⊢[PRAAx] lt k' m :=
      lt_congr (.eqRefl _) height.eqSymm (Order.lt_succ_of_le (selected_column_le p w P j restored))
    have perm := (checker_reflection (Γ := Δ) m W).iffMpr (retained_valid m (entry P j) rankValid.wk)
    have pow := word_row_projection_at_selected_column E rows m W s k' u B paired.wk distinctRowLabels.wk
      perm matched bound (.impE presence.wk restored)
    exact pow.eqTrans (((congrMul restored (.eqRefl _)).eqTrans (one_mul _)).eqSymm)

private def atomData (p w P : PTm n) : PTm n := pairT p (pairT w P)
private def reflectedAtomBody : PTm 2 :=
  let p := fstT (var 1)
  projectedAtom p (fstT (sndT (var 1))) (sndT (sndT (var 1))) (reverseIndex (columnCount p) (var 0))

ipra_subst atomData [subst_pairT]

private theorem reflected_atom_body_at (p w P k : PTm n) :
    Γ ⊢[PRAAx] inst2 reflectedAtomBody k (atomData p w P) ≐
      projectedAtom p w P (reverseIndex (columnCount p) k) := by
  simp only [reflectedAtomBody, atomData, inst2, subst_projectedAtom, subst_reverseIndex, subst_columnCount,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) p (pairT w P)
  ipra_congr (projectedAtom (var 0) (var 1) (var 2) (reverseIndex (columnCount (var 0)) (var 3)) : PTm 4)
    with [fst_pair _ _, tail.fstE, tail.sndE, .eqRefl k]

/-- The row projection of a supported actual degree is exactly the
interlacing projection for the computed retained ordinals. -/
theorem supported_degree_is_projected_row_code (F R p w u e N T : PTm n)
    (support : Γ ⊢[PRAAx] coefficientSupported F (succ T) (columnCount p) e)
    (layout : Γ ⊢[PRAAx] sourceRowLayout F R p w u)
    (range : Γ ⊢[PRAAx] traceLabelsBound F (succ T) (columnCount p) e N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F (columnCount p) (columnCount p)) T) :
    Γ ⊢[PRAAx] degreeRowProjection (succ T) e N u (exponentRadix p) ≐
      projectedRowCode p w (traceOrdinals F (succ T) (columnCount p) e) := by
  let d := columnCount p
  let P := traceOrdinals F (succ T) d e
  let B := exponentRadix p
  have numeric := supported_filling_row_projection F d e N T u B support range radix
  have reverse := projected_row_code_congr_reflected (Γ := Γ) reflectedAtomBody p w P (atomData p w P)
    (.allI (.impI (by
      simpa only [P, Syn.shift, subst_atomData, subst_columnCount, subst_traceOrdinals,
        ConciseIPRA.PTm.subst_succ, reverseIndex] using
        (reflected_atom_body_at (Syn.shift p) (Syn.shift w) (Syn.shift P) (var 0)))))
  refine numeric.eqTrans ((trace_label_weight_sum_congr rowWeight reflectedAtomBody F (succ T) d e
    (pairT u B) (atomData p w P) d (.allI (.impI ?_))).eqTrans reverse)
  let F' := Syn.shift F
  let R' := Syn.shift R
  let p' := Syn.shift p
  let w' := Syn.shift w
  let T' := Syn.shift T
  let u' := Syn.shift u
  let e' := Syn.shift e
  let d' := columnCount p'
  let P' := traceOrdinals F' (succ T') d' e'
  let i : PTm (n+1) := var 0
  let Δ := lt i d' :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] coefficientSupported F' (succ T') d' e' := by
    simpa only [Δ, F', T', d', p', e', Fm.shift, Syn.shift, subst_coefficientSupported, subst_columnCount,
      ConciseIPRA.PTm.subst_succ] using support.shift.wk
  have hl : Δ ⊢[PRAAx] sourceRowLayout F' R' p' w' u' := by
    simpa only [Δ, F', R', p', w', u', Fm.shift, Syn.shift, subst_sourceRowLayout] using layout.shift.wk
  have atom := reflected_atom_body_at (Γ := Δ) p' w' P' i
  have read := factor_weight_is_projected_atom F' R' p' w' u' (succ T') e' i hs hl Prf.hyp0
  simpa only [Δ, i, d', P', p', P, w', e', F', u', T', d, B, Syn.shift, subst_columnCount,
    subst_exponentRadix, subst_pairT, subst_atomData, subst_traceOrdinals, ConciseIPRA.PTm.subst_succ] using
    read.eqTrans atom.eqSymm

/-- Every nonzero filling coefficient has row projection at most the
interlacing upper exponent. -/
theorem supported_degree_row_projection_le (F R p w u e N T : PTm n)
    (support : Γ ⊢[PRAAx] coefficientSupported F (succ T) (columnCount p) e)
    (layout : Γ ⊢[PRAAx] sourceRowLayout F R p w u)
    (range : Γ ⊢[PRAAx] traceLabelsBound F (succ T) (columnCount p) e N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F (columnCount p) (columnCount p)) T) :
    Γ ⊢[PRAAx] le (degreeRowProjection (succ T) e N u (exponentRadix p)) (upperRowCode p w) :=
  le_congr (supported_degree_is_projected_row_code F R p w u e N T support layout range radix).eqSymm
    (.eqRefl _) (projected_row_code_le _ _ _)

/-- A nonzero coefficient at the interlacing upper exponent has
every restored row in the final position of its traced factor. -/
theorem supported_degree_top_choices (F R p w u e N T : PTm n)
    (support : Γ ⊢[PRAAx] coefficientSupported F (succ T) (columnCount p) e)
    (layout : Γ ⊢[PRAAx] sourceRowLayout F R p w u)
    (range : Γ ⊢[PRAAx] traceLabelsBound F (succ T) (columnCount p) e N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F (columnCount p) (columnCount p)) T)
    (atTop : Γ ⊢[PRAAx] degreeRowProjection (succ T) e N u (exponentRadix p) ≐ upperRowCode p w) :
    Γ ⊢[PRAAx] topChoices p w (traceOrdinals F (succ T) (columnCount p) e) :=
  top_of_projected_row_code_eq _ _ _
    ((supported_degree_is_projected_row_code F R p w u e N T support layout range radix).eqSymm.eqTrans atTop)

/-- Above the interlacing row bound the actual filling coefficient
vanishes. -/
theorem coefficient_above_row_projection_zero (F R p w u e N T : PTm n)
    (layout : Γ ⊢[PRAAx] sourceRowLayout F R p w u)
    (range : Γ ⊢[PRAAx] traceLabelsBound F (succ T) (columnCount p) e N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F (columnCount p) (columnCount p)) T)
    (above : Γ ⊢[PRAAx] lt (upperRowCode p w) (degreeRowProjection (succ T) e N u (exponentRadix p))) :
    Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial F (succ T) (columnCount p))
      (fillingHorizon F (succ T) (columnCount p)) e ≐ qzero := by
  let C := exponentCoefficient (fillingPolynomial F (succ T) (columnCount p))
    (fillingHorizon F (succ T) (columnCount p)) e
  refine .orE (eq_or_ne C qzero) Prf.hyp0 ?_
  let Δ := neg (C ≐ qzero) :: Γ
  have support : Δ ⊢[PRAAx] coefficientSupported F (succ T) (columnCount p) e := Prf.hyp0
  have lower := supported_degree_row_projection_le F R p w u e N T support layout.wk range.wk radix.wk
  exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le above.wk lower))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSourceRowProjection
