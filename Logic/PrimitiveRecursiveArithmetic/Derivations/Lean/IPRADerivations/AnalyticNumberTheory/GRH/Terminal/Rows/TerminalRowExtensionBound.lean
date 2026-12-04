import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowGrouping
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowWeights
import IPRADerivations.Foundations.EmptyWindow

/-!
# From successive row extensions to distinct terminal representatives

The prefix weight reads the product of the chosen natural row weights using
the actual radix word at that length. At the terminal length this is exactly
the masked word weight used in the grouping proof. Thus the product of
successive extension bounds is at most the factorial times the weight of
the increasing terminal representatives that occur.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowExtensionBound

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial subst_factorial)
open TerminalRowMultiplicity (digitRows subst_digitRows rowBase rowLength choiceBound choiceRows maskedRowWeightB masked_row_weight_at)
open TerminalRowOrdering (rowProduct)
open TerminalRowGrouping (distinctChoices representativeWeightB ordered_weight_le_representatives)
open TerminalRowWeights (layerB mass_at extensions ordered_weight_lower)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The selection data packages the radix, the current row length, and the auxiliary data. -/
def selectionData (b N x : PTm n) : PTm n := pairT b (pairT N x)

/-- Read the original three-argument validity mask at a fixed selection length. -/
def selectionMask (valid : PTm 3) : PTm 2 :=
  inst3 valid (rowLength (var 1)) (var 0) (sndT (sndT (var 1)))

/-- Prefix product weight, with arguments consisting of length, radix word and `⟨b,x⟩`. -/
def prefixWeight (valid : PTm 3) (w : PTm 2) : PTm 3 :=
  inst2 (maskedRowWeightB (selectionMask valid) w) (var 1)
    (selectionData (fstT (var 2)) (var 0) (sndT (var 2)))

private theorem selection_length (b N x : PTm n) :
    Γ ⊢[PRAAx] rowLength (selectionData b N x) ≐ N :=
  (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)

private theorem selection_extra (b N x : PTm n) :
    Γ ⊢[PRAAx] sndT (sndT (selectionData b N x)) ≐ x :=
  (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)

/-- At any length the mask acts on the original length, word and auxiliary data. -/
theorem selection_mask_at (valid : PTm 3) (b N x a : PTm n) :
    Γ ⊢[PRAAx] inst2 (selectionMask valid) a (selectionData b N x) ≐ inst3 valid N a x := by
  change Γ ⊢[PRAAx] Syn.subst ![a, selectionData b N x] (selectionMask valid) ≐ _
  simp only [selectionMask, subst_inst3, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst3 valid (selection_length b N x) (.eqRefl a) (selection_extra b N x)

private theorem prefix_at (valid : PTm 3) (w : PTm 2) (N a t : PTm n) :
    inst3 (prefixWeight valid w) N a t =
      inst2 (maskedRowWeightB (selectionMask valid) w) a (selectionData (fstT t) N (sndT t)) := by
  change Syn.subst ![N, a, t] (prefixWeight valid w) = _
  simp only [prefixWeight, selectionData, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- Read the masked prefix weight at its original length, word, and weight data. -/
theorem prefix_weight_at (valid : PTm 3) (w : PTm 2) (b N x a : PTm n) :
    Γ ⊢[PRAAx] inst3 (prefixWeight valid w) N a (pairT b x) ≐
      rowProduct w (digitRows b N a) N x * LeanProofs.IPRA.Signum.sg (inst3 valid N a x) := by
  rw [prefix_at]
  let y := selectionData b N x
  have data := congrPairT (fst_pair (Γ := Γ) b x) (congrPairT (.eqRefl N) (snd_pair b x))
  refine (congrInst2 (maskedRowWeightB (selectionMask valid) w) (.eqRefl a) data).eqTrans ?_
  rw [masked_row_weight_at]
  have rows : Γ ⊢[PRAAx] choiceRows y a ≐ digitRows b N a := by
    change Γ ⊢[PRAAx] digitRows (rowBase y) (rowLength y) a ≐ digitRows b N a
    have base : Γ ⊢[PRAAx] rowBase y ≐ b := fst_pair _ _
    ipra_congr (digitRows (var 0) (var 1) (var 2) : PTm 3)
      with [base, selection_length b N x, .eqRefl a] using [subst_digitRows]
  exact congrMul (congrAp2 _ (selection_length b N x) (congrPairT rows (selection_extra b N x)))
    (Common.congrSg (selection_mask_at valid b N x a))

private theorem layer_at (valid : PTm 3) (w : PTm 2) (b N x a : PTm n) :
    Γ ⊢[PRAAx] inst2 (layerB (prefixWeight valid w)) a (pairT N (pairT b x)) ≐
      inst2 (maskedRowWeightB (selectionMask valid) w) a (selectionData b N x) := by
  change Γ ⊢[PRAAx] Syn.subst ![a, pairT N (pairT b x)] (layerB (prefixWeight valid w)) ≐ _
  simp only [layerB, subst_inst3, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (congrInst3 (prefixWeight valid w) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans ?_
  rw [prefix_at]
  exact congrInst2 _ (.eqRefl _) (congrPairT (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _)))

private theorem empty_layer (valid : PTm 3) (w : PTm 2) (b x : PTm n)
    (h0 : Γ ⊢[PRAAx] neg (inst3 valid zero zero x ≐ zero)) :
    Γ ⊢[PRAAx] inst2 (layerB (prefixWeight valid w)) zero (pairT zero (pairT b x)) ≐ one := by
  let y := selectionData b zero x
  have active : Γ ⊢[PRAAx] neg (inst2 (selectionMask valid) zero y ≐ zero) :=
    .impI (.impE h0.wk ((selection_mask_at valid b zero x zero).wk.eqSymm.eqTrans Prf.hyp0))
  have mass : Γ ⊢[PRAAx] rowProduct w (choiceRows y zero) (rowLength y) (sndT (sndT y)) ≐ one :=
    (congrAp2 _ (selection_length b zero x) (.eqRefl _)).eqTrans (prod_zero _ _)
  have bit := Common.sg_of_one_le (Foundations.EmptyWindow.pos_of_ne active)
  refine (layer_at valid w b zero x zero).eqTrans ?_
  rw [masked_row_weight_at]
  exact (congrMul mass bit).eqTrans (Common.mul_one_right one)

/-- Actual prefix extensions lower-bound the once-per-representative terminal sum after
clearing the factorial. The premises describe the empty selection, all one-row extensions,
and distinctness of the terminal selections. -/
theorem extension_product_le_representative_mass
    (valid : PTm 3) (w bounds : PTm 2) (b N x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (h0 : Γ ⊢[PRAAx] neg (inst3 valid zero zero x ≐ zero))
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      extensions (prefixWeight valid w) bounds (var 0) (Syn.shift b) (Syn.shift (pairT b x))))
    (hd : Γ ⊢[PRAAx] distinctChoices (selectionMask valid) (selectionData b N x)) :
    Γ ⊢[PRAAx] le (ap2 (prodF bounds) N (pairT b (pairT b x)))
      (factorial N * ap2 (sumF (representativeWeightB (selectionMask valid) w)) (pw b N)
        (selectionData b N x)) := by
  let y := selectionData b N x
  let layer := layerB (prefixWeight valid w)
  let mask := maskedRowWeightB (selectionMask valid) w
  have terminal : Γ ⊢[PRAAx] ap2 (sumF layer) (pw b N) (pairT N (pairT b x)) ≐
      ap2 (sumF mask) (pw b N) y := by
    refine sum_congr_bounded layer mask _ _ _ (.allI (.impI ?_))
    simpa only [y, layer, mask, Syn.shift, selectionData, subst_pairT] using
      layer_at valid w (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0)
  have hBase : Γ ⊢[PRAAx] le one (rowBase y) :=
    le_congr (.eqRefl _) (fst_pair _ _).eqSymm hb
  have horizon : Γ ⊢[PRAAx] choiceBound y ≐ pw b N :=
    congrAp2 powF (selection_length b N x) (fst_pair _ _)
  have fEq : Γ ⊢[PRAAx] factorial (rowLength y) ≐ factorial N := by
    ipra_congr (factorial (var 0) : PTm 1) with [selection_length b N x] using [subst_factorial]
  have initial := le_congr (.eqRefl _) (empty_layer valid w b x h0).eqSymm (le_refl one)
  have lower := ordered_weight_lower (prefixWeight valid w) bounds N b (pairT b x) initial hs
  have flat := (mass_at (prefixWeight valid w) N b (pairT b x)).eqTrans terminal
  have upper := ordered_weight_le_representatives (selectionMask valid) w y hBase hd
  exact le_trans (le_congr (.eqRefl _) flat lower)
    (le_congr (congrAp2 _ horizon (.eqRefl _)) (congrMul fEq (congrAp2 _ horizon (.eqRefl _))) upper)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowExtensionBound
