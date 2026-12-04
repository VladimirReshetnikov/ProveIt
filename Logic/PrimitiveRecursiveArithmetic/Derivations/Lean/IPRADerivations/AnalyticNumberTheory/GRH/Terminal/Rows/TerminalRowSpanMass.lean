import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowRankInduction
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankRowBound
import IPRADerivations.Probability.Independence

/-!
# Mass of available rows in a terminal extension

Sum the weight of each new row against the actual row-span extension bit.
Every block of child words then has mass equal to this row sum times the
masked parent weight. A lower bound on the row sum supplies the compiled
extension premise used to count terminal minors.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanMass

open_ipra exports
open LeanProofs.IPRA.Probability.Independence (sum_scale)
open TerminalRowExtensionBound (prefixWeight selectionData)
open TerminalRowRankInduction (path_extension_product_bound)
open TerminalRowMinor (rowSelectionTable)
open TerminalRowMinorSupport (minorSupportWeightB)
open LeanProofs.IPRA.Analysis.GaussianRationalRankRowBound (fewer_rows_has_nonzero_null)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (hasNonzeroNull)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowSpanExtension (rowExtensionBit subst_rowExtensionBit row_selection_shape)
open TerminalRowSpanPath (pathValid subst_pathValid path_cases)
open TerminalRowSpanWeight (validityB validityData path_prefix_weight_at path_prefix_weight_child)
open LeanProofs.IPRA.Signum (sg_zero)
open TerminalRowWeights (layerB extensions)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowData (A b N x R v : PTm n) : PTm n :=
  pairT (digitRows b R v) (pairT R (validityData A b N x))

ipra_subst rowData [subst_pairT, subst_digitRows, validityData]

private def rowWeightB (w : PTm 2) : PTm 2 :=
  let d := sndT (sndT (var 1))
  inst2 w (var 0) d *
    rowExtensionBit (fstT (sndT (sndT d))) (fstT (var 1)) (fstT (sndT (var 1)))
      (fstT (sndT d)) (var 0)

/-- The sum of row weights that are available to extend the given prefix. -/
def extensionRowMass (w : PTm 2) (A b N x R v : PTm n) : PTm n :=
  ap2 (sumF (rowWeightB w)) b (rowData A b N x R v)

ipra_subst extensionRowMass [subst_ap2, subst_rowData]

private theorem row_weight_at (w : PTm 2) (A b N x R v r : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowWeightB w) r (rowData A b N x R v) ≐
      inst2 w r (validityData A b N x) * rowExtensionBit A (digitRows b R v) R N r := by
  let p := digitRows b R v
  let d := validityData A b N x
  let z := rowData A b N x R v
  have chosen : Γ ⊢[PRAAx] fstT z ≐ p := fst_pair p _
  have outer : Γ ⊢[PRAAx] sndT z ≐ pairT R d := snd_pair p _
  have depth := (congrFst outer).eqTrans (fst_pair R d)
  have data := (congrSnd outer).eqTrans (snd_pair R d)
  have middle := (congrSnd data).eqTrans (snd_pair b (pairT N (pairT A x)))
  have cols := (congrFst middle).eqTrans (fst_pair N (pairT A x))
  have table := (congrFst ((congrSnd middle).eqTrans (snd_pair N (pairT A x)))).eqTrans (fst_pair A x)
  change Γ ⊢[PRAAx] Syn.subst ![r, z] (rowWeightB w) ≐ _
  simp only [rowWeightB, PTm.subst_mul, subst_inst2, subst_rowExtensionBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine congrMul (congrInst2 w (.eqRefl r) data) ?_
  ipra_congr (rowExtensionBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [table, chosen, depth, cols, .eqRefl r] using [subst_rowExtensionBit]

/-- Any pointwise lower bound on the available row weights also bounds their sum. -/
theorem row_sum_le_extension_mass (q w : PTm 2) (A b N x R v y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      le (inst2 q (var 0) (Syn.shift y))
        (inst2 w (var 0) (validityData (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x)) *
          rowExtensionBit (Syn.shift A) (digitRows (Syn.shift b) (Syn.shift R) (Syn.shift v))
            (Syn.shift R) (Syn.shift N) (var 0)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF q) b y) (extensionRowMass w A b N x R v) := by
  refine sum_le_params q (rowWeightB w) y (rowData A b N x R v) b (.allI (.impI ?_))
  have read := row_weight_at (Γ := lt (var 0) (Syn.shift b) :: Γ.map Fm.shift) w
    (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift R) (Syn.shift v) (var 0)
  simpa only [Syn.shift, subst_rowData] using
    le_congr (.eqRefl _) read.eqSymm (.impE h.allOpen.wk Prf.hyp0)

private theorem layer_read (weight : PTm 3) (R v y : PTm n) :
    Γ ⊢[PRAAx] inst2 (layerB weight) v (pairT R y) ≐ inst3 weight R v y := by
  change Γ ⊢[PRAAx] Syn.subst ![v, pairT R y] (layerB weight) ≐ _
  simp only [layerB, subst_inst3, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst3 weight (fst_pair R y) (.eqRefl v) (snd_pair R y)

/-- A child block has mass equal to the masked parent weight times the available new-row mass. -/
theorem extension_block_factor (w : PTm 2) (A b N x R v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] inst2 (BlockSum.blkB (layerB (prefixWeight validityB w))) v
        (pairT b (pairT (succ R) (pairT b (validityData A b N x)))) ≐
      inst3 (prefixWeight validityB w) R v (pairT b (validityData A b N x)) *
        extensionRowMass w A b N x R v := by
  let W := prefixWeight validityB w
  let y := pairT b (validityData A b N x)
  let z := pairT (v * b) (pairT (succ R) y)
  let parent := inst3 W R v y
  refine (BlockSum.blk_at (layerB W) v b (pairT (succ R) y)).eqTrans ?_
  refine sum_scale (offB (layerB W)) (rowWeightB w) b parent (rowData A b N x R v) z (.allI (.impI ?_))
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let x' := Syn.shift x
  let R' := Syn.shift R
  let v' := Syn.shift v
  let r : PTm (n + 1) := var 0
  let y' := pairT b' (validityData A' b' N' x')
  let z' := pairT (v' * b') (pairT (succ R') y')
  let Δ := lt r b' :: Γ.map Fm.shift
  have hchild := path_prefix_weight_child (Γ := Δ) w A' N' x' R' v' (Order.shift_one_le hb).wk
    (Prf.hyp0 : Δ ⊢[PRAAx] lt r b')
  have atChild : Δ ⊢[PRAAx] inst2 (offB (layerB W)) r z' ≐ inst3 W (succ R') (v' * b' + r) y' := by
    rw [inst2_offB]
    exact (congrInst2 (layerB W) (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans
      (layer_read W (succ R') (v' * b' + r) y')
  have out := atChild.eqTrans (hchild.eqTrans ((mul_comm _ _).eqTrans
    (congrMul (.eqRefl _) (row_weight_at w A' b' N' x' R' v' r).eqSymm)))
  simpa only [Δ, A', b', N', x', R', v', r, y', z', z, y, parent, Syn.shift, subst_inst3, subst_rowData,
    validityData, subst_pairT, PTm.subst_mul, ConciseIPRA.PTm.subst_succ] using out

/-- At this depth, every bounded prefix has at least the required mass of available new rows. -/
def rowMassLower (w bounds : PTm 2) (A b N x R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (pw b R)) ⟶
    le (Syn.shift (inst2 bounds R (pairT b (pairT b (validityData A b N x)))))
      (extensionRowMass w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift R) (var 0)))

@[simp] theorem subst_rowMassLower {m : ℕ} (σ : Fin n → PTm m)
    (w bounds : PTm 2) (A b N x R : PTm n) :
    (rowMassLower w bounds A b N x R).subst σ =
      rowMassLower w bounds (Syn.subst σ A) (Syn.subst σ b) (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ R) := by
  simp only [rowMassLower, Fm.subst_all, Fm.subst_imp, subst_lt, subst_le, subst_extensionRowMass,
    Syn.subst_var, Syn.up_zero, Syn.subst_shift, Syn.up_succ]
  simp only [Syn.shift, Syn.subst_subst, subst_ap2, subst_inst2, subst_pairT, validityData]

/-- Available new-row mass needs a lower bound only at accepted prefixes. -/
def activeRowMassLower (w bounds : PTm 2) (A b N x R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (pw b R)) ⟶
    pathValid (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift R) (var 0) ≐ one ⟶
    le (Syn.shift (inst2 bounds R (pairT b (pairT b (validityData A b N x)))))
      (extensionRowMass w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift R) (var 0)))

@[simp] theorem subst_activeRowMassLower {m : ℕ} (σ : Fin n → PTm m)
    (w bounds : PTm 2) (A b N x R : PTm n) :
    (activeRowMassLower w bounds A b N x R).subst σ =
      activeRowMassLower w bounds (Syn.subst σ A) (Syn.subst σ b) (Syn.subst σ N)
        (Syn.subst σ x) (Syn.subst σ R) := by
  simp only [activeRowMassLower, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le,
    subst_pathValid, subst_extensionRowMass, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.up_zero, Syn.subst_shift, Syn.up_succ]
  simp only [Syn.shift, Syn.subst_subst, subst_ap2, subst_inst2, subst_pairT, validityData]

/-- The active-prefix bound supplies the compiled extension inequality, since a rejected
prefix contributes zero on both sides. -/
theorem extensions_of_active_row_mass_lower (w bounds : PTm 2) (A b N x R : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] activeRowMassLower w bounds A b N x R) :
    Γ ⊢[PRAAx] extensions (prefixWeight validityB w) bounds R b (pairT b (validityData A b N x)) := by
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let x' := Syn.shift x
  let R' := Syn.shift R
  let v : PTm (n + 1) := var 0
  let y := pairT b' (validityData A' b' N' x')
  let Δ := lt v (Syn.shift (pw b R)) :: Γ.map Fm.shift
  let parent := inst3 (prefixWeight validityB w) R' v y
  let required := Syn.shift (inst2 bounds R (pairT b (pairT b (validityData A b N x))))
  let available := extensionRowMass w A' b' N' x' R' v
  have lower := Prf.impE h.allOpen.wk (Prf.hyp0 : Δ ⊢[PRAAx] lt v (Syn.shift (pw b R)))
  have weighted : Δ ⊢[PRAAx] le (required * parent) (parent * available) := by
    refine .orE (path_cases A' b' N' R' v) ?_ ?_
    · have rejected : (pathValid A' b' N' R' v ≐ zero) :: Δ ⊢[PRAAx] pathValid A' b' N' R' v ≐ zero :=
        Prf.hyp0
      have noWeight := (path_prefix_weight_at w A' b' N' x' R' v).eqTrans
        ((congrMul (.eqRefl _) ((Common.congrSg rejected).eqTrans sg_zero)).eqTrans (mul_zero _))
      exact le_congr (mul_eq_zero_of_right noWeight).eqSymm (mul_eq_zero_of_left noWeight).eqSymm (le_refl zero)
    · exact le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_right parent (.impE lower.wk Prf.hyp0))
  have block := extension_block_factor (Γ := Δ) w A' b' N' x' R' v (Order.shift_one_le hb).wk
  have readParent := layer_read (Γ := Δ) (prefixWeight validityB w) R' v y
  simpa only [Δ, A', b', N', x', R', v, y, required, Syn.shift, subst_pairT, validityData, ConciseIPRA.PTm.subst_succ]
    using le_congr (congrMul (.eqRefl _) readParent.eqSymm) block.eqSymm weighted

/-- A row-mass bound on every prefix also supplies the compiled inequality at this depth. -/
theorem extensions_of_row_mass_lower (w bounds : PTm 2) (A b N x R : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] rowMassLower w bounds A b N x R) :
    Γ ⊢[PRAAx] extensions (prefixWeight validityB w) bounds R b (pairT b (validityData A b N x)) :=
  extensions_of_active_row_mass_lower w bounds A b N x R hb
    (.allI (.impI (.impI (.impE h.allOpen.wk.wk Prf.hyp1))))

/-- Active-prefix row-mass lower bounds below the terminal depth supply every counting step. -/
theorem extension_bounds_of_active_row_mass_lower (w bounds : PTm 2) (A b N x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      activeRowMassLower w bounds (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      extensions (prefixWeight validityB w) bounds (var 0) (Syn.shift b)
        (Syn.shift (pairT b (validityData A b N x)))) := by
  refine .allI (.impI ?_)
  have rowBound := Prf.impE h.allOpen.wk Prf.hyp0
  simpa only [Syn.shift, subst_pairT, validityData] using
    extensions_of_active_row_mass_lower w bounds (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x)
      (var 0) (Order.shift_one_le hb).wk rowBound

/-- Row-mass lower bounds below the terminal depth supply every step of the counting theorem. -/
theorem extension_bounds_of_row_mass_lower (w bounds : PTm 2) (A b N x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rowMassLower w bounds (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      extensions (prefixWeight validityB w) bounds (var 0) (Syn.shift b)
        (Syn.shift (pairT b (validityData A b N x)))) := by
  refine extension_bounds_of_active_row_mass_lower w bounds A b N x hb (.allI (.impI ?_))
  have rowBound := Prf.impE h.allOpen.wk Prf.hyp0
  exact .allI (.impI (.impI (.impE rowBound.allOpen.wk.wk Prf.hyp1)))

/-- Any selected table short of the column count has a certified nonzero null vector. -/
theorem short_selection_has_nonzero_null (A b N R v : PTm n) (hR : Γ ⊢[PRAAx] lt R N) :
    Γ ⊢[PRAAx] hasNonzeroNull (rowSelectionTable A (digitRows b R v) R N) R N :=
  fewer_rows_has_nonzero_null _ _ _ (row_selection_shape A (digitRows b R v) R N) hR

/-- Lower bounds on the available row mass for accepted prefixes imply the terminal
support inequality for the actual computed minors. -/
theorem terminal_support_of_active_row_mass_lower (w bounds : PTm 2) (A b N x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      activeRowMassLower w bounds (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0))) :
    Γ ⊢[PRAAx] le (ap2 (prodF bounds) N (pairT b (pairT b (validityData A b N x))))
      (factorial N * ap2 (sumF (minorSupportWeightB w)) (pw b N)
        (pairT A (selectionData b N (validityData A b N x)))) :=
  path_extension_product_bound w bounds A b N x hb
    (extension_bounds_of_active_row_mass_lower w bounds A b N x hb h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanMass
