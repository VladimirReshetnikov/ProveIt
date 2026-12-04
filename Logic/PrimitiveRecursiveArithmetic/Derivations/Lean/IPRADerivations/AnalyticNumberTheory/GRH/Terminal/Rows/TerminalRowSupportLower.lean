import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSupportMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSpanMass

/-!
# The first terminal row support cut

A nonzero null vector for the prefix gives a mask of the global rows that
vanish on that vector. All omitted rows extend the prefix. The literal
weighted extension mass is therefore at least the computed first support
minimum.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSupportLower

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape subst_shape nullRows subst_nullRows rowDot)
open LeanProofs.IPRA.Analysis.GaussianRationalFreeColumnVector (nonzeroVector)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (vectorDot)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (hasNonzeroNull)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open TerminalRowExtensionBound (selectionData)
open TerminalRowMinorSupport (minorSupportWeightB)
open TerminalRowRankInduction (path_extension_product_bound)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowMinor (rowSelectionTable subst_rowSelectionTable)
open TerminalRowSpanWeight (validityData)
open TerminalRowSpanExtension (rowExtensionBit row_extension_bit_of_visible)
open TerminalRowSpanMass (extensionRowMass subst_extensionRowMass row_sum_le_extension_mass
  short_selection_has_nonzero_null rowMassLower extension_bounds_of_row_mass_lower)
open TerminalRowSupportMinimum (omega subst_omega omittedWeight omittedBody omitted_body_at
  kernelMask subst_kernelMask kernel_mask_at row_dot_vector omega_one_le_kernel_visible)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At any prefix, a nonzero null vector proves a lower bound on the extension mass. -/
theorem omega_one_le_extension_mass_of_null (w : PTm 2) (A b N x R v l : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N)
    (hNull : Γ ⊢[PRAAx] nullRows (rowSelectionTable A (digitRows b R v) R N) R N l)
    (hl : Γ ⊢[PRAAx] nonzeroVector l N) :
    Γ ⊢[PRAAx] le (omega w A b N one (validityData A b N x))
      (extensionRowMass w A b N x R v) := by
  let y := validityData A b N x
  refine le_trans (omega_one_le_kernel_visible w A b N y l hA hl) ?_
  refine row_sum_le_extension_mass (omittedBody w) w A b N x R v (pairT (kernelMask A b N l) y)
    (.allI (.impI ?_))
  simp only [Syn.shift, subst_pairT, subst_kernelMask, y, validityData]
  let r : PTm (n + 1) := var 0
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let x' := Syn.shift x
  let R' := Syn.shift R
  let v' := Syn.shift v
  let l' := Syn.shift l
  let Δ := lt r b' :: Γ.map Fm.shift
  let P := digitRows b' R' v'
  let t := rowDot A' N' l' r
  let weight := inst2 w r (validityData A' b' N' x')
  have hNull' : Δ ⊢[PRAAx] nullRows (rowSelectionTable A' P R' N') R' N' l' := by
    simpa only [Fm.shift, subst_nullRows, subst_rowSelectionTable, subst_digitRows, Syn.shift,
      A', b', N', R', v', l', P, Δ] using hNull.shift.wk
  have hm := kernel_mask_at (Γ := Δ) A' b' N' l' r Prf.hyp0
  have read := omitted_body_at (Γ := Δ) w (validityData A' b' N' x') (kernelMask A' b' N' l') r
  refine .orE (eq_or_ne (Γ := Δ) t qzero) ?_ ?_
  · have off := (congrMonus (.eqRefl one) (hm.wk.eqTrans (eqb_of_eq Prf.hyp0))).eqTrans (monus_self _)
    have z := read.wk.eqTrans ((congrMul (.eqRefl weight) off).eqTrans (mul_zero weight))
    exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
  · have rd := row_dot_vector (Γ := Δ) A' N' l' r
    have visible : neg (t ≐ qzero) :: Δ ⊢[PRAAx] neg (vectorDot N' (entry A' r) l' ≐ qzero) :=
      .impI (.impE Prf.hyp1 (rd.wk.wk.eqTrans Prf.hyp0))
    have allow := row_extension_bit_of_visible A' P R' N' r l' hNull'.wk visible
    have on := (congrMonus (.eqRefl one) (hm.wk.eqTrans (eqb_of_ne Prf.hyp0))).eqTrans (monus_zero _)
    have left := read.wk.eqTrans ((congrMul (.eqRefl weight) on).eqTrans (Common.mul_one_right weight))
    have right := (congrMul (.eqRefl weight) allow).eqTrans (Common.mul_one_right weight)
    exact le_congr left.eqSymm right.eqSymm (le_refl _)

/-- Every shorter prefix has extension mass at least the first weighted support minimum. -/
theorem omega_one_le_extension_mass_of_short (w : PTm 2) (A b N x R v : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N) (hR : Γ ⊢[PRAAx] lt R N) :
    Γ ⊢[PRAAx] le (omega w A b N one (validityData A b N x))
      (extensionRowMass w A b N x R v) := by
  refine .exE (short_selection_has_nonzero_null A b N R v hR) ?_
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let x' := Syn.shift x
  let R' := Syn.shift R
  let v' := Syn.shift v
  let l : PTm (n + 1) := var 0
  let P := length l ≐ N' ⋏
    (nonzeroVector l N' ⋏ nullRows (rowSelectionTable A' (digitRows b' R' v') R' N') R' N' l)
  let Δ := P :: Γ.map Fm.shift
  have witness : Δ ⊢[PRAAx] P := Prf.hyp0
  have hA' : Γ.map Fm.shift ⊢[PRAAx] shape A' b' N' := by
    simpa only [Fm.shift, subst_shape, Syn.shift, A', b', N'] using hA.shift
  have lower := omega_one_le_extension_mass_of_null w A' b' N' x' R' v' l hA'.wk
    witness.andE₂.andE₂ witness.andE₂.andE₁
  simpa only [Fm.shift, subst_le, subst_omega, subst_extensionRowMass, validityData, subst_pairT,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.shift, A', b', N', x', R', v',
    hasNonzeroNull, subst_rowSelectionTable, subst_digitRows, P, l, Δ] using lower

private def constantCut (w : PTm 2) : PTm 2 :=
  let d := sndT (sndT (var 1))
  omega w (fstT (sndT (sndT d))) (fstT d) (fstT (sndT d)) one d

private theorem constant_cut_at (w : PTm 2) (A b N x R : PTm n) :
    Γ ⊢[PRAAx] inst2 (constantCut w) R (pairT b (pairT b (validityData A b N x))) ≐
      omega w A b N one (validityData A b N x) := by
  let d := validityData A b N x
  let input := pairT b (pairT b d)
  have outer : Γ ⊢[PRAAx] sndT input ≐ pairT b d := snd_pair b _
  have data := (congrSnd outer).eqTrans (snd_pair b d)
  have cols := (congrSnd data).eqTrans (snd_pair b (pairT N (pairT A x)))
  have tail := (congrSnd cols).eqTrans (snd_pair N (pairT A x))
  change Γ ⊢[PRAAx] Syn.subst ![R, input] (constantCut w) ≐ _
  simp only [constantCut, subst_omega, subst_sndT, subst_fstT, Syn.subst_var, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  ipra_congr (omega w (var 0) (var 1) (var 2) one (var 3) : PTm 4)
    with [(congrFst tail).eqTrans (fst_pair _ _), (congrFst data).eqTrans (fst_pair _ _),
      (congrFst cols).eqTrans (fst_pair _ _), data] using [subst_omega]

/-- Using the first cut at each depth gives a uniform support bound for the actual minors. -/
theorem omega_one_power_le_terminal_support (w : PTm 2) (A b N x : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (pw (omega w A b N one (validityData A b N x)) N)
      (factorial N * ap2 (sumF (minorSupportWeightB w)) (pw b N)
        (pairT A (selectionData b N (validityData A b N x)))) := by
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let x' := Syn.shift x
  have shiftShape : Γ.map Fm.shift ⊢[PRAAx] shape A' b' N' := by
    simpa only [Fm.shift, subst_shape, Syn.shift, A', b', N'] using hA.shift
  have rowBounds : Γ ⊢[PRAAx] .all (lt (var 0) N' ⟶ rowMassLower w (constantCut w) A' b' N' x' (var 0)) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let Δ := lt (var 0) N' :: Γ.map Fm.shift
    have hr : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
    have hs : Δ.map Fm.shift ⊢[PRAAx] shape (Syn.shift A') (Syn.shift b') (Syn.shift N') := by
      simpa only [Fm.shift, subst_shape, Syn.shift] using shiftShape.wk.shift
    let R' := Syn.shift (var 0 : PTm (n + 1))
    let Δ' := lt (var 0) (pw (Syn.shift b') R') :: Δ.map Fm.shift
    have lower := omega_one_le_extension_mass_of_short (Γ := Δ') w (Syn.shift A') (Syn.shift b')
      (Syn.shift N') (Syn.shift x') R' (var 0) hs.wk (Order.shift_lt hr).wk
    have read := constant_cut_at (Γ := Δ') w (Syn.shift A') (Syn.shift b')
      (Syn.shift N') (Syn.shift x') R'
    simpa only [Δ', Δ, R', pw, Syn.shift, subst_inst2, subst_pairT, subst_ap2, validityData, Syn.subst_var,
      Syn.subst_subst] using
      le_congr read.eqSymm (.eqRefl _) lower
  have product : Γ ⊢[PRAAx] ap2 (prodF (constantCut w)) N (pairT b (pairT b (validityData A b N x))) ≐
      pw (omega w A b N one (validityData A b N x)) N := by
    refine prod_const_of _ _ _ _ (.allI (.impI ?_))
    simpa only [A', b', N', x', Syn.shift, subst_pairT, validityData, subst_omega, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
      constant_cut_at (Γ := lt (var 0) N' :: Γ.map Fm.shift) w A' b' N' x' (var 0)
  exact le_congr product (.eqRefl _) (path_extension_product_bound w (constantCut w) A b N x hb
    (extension_bounds_of_row_mass_lower w (constantCut w) A b N x hb rowBounds))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSupportLower
