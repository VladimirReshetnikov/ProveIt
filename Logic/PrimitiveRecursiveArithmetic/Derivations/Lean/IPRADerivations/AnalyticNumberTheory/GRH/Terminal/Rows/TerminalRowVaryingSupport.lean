import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSupportMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowRejectedMask

/-!
# Depth-dependent weighted terminal support cuts

The cutoff at depth `R` uses the rank cut for the remaining
dimension `N ∸ R`. Package all these cuts as one primitive-recursive
product so the terminal counting theorem can consume them directly.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowVaryingSupport

open_ipra exports
open TerminalRowSupportMinimum (omega subst_omega)
open TerminalRowRejectedMask (omega_le_extension_mass)
open TerminalRowSpanWeight (validityData)
open TerminalRowSpanMass (rowMassLower extensionRowMass extension_bounds_of_row_mass_lower)
open TerminalRowRankInduction (path_extension_product_bound)
open TerminalRowExtensionBound (selectionData)
open TerminalRowMinorSupport (minorSupportWeightB)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape subst_shape)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At depth `R` charge the cut for the remaining `N ∸ R` dimensions. -/
def supportCutB (w : PTm 2) : PTm 2 :=
  let d := sndT (sndT (var 1))
  let N := fstT (sndT d)
  omega w (fstT (sndT (sndT d))) (fstT d) N (monus N (var 0)) d

/-- Read the precise cut from the data used by the extension theorem. -/
theorem support_cut_at (w : PTm 2) (A b N x R : PTm n) :
    Γ ⊢[PRAAx] inst2 (supportCutB w) R (pairT b (pairT b (validityData A b N x))) ≐
      omega w A b N (monus N R) (validityData A b N x) := by
  let d := validityData A b N x
  let input := pairT b (pairT b d)
  have outer : Γ ⊢[PRAAx] sndT input ≐ pairT b d := snd_pair b _
  have data := (congrSnd outer).eqTrans (snd_pair b d)
  have cols := (congrSnd data).eqTrans (snd_pair b (pairT N (pairT A x)))
  have tail := (congrSnd cols).eqTrans (snd_pair N (pairT A x))
  have size := (congrFst cols).eqTrans (fst_pair N (pairT A x))
  change Γ ⊢[PRAAx] Syn.subst ![R, input] (supportCutB w) ≐ _
  simp only [supportCutB, subst_omega, subst_sndT, subst_fstT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, PTm.subst_monus]
  ipra_congr (omega w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst tail).eqTrans (fst_pair _ _), (congrFst data).eqTrans (fst_pair _ _),
      size, congrMonus size (.eqRefl R), data] using [subst_omega]

/-- The product of the cuts for remaining dimensions `N, N-1, …, 1`. -/
def supportProduct (w : PTm 2) (A b N x : PTm n) : PTm n :=
  ap2 (prodF (supportCutB w)) N (pairT b (pairT b (validityData A b N x)))

/-- The varying cuts lower-bound the weighted support of the actual nonzero terminal minors. -/
theorem omega_product_le_terminal_support (w : PTm 2) (A b N x : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (supportProduct w A b N x)
      (factorial N * ap2 (sumF (minorSupportWeightB w)) (pw b N)
        (pairT A (selectionData b N (validityData A b N x)))) := by
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let x' := Syn.shift x
  have shiftShape : Γ.map Fm.shift ⊢[PRAAx] shape A' b' N' := by
    simpa only [Fm.shift, subst_shape, Syn.shift, A', b', N'] using hA.shift
  have rowBounds : Γ ⊢[PRAAx] .all (lt (var 0) N' ⟶ rowMassLower w (supportCutB w) A' b' N' x' (var 0)) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let Δ := lt (var 0) N' :: Γ.map Fm.shift
    have hr : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
    have hs : Δ.map Fm.shift ⊢[PRAAx] shape (Syn.shift A') (Syn.shift b') (Syn.shift N') := by
      simpa only [Fm.shift, subst_shape, Syn.shift] using shiftShape.wk.shift
    let R' := Syn.shift (var 0 : PTm (n + 1))
    let Δ' := lt (var 0) (pw (Syn.shift b') R') :: Δ.map Fm.shift
    have lower := omega_le_extension_mass (Γ := Δ') w (Syn.shift A') (Syn.shift b')
      (Syn.shift N') (Syn.shift x') R' (var 0) hs.wk (le_of_lt (Order.shift_lt hr)).wk
    have read := support_cut_at (Γ := Δ') w (Syn.shift A') (Syn.shift b')
      (Syn.shift N') (Syn.shift x') R'
    simpa only [Δ', Δ, R', pw, Syn.shift, subst_inst2, subst_pairT, subst_ap2, validityData, Syn.subst_var,
      Syn.subst_subst] using le_congr read.eqSymm (.eqRefl _) lower
  exact path_extension_product_bound w (supportCutB w) A b N x hb
    (extension_bounds_of_row_mass_lower w (supportCutB w) A b N x hb rowBounds)

/-- Universally close the presented-table inequality over its numerical parameters. -/
theorem actual_omega_product_lower_closed (w : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (shape (var 0) (var 1) (var 2) ⟶ le one (var 1) ⟶
        le (supportProduct w (var 0) (var 1) (var 2) (var 3))
          (factorial (var 2) * ap2 (sumF (minorSupportWeightB w)) (pw (var 1) (var 2))
            (pairT (var 0) (selectionData (var 1) (var 2) (validityData (var 0) (var 1) (var 2) (var 3)))))) :=
  closeUniv 4 (.impI (.impI (omega_product_le_terminal_support w _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowVaryingSupport
