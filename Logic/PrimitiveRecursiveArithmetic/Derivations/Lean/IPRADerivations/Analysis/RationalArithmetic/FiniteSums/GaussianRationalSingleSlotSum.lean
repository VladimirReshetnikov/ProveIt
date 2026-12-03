import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic

/-! # A single selected slot in a Gaussian-rational finite sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalSingleSlotSum

open_ipra
open GaussianRationalHorner (canonical qzero subst_qzero)
open GaussianRationalSyntheticDivision (qzero_canonical qzero_add qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalFiniteSum (sum subst_sum)
open RationalArithmetic (select subst_select select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slot (i e q : PTm n) : PTm n := select (eqb i e) qzero q
ipra_subst slot

theorem slot_hit (i e q : PTm n) (h : Γ ⊢[PRAAx] i ≐ e) :
    Γ ⊢[PRAAx] slot i e q ≐ q :=
  select_one _ _ _ (eqb_of_eq h)

theorem slot_miss (i e q : PTm n) (h : Γ ⊢[PRAAx] neg (i ≐ e)) :
    Γ ⊢[PRAAx] slot i e q ≐ qzero :=
  select_zero _ _ _ (eqb_of_ne h)

def slotBody : PTm 2 := slot (var 0) (fstT (var 1)) (sndT (var 1))
def slotSum (e m q : PTm n) : PTm n := sum slotBody m (pairT e q)
ipra_subst slotSum

theorem slot_at (e i q : PTm n) :
    Γ ⊢[PRAAx] inst2 slotBody i (pairT e q) ≐ slot i e q := by
  simp only [slotBody, inst2, subst_slot, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (slot (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl i, fst_pair _ _, snd_pair _ _]

private def law (e m q : PTm n) : Fm PTm n :=
  (lt e m ⟶ slotSum e m q ≐ q) ⋏ (le m e ⟶ slotSum e m q ≐ qzero)
ipra_subst law

private theorem law_zero (e q : PTm n) : Γ ⊢[PRAAx] law e zero q := by
  refine .andI (.impI ?_) (.impI (GaussianRationalFiniteSum.sum_zero _ _))
  exact lt_irrefl e _ (lt_of_lt_of_le Prf.hyp0 (zero_le e))

private theorem slot_succ (e m q : PTm n) : Γ ⊢[PRAAx]
    slotSum e (succ m) q ≐ GaussianRationalHorner.qadd (slotSum e m q) (slot m e q) :=
  (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans (qadd_congr (.eqRefl _) (slot_at e m q))

private theorem law_step (e m q : PTm n) (hq : Γ ⊢[PRAAx] canonical q)
    (ih : Γ ⊢[PRAAx] law e m q) : Γ ⊢[PRAAx] law e (succ m) q := by
  refine .andI (.impI ?_) (.impI ?_)
  · refine .orE (lt_or_le e m) ?_ ?_
    · let Δ := lt e m :: lt e (succ m) :: Γ
      have before : Δ ⊢[PRAAx] slotSum e m q ≐ q := .impE ih.wk.wk.andE₁ Prf.hyp0
      have miss : Δ ⊢[PRAAx] slot m e q ≐ qzero := by
        apply slot_miss
        refine .impI ?_
        have strict : ((m ≐ e) :: Δ) ⊢[PRAAx] lt e m := Prf.hyp1
        exact lt_irrefl e _ (lt_congr (.eqRefl e) Prf.hyp0 strict)
      exact (slot_succ e m q).eqTrans
        ((qadd_congr before miss).eqTrans (qadd_zero_right q hq.wk.wk))
    · let Δ := le m e :: lt e (succ m) :: Γ
      have eq : Δ ⊢[PRAAx] m ≐ e := le_antisymm Prf.hyp0 (Order.le_of_lt_succ Prf.hyp1)
      have before : Δ ⊢[PRAAx] slotSum e m q ≐ qzero := .impE ih.wk.wk.andE₂ Prf.hyp0
      exact (slot_succ e m q).eqTrans
        ((qadd_congr before (slot_hit m e q eq)).eqTrans (qzero_add q hq.wk.wk))
  · let Δ := le (succ m) e :: Γ
    have earlier : Δ ⊢[PRAAx] le m e := le_trans (le_succ_self m) Prf.hyp0
    have before : Δ ⊢[PRAAx] slotSum e m q ≐ qzero := .impE ih.wk.andE₂ earlier
    have miss : Δ ⊢[PRAAx] slot m e q ≐ qzero := by
      apply slot_miss
      refine .impI ?_
      have strict : ((m ≐ e) :: Δ) ⊢[PRAAx] lt m e := Prf.hyp1
      exact lt_irrefl e _ (lt_congr Prf.hyp0 (.eqRefl e) strict)
    exact (slot_succ e m q).eqTrans
      ((qadd_congr before miss).eqTrans (qzero_add qzero qzero_canonical))

/-- A bounded sum of the single-slot program returns its payload. -/
theorem sum_slot (e m q : PTm n) (hq : Γ ⊢[PRAAx] canonical q)
    (h : Γ ⊢[PRAAx] lt e m) : Γ ⊢[PRAAx] slotSum e m q ≐ q := by
  have shiftQ : Γ.map Fm.shift ⊢[PRAAx] canonical (Syn.shift q) := by
    simpa only [Fm.shift, Syn.shift, GaussianRationalHorner.subst_canonical] using hq.shift
  have all : Γ ⊢[PRAAx] .all (law (Syn.shift e) (var 0) (Syn.shift q)) := by
    ipra_qfind (⟨⟨le_QF _ _, trivial⟩, ⟨le_QF _ _, trivial⟩⟩) [subst_law]
    · exact law_zero e q
    · exact law_step _ _ _ shiftQ.wk Prf.hyp0
  have done : Γ ⊢[PRAAx] law e m q := by
    simpa only [subst_law, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE m
  exact .impE done.andE₁ h

end LeanProofs.IPRA.Analysis.GaussianRationalSingleSlotSum
