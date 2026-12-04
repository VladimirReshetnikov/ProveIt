import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotMatrix

/-!
# Choose the row whose source coordinate divides every coordinate

The original valuation argument chooses a maximal principal ideal,
so its coordinate divides each target. The bounded test searches that
criterion directly at the precision of the source residue matrix.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotSelection

open_ipra exports
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries (first first_found inst2_nf nf)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bit_cases bounded_reflection)
open HeckeColengthQuotientSearch (quotientBound subst_quotientBound)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (rowQuotient subst_rowQuotient pivotMatrix sourceColumn updatedCoordinate
  updated_nonpivot_coordinate_zero)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def pivotSyntax (P C F n p : PTm k) : BFm k :=
  .all n (.le (succ (rowQuotient (Syn.shift P) (Syn.shift C) (Syn.shift F) (Syn.shift p) (var 0)))
    (quotientBound (Syn.shift P)))

/-- The first-order condition for an eligible pivot. -/
def eligible (P C F n p : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶
    lt (rowQuotient (Syn.shift P) (Syn.shift C) (Syn.shift F) (Syn.shift p) (var 0))
      (quotientBound (Syn.shift P)))

/-- Test every row of the actual finite source family for divisibility
by the proposed pivot. -/
def eligibleBit (P C F n p : PTm k) : PTm k :=
  bit (pivotSyntax (var 0) (var 1) (var 2) (var 3) (var 4)) ![P,C,F,n,p]

ipra_subst eligibleBit [bit_subst]

theorem eligible_bit_reflect (P C F n p : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (eligibleBit P C F n p ≐ one) (eligible P C F n p) := by
  have h3 : (![P,C,F,n,p] : Fin 5 → PTm k) 3 = n := rfl
  have h4 : (![P,C,F,n,p] : Fin 5 → PTm k) 4 = p := rfl
  simpa only [eligibleBit, eligible, pivotSyntax, formula, BFm.le, lt, le, h3, h4,
    Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_le, subst_rowQuotient, subst_quotientBound,
    Syn.subst_var, Syn.up_zero, Syn.up_succ, Foundations.BoundedFormulas.subst_up_shift',
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, LeanProofs.IPRA.PTm.subst_monus,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons] using
    bounded_reflection (Γ := Γ) (pivotSyntax (var 0) (var 1) (var 2) (var 3) (var 4)) ![P,C,F,n,p]

theorem eligible_quotient_at (P C F n p i : PTm k)
    (h : Γ ⊢[PRAAx] eligible P C F n p) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] lt (rowQuotient P C F p i) (quotientBound P) := by
  have rule : Γ ⊢[PRAAx] lt i n ⟶ lt (rowQuotient P C F p i) (quotientBound P) := by
    ipra_simpa_inst [eligible, Fm.subst_imp, subst_lt, subst_rowQuotient, subst_quotientBound] using
      Prf.allE i h
  exact rule.impE hi

private def pivotData (P C F n : PTm k) : PTm k := pairT (pairT P C) (pairT F n)

ipra_subst pivotData [subst_pairT]

private def candidateBody : PTm 2 :=
  eligibleBit (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem candidate_body_at (P C F n p : PTm k) :
    Γ ⊢[PRAAx] inst2 candidateBody p (pivotData P C F n) ≐ eligibleBit P C F n p := by
  simp only [candidateBody, pivotData, inst2, subst_eligibleBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT F n)
  have fn := snd_pair (Γ := Γ) (pairT P C) (pairT F n)
  ipra_congr (eligibleBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [pc.fstE, pc.sndE, fn.fstE, fn.sndE, .eqRefl p]

/-- Select the first eligible pivot row, or return the length on failure. -/
def choosePivot (P C F n : PTm k) : PTm k := first candidateBody n (pivotData P C F n)

ipra_subst choosePivot [first, Search.mu, subst_ap2, subst_pivotData]

theorem choose_pivot_eligible (P C F n : PTm k)
    (h : Γ ⊢[PRAAx] lt (choosePivot P C F n) n) :
    Γ ⊢[PRAAx] eligible P C F n (choosePivot P C F n) := by
  let p := choosePivot P C F n
  have eq := candidate_body_at (Γ := Γ) P C F n p
  have cases : Γ ⊢[PRAAx] (eligibleBit P C F n p ≐ zero) ⋎ (eligibleBit P C F n p ≐ one) := by
    unfold eligibleBit
    exact bit_cases _ _
  have hit := eq.eqSymm.eqTrans (first_found candidateBody
    (.orE cases (.orI₁ (eq.wk.eqTrans Prf.hyp0)) (.orI₂ (eq.wk.eqTrans Prf.hyp0))) h)
  exact (eligible_bit_reflect _ _ _ _ _).iffMp hit

theorem choose_pivot_of_eligible (P C F n p : PTm k)
    (hp : Γ ⊢[PRAAx] lt p n) (h : Γ ⊢[PRAAx] eligible P C F n p) :
    Γ ⊢[PRAAx] lt (choosePivot P C F n) n := by
  have hit := (candidate_body_at P C F n p).eqTrans ((eligible_bit_reflect _ _ _ _ _).iffMpr h)
  have nf0 : Γ ⊢[PRAAx] inst2 (nf candidateBody) p (pivotData P C F n) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) hit).eqTrans (monus_self one)
  exact (Search.search_found nf0 hp).andE₁

/-- Apply the actual selected-pivot update to the chosen source column. -/
def carryColumn (P C A a n c : PTm k) : PTm k :=
  let F := sourceColumn A n c
  pivotMatrix P C F a (choosePivot P C F n) n

/-- The computed pivot clears every other row coordinate of the same
source column, once it has been found. -/
theorem chosen_pivot_clears_column (P C A a n c i l : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P))
    (h : Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn A n c) n) n)
    (hi : Γ ⊢[PRAAx] lt i n) (hl : Γ ⊢[PRAAx] lt l (width P))
    (hne : Γ ⊢[PRAAx] neg (i ≐ choosePivot P C (sourceColumn A n c) n)) :
    Γ ⊢[PRAAx] updatedCoordinate P C (sourceColumn A n c) a
      (choosePivot P C (sourceColumn A n c) n) i l ≐ zero :=
  updated_nonpivot_coordinate_zero _ _ _ _ _ _ _ hQ hne
    (eligible_quotient_at _ _ _ _ _ _ (choose_pivot_eligible _ _ _ _ h) hi) hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotSelection
