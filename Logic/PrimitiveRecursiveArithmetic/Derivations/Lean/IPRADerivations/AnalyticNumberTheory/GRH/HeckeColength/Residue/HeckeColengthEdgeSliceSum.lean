import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.Header
import IPRADerivations.Core.CommonLemmas

/-! A contraction over the weight and edge coordinates can be
restricted to one original edge without changing the weight order. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgeSliceSum

open_ipra exports

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def edgeMaskBody (g : PTm 2) : PTm 3 :=
  eqb (fstT (var 2)) (var 1) * inst2 g (var 0) (sndT (var 2))

private theorem edge_mask_at (g : PTm 2) (i e j x : PTm k) :
    Γ ⊢[PRAAx] inst3 (edgeMaskBody g) i j (pairT e x) ≐ eqb e j * inst2 g i x := by
  simp only [edgeMaskBody, inst3, PTm.subst_mul, subst_eqb, subst_fstT, subst_sndT, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact congrMul (Common.congrEqb (fst_pair e x) (.eqRefl j)) (congrInst2 g (.eqRefl i) (snd_pair e x))

private theorem edge_mask_row_at (g : PTm 2) (i E e x : PTm k) (he : Γ ⊢[PRAAx] lt e E) :
    Γ ⊢[PRAAx] inst2 (oB (edgeMaskBody g)) i (pairT E (pairT e x)) ≐ inst2 g i x := by
  refine (oB_at (edgeMaskBody g) i E (pairT e x)).eqTrans ?_
  let y := inst2 g i x
  let f : PTm 2 := var 1
  refine (sum_congr_bounded (rowB (edgeMaskBody g)) (dB f) (pairT i (pairT e x)) (pairT e y) E
    (.allI (.impI ?_))).eqTrans (sum_delta f (x := y) he)
  let sh (t : PTm k) := Syn.shift t
  let j : PTm (k+1) := var 0
  let Δ := lt j (sh E) :: Γ.map Fm.shift
  have src : Δ ⊢[PRAAx] inst2 (rowB (edgeMaskBody g)) j (pairT (sh i) (pairT (sh e) (sh x))) ≐
      eqb (sh e) j * inst2 g (sh i) (sh x) := by
    rw [inst2_rowB]
    have pair : Δ ⊢[PRAAx] sndT (pairT (sh i) (pairT (sh e) (sh x))) ≐ pairT (sh e) (sh x) := snd_pair _ _
    exact (congrInst3 (edgeMaskBody g) (fst_pair _ _) (.eqRefl j) pair).eqTrans (edge_mask_at g _ _ _ _)
  let y' := inst2 g (sh i) (sh x)
  have dst : Δ ⊢[PRAAx] inst2 (dB f) j (pairT (sh e) y') ≐ eqb (sh e) j * y' := by
    rw [inst2_dB]
    exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl j)) (snd_pair _ _)
  simpa only [sh, Δ, j, y, y', Syn.shift, subst_pairT, subst_inst2] using src.eqTrans dst.eqSymm

/-- At the exact mixed-radix addresses, summing a weight-dependent
term masked to one edge preserves precisely the whole weight sum. -/
theorem sum_fixed_edge (g : PTm 2) (H E e x : PTm k)
    (hE : Γ ⊢[PRAAx] le one E) (he : Γ ⊢[PRAAx] lt e E) :
    Γ ⊢[PRAAx] ap2 (sumF (BlockSum.flatB (edgeMaskBody g))) (H*E) (pairT E (pairT e x)) ≐
      ap2 (sumF g) H x := by
  refine (BlockSum.flatten (edgeMaskBody g) (Common.pos_of_one_le hE)).eqTrans ?_
  refine sum_congr_bounded (oB (edgeMaskBody g)) g (pairT E (pairT e x)) x H (.allI (.impI ?_))
  let sh (t : PTm k) := Syn.shift t
  let i : PTm (k+1) := var 0
  let Δ := lt i (sh H) :: Γ.map Fm.shift
  simpa only [Δ, i, sh, Syn.shift, subst_pairT] using
    edge_mask_row_at (Γ := Δ) g i (sh E) (sh e) (sh x) (Order.shift_lt he).wk

/-- A weight and monomial term masked to one original edge. -/
def edgeMonomialMaskBody (g : PTm 3) : PTm 3 :=
  let E := fstT (var 2)
  let ex := sndT (var 2)
  eqb (fstT ex) (rem (var 0) E) * inst3 g (quo (var 0) E) (var 1) (sndT ex)

private theorem edge_monomial_mask_at (g : PTm 3) (u b E e x : PTm k) :
    Γ ⊢[PRAAx] inst3 (edgeMonomialMaskBody g) u b (pairT E (pairT e x)) ≐
      eqb e (rem u E) * inst3 g (quo u E) b x := by
  change Γ ⊢[PRAAx] Syn.subst ![u,b,pairT E (pairT e x)] (edgeMonomialMaskBody g) ≐
    eqb e (rem u E) * inst3 g (quo u E) b x
  simp only [edgeMonomialMaskBody, subst_inst3, PTm.subst_mul, subst_eqb, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, rem, quo, subst_ap2]
  have ex := snd_pair (Γ := Γ) E (pairT e x)
  have hE := fst_pair (Γ := Γ) E (pairT e x)
  refine congrMul (Common.congrEqb (ex.fstE)
    (congrAp2 remF (.eqRefl u) hE)) ?_
  exact congrInst3 g (congrAp2 quoF (.eqRefl u) hE) (.eqRefl b) (ex.sndE)

private theorem edge_monomial_mask_row_at (g : PTm 3) (u B E e x : PTm k) :
    Γ ⊢[PRAAx] inst2 (oB (edgeMonomialMaskBody g)) u (pairT B (pairT E (pairT e x))) ≐
      eqb e (rem u E) * ap2 (sumF (rowB g)) B (pairT (quo u E) x) := by
  refine (oB_at (edgeMonomialMaskBody g) u B (pairT E (pairT e x))).eqTrans ?_
  refine sum_scale_bounded (rowB (edgeMonomialMaskBody g)) (rowB g) B (eqb e (rem u E)) (pairT (quo u E) x)
    (pairT u (pairT E (pairT e x))) (.allI (.impI ?_))
  let sh (t : PTm k) := Syn.shift t
  let β : PTm (k+1) := var 0
  let Δ := lt β (sh B) :: Γ.map Fm.shift
  have left : Δ ⊢[PRAAx] inst2 (rowB (edgeMonomialMaskBody g)) β (pairT (sh u) (pairT (sh E) (pairT (sh e) (sh x)))) ≐
      eqb (sh e) (rem (sh u) (sh E)) * inst3 g (quo (sh u) (sh E)) β (sh x) := by
    rw [inst2_rowB]
    exact (congrInst3 (edgeMonomialMaskBody g) (fst_pair _ _) (.eqRefl β) (snd_pair _ _)).eqTrans
      (edge_monomial_mask_at g (sh u) β (sh E) (sh e) (sh x))
  have right : Δ ⊢[PRAAx] inst2 (rowB g) β (pairT (quo (sh u) (sh E)) (sh x)) ≐ inst3 g (quo (sh u) (sh E)) β (sh x) := by
    rw [inst2_rowB]
    exact congrInst3 g (fst_pair _ _) (.eqRefl β) (snd_pair _ _)
  simpa only [Δ, β, sh, Syn.shift, subst_pairT, subst_eqb, rem, quo, subst_ap2] using
    left.eqTrans (congrMul (.eqRefl _) right.eqSymm)

/-- Read the masked summand at a flat address. The two other indices
are the original weight and monomial, in that order. -/
theorem masked_edge_monomial_term_at (g : PTm 3) (s B E e x : PTm k) :
    Γ ⊢[PRAAx] inst2 (BlockSum.flatB (edgeMonomialMaskBody g)) s (pairT B (pairT E (pairT e x))) ≐
      eqb e (rem (quo s B) E) * inst3 g (quo (quo s B) E) (rem s B) x :=
  (BlockSum.flat_at (edgeMonomialMaskBody g) s B (pairT E (pairT e x))).eqTrans
    (edge_monomial_mask_at g (quo s B) (rem s B) E e x)

/-- The original all-edge contraction with a fixed edge mask reduces
to a double sum over the original weight and monomial coordinates. -/
theorem sum_fixed_edge_and_monomial (g : PTm 3) (H E B e x : PTm k)
    (hE : Γ ⊢[PRAAx] le one E) (hB : Γ ⊢[PRAAx] le one B) (he : Γ ⊢[PRAAx] lt e E) :
    Γ ⊢[PRAAx] ap2 (sumF (BlockSum.flatB (edgeMonomialMaskBody g))) ((H*E)*B) (pairT B (pairT E (pairT e x))) ≐
      ap2 (sumF (oB g)) H (pairT B x) := by
  refine (BlockSum.flatten (edgeMonomialMaskBody g) (Common.pos_of_one_le hB)).eqTrans ?_
  refine (sum_congr_bounded (oB (edgeMonomialMaskBody g)) (BlockSum.flatB (edgeMaskBody (oB g)))
    (pairT B (pairT E (pairT e x))) (pairT E (pairT e (pairT B x))) (H*E) (.allI (.impI ?_))).eqTrans
      (sum_fixed_edge (oB g) H E e (pairT B x) hE he)
  let sh (t : PTm k) := Syn.shift t
  let u : PTm (k+1) := var 0
  let Δ := lt u (Syn.shift (H*E)) :: Γ.map Fm.shift
  let weight := quo u (sh E)
  let edge := rem u (sh E)
  have left := edge_monomial_mask_row_at (Γ := Δ) g u (sh B) (sh E) (sh e) (sh x)
  have right := (BlockSum.flat_at (Γ := Δ) (edgeMaskBody (oB g)) u (sh E) (pairT (sh e) (pairT (sh B) (sh x)))).eqTrans
    (edge_mask_at (oB g) weight (sh e) edge (pairT (sh B) (sh x)))
  have row := oB_at (Γ := Δ) g weight (sh B) (sh x)
  simpa only [Δ, u, sh, Syn.shift, subst_pairT] using
    (left.eqTrans ((congrMul (.eqRefl _) row.eqSymm).eqTrans right.eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgeSliceSum
