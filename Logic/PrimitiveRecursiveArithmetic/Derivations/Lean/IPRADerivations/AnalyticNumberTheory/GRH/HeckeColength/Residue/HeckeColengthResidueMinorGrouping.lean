import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthFiniteInvolution
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLastRowGrouping
import IPRADerivations.Foundations.SumLocal

/-!
# Group and localize the natural residue determinant sums

Use the same rank permutation as the scalar cofactor proof. If all
other column blocks vanish, the full sum is its one retained block.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorGrouping

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowGrouping
  (packBody unpackBody originalBody reorderedBody original_body_at unpack_range after_unpack)
open LeanProofs.IPRA.Foundations.RuntimePermutationPacking (grid subst_grid column successor_count)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count words_nonempty)
open LeanProofs.IPRA.Foundations.SumLocal (sum_local)
open HeckeColengthFiniteInvolution (boundedLeftInverse sum_reindex_left_inverse)

set_option autoImplicit false
set_option maxHeartbeats 390000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The natural determinant terms are grouped in the exact rectangular
rank order used by the original last-row cofactor decomposition. -/
theorem natural_sum_grouped (f : PTm 2) (m x : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF f) (count (succ m)) x ≐ ap2 (sumF (reorderedBody f)) (grid m) (pairT m x) := by
  have body := sum_congr_bounded (Γ := Γ) f (originalBody f) x (pairT m x) (count (succ m))
    (.allI (.impI (by
      simpa only [Syn.shift, subst_pairT] using (original_body_at f (Syn.shift m) (Syn.shift x) (var 0)).eqSymm)))
  have range := unpack_range (Γ := Γ) m x
  have inverse := after_unpack (Γ := Γ) m x
  have literal : Γ ⊢[PRAAx] boundedLeftInverse unpackBody packBody (grid m) (pairT m x) :=
    .allI (.impI (.andI (range.allOpen.wk.impE Prf.hyp0) (inverse.allOpen.wk.impE Prf.hyp0)))
  exact body.eqTrans
    ((congrAp2 (sumF (originalBody f)) (successor_count m) (.eqRefl _)).eqTrans
      (sum_reindex_left_inverse (originalBody f) unpackBody packBody (grid m) (pairT m x) literal).eqSymm)

/-- The rank body vanishes outside one column of its rectangular
grouping. -/
def outsideMinorBlock (f : PTm 2) (m c x : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift (grid m)) ⟶
    neg (quo (var 0) (Syn.shift (count m)) ≐ Syn.shift c) ⟶ inst2 f (var 0) (Syn.shift x) ≐ zero)

private theorem shift_grid (m : PTm k) : Syn.shift (grid m) = grid (Syn.shift m) := by
  simp only [Syn.shift, subst_grid]

private theorem shift_count (m : PTm k) : Syn.shift (count m) = count (Syn.shift m) := by
  simp only [Syn.shift, subst_count]

ipra_subst outsideMinorBlock [quo, subst_ap2, subst_inst2, shift_grid, shift_count, Syn.subst_shift, Syn.shift_subst]

/-- Localize the original rectangular rank grouping to the specified
column block when every other block has zero terms. -/
theorem natural_sum_only_minor_block (f : PTm 2) (m c x : PTm k)
    (hc : Γ ⊢[PRAAx] lt c (succ m))
    (offZero : Γ ⊢[PRAAx] outsideMinorBlock f m c x) :
    Γ ⊢[PRAAx] ap2 (sumF f) (grid m) x ≐ ap2 (sumF (offB f)) (count m) (pairT (count m*c) x) := by
  let w := count m
  let L := w*c
  let H := L+w
  have head : Γ ⊢[PRAAx] le L H := le_add_right L w
  have hH : Γ ⊢[PRAAx] H ≐ w*succ c := (mul_succ w c).eqSymm
  have tail : Γ ⊢[PRAAx] le H (grid m) :=
    le_congr hH.eqSymm (.eqRefl _) (mul_le_mul_left w hc)
  have hlo : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ inst2 f (var 0) (Syn.shift x) ≐ zero) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
    let v : PTm (k+1) := var 0
    let w' := count (Syn.shift m)
    let c' := Syn.shift c
    have live : Δ ⊢[PRAAx] lt v (Syn.shift L) := Prf.hyp0
    have within : Δ ⊢[PRAAx] lt v (w'*c') := by
      simpa only [Δ, L, w, w', c', Syn.shift, subst_count, PTm.subst_mul] using live
    have no := Common.ne_of_lt (Division.quo_lt_of_lt_mul (Common.pos_of_one_le (words_nonempty (Syn.shift m))) within)
    have rankLive := lt_of_lt_of_le live (Order.shift_le (le_trans head tail)).wk
    exact (offZero.allOpen.wk.impE rankLive).impE (by
      simpa only [Δ, w', c', Syn.shift, subst_count] using no)
  have hhi : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (monus (grid m) H)) ⟶
      inst2 f (Syn.shift H + var 0) (Syn.shift x) ≐ zero) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (monus (grid m) H)) :: Γ.map Fm.shift
    let v : PTm (k+1) := var 0
    let w' := count (Syn.shift m)
    let c' := Syn.shift c
    let z := Syn.shift H+v
    have room : Δ ⊢[PRAAx] lt v (Syn.shift (monus (grid m) H)) := Prf.hyp0
    have finish : Δ ⊢[PRAAx] Syn.shift (grid m) ≐ Syn.shift H + Syn.shift (monus (grid m) H) := by
      simpa only [Δ, Syn.shift, PTm.subst_add] using (Order.shift_eq (eq_add_of_le tail)).wk
    have rankLive := lt_congr (.eqRefl z) finish.eqSymm
      (Foundations.SequenceComposition.add_lt_left (Syn.shift H) room)
    have h' : Δ ⊢[PRAAx] Syn.shift H ≐ w'*succ c' := by
      simpa only [Δ, w, w', c', Syn.shift, subst_count, PTm.subst_mul, ConciseIPRA.PTm.subst_succ] using
        (Order.shift_eq hH).wk
    have lower : Δ ⊢[PRAAx] le (w'*succ c') z :=
      le_congr h' (.eqRefl z) (le_add_right (Syn.shift H) v)
    have no := Order.ne_symm (Common.ne_of_lt
      (Division.le_quo_of_mul_le (Common.pos_of_one_le (words_nonempty (Syn.shift m))) lower))
    have use : Δ ⊢[PRAAx] lt z (Syn.shift (grid m)) ⟶
        neg (quo z (Syn.shift w) ≐ c') ⟶ inst2 f z (Syn.shift x) ≐ zero := by
      have all : Δ ⊢[PRAAx] outsideMinorBlock f (Syn.shift m) c' (Syn.shift x) := by
        simpa only [Δ, c', Fm.shift, Syn.shift, subst_outsideMinorBlock] using offZero.shift.wk
      have use' : Δ ⊢[PRAAx] lt z (grid (Syn.shift m)) ⟶
          neg (quo z (count (Syn.shift m)) ≐ c') ⟶ inst2 f z (Syn.shift x) ≐ zero := by
        simpa only [outsideMinorBlock, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_neg, quo, subst_ap2, subst_inst2,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] using all.allE z
      simpa only [w, Syn.shift, subst_grid, subst_count] using use'
    exact (use.impE rankLive).impE (by simpa only [Δ, w, w', c', Syn.shift, subst_count] using no)
  refine (sum_local f head tail hlo hhi).eqTrans ?_
  exact congrAp2 (sumF (offB f)) (add_monus' w L) (.eqRefl (pairT L x))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorGrouping
