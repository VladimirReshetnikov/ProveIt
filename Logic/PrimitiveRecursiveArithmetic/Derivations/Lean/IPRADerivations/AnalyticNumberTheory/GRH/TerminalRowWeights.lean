import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumOrder

/-!
# Weights of ordered terminal row choices

The terminal value-row test in the GRH translation report (Section
"Testing a terminal determinant over its field of definition") counts ordered
independent row choices by their product weights. At each prefix the total
extension weight must be at least the current weight times the lower bound
for the next choice. The results below sum this inequality over one level and
iterate it through a coded sequence of levels, in the object theory.

Weights are natural-number numerators in a common scaling. The local row
selection inequality and the passage from ordered choices to minors are
separate inputs to the determinant argument.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeights

open_ipra exports

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unscale (a b : PTm n) : Γ ⊢[PRAAx] one * a + zero * b ≐ a :=
  (congrAdd (one_mul a) (zero_mul b)).eqTrans (add_zero a)

/-- Sum the lower bound for each extension block over all parent prefixes. -/
theorem level_step (parent child : PTm 2) (parents width w x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift parents) ⟶
      le (Syn.shift w * inst2 parent (var 0) (Syn.shift x))
        (inst2 (BlockSum.blkB child) (var 0) (Syn.shift (pairT width y))))) :
    Γ ⊢[PRAAx] le (w * ap2 (sumF parent) parents x)
      (ap2 (sumF child) (parents * width) y) := by
  let block := BlockSum.blkB child
  let z := pairT width y
  have summed := sum_scaled_le_weighted_pair parent block block w one zero x z z parents
    (.allI (.impI (by
      rw [show Syn.shift (one : PTm n) = one by simp [Syn.shift],
        show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
      exact le_congr (.eqRefl _) (unscale _ _).eqSymm (.impE h.allOpen.wk Prf.hyp0))))
  exact le_congr (.eqRefl _) ((unscale _ _).eqTrans (BlockSum.block_sum child parents width y).eqSymm) summed

private theorem subst_row {m : ℕ} (body : PTm 2) (i x : PTm n) (σ : Fin n → PTm m) :
    Syn.subst σ (inst2 body i x) = inst2 body (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [inst2, Syn.subst_subst]
  congr 1
  funext j
  fin_cases j <;> simp

/-- The mass at the last level is at least the product of all the step bounds. -/
theorem product_le_last (mass bounds : PTm 2) (depth data : PTm n)
    (h0 : Γ ⊢[PRAAx] le one (inst2 mass zero data))
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift depth) ⟶
      le (inst2 mass (var 0) (Syn.shift data) * inst2 bounds (var 0) (Syn.shift data))
        (inst2 mass (succ (var 0)) (Syn.shift data)))) :
    Γ ⊢[PRAAx] le (ap2 (prodF bounds) depth data) (inst2 mass depth data) := by
  let P : Fm PTm (n + 1) := le (ap2 (prodF bounds) (var 0) (Syn.shift data))
    (inst2 mass (var 0) (Syn.shift data))
  have h : Γ ⊢[PRAAx] P.subst (Syn.inst depth) := by
    refine qfIndUpTo depth (le_QF _ _) ?_ ?_
    · simpa only [P, subst_le, subst_ap2, subst_row, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        using le_congr (prod_zero bounds data).eqSymm (.eqRefl _) h0
    · simp only [P, subst_le, subst_ap2, subst_row, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI (le_congr (prod_succ bounds _ _).eqSymm (.eqRefl _) ?_)
      exact le_trans (mul_le_mul_right _ Prf.hyp1) (.impE hs.allOpen.wk.wk Prf.hyp0)
  simpa only [P, subst_le, subst_ap2, subst_row, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h

/-- Read the weight of one prefix from its length, its radix code and the shared data. -/
def layerB (weight : PTm 3) : PTm 2 :=
  inst3 weight (fstT (var 1)) (var 0) (sndT (var 1))

/-- Sum the prefix weights at length `j` over all codes below `width^j`. -/
def massB (weight : PTm 3) : PTm 2 :=
  ap2 (sumF (layerB weight)) (pw (fstT (var 1)) (var 0)) (pairT (var 0) (sndT (var 1)))

theorem mass_at (weight : PTm 3) (j width data : PTm n) :
    Γ ⊢[PRAAx] inst2 (massB weight) j (pairT width data) ≐
      ap2 (sumF (layerB weight)) (pw width j) (pairT j data) := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT width data] (massB weight) ≐ _
  simp only [massB, pw, subst_ap2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 (sumF (layerB weight))
    (congrAp2 powF (.eqRefl _) (fst_pair _ _)) (congrPairT (.eqRefl _) (snd_pair _ _))

/-- Every prefix receives the required weight from the block of its one-row extensions. -/
def extensions (weight : PTm 3) (bounds : PTm 2) (j width data : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (pw width j)) ⟶
    le (Syn.shift (inst2 bounds j (pairT width data)) *
      inst2 (layerB weight) (var 0) (Syn.shift (pairT j data)))
      (inst2 (BlockSum.blkB (layerB weight)) (var 0)
        (Syn.shift (pairT width (pairT (succ j) data)))))

/-- Multiply the successive extension bounds to lower-bound the total ordered weight. -/
theorem ordered_weight_lower (weight : PTm 3) (bounds : PTm 2) (depth width data : PTm n)
    (h0 : Γ ⊢[PRAAx] le one (inst2 (layerB weight) zero (pairT zero data)))
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift depth) ⟶
      extensions weight bounds (var 0) (Syn.shift width) (Syn.shift data))) :
    Γ ⊢[PRAAx] le (ap2 (prodF bounds) depth (pairT width data))
      (inst2 (massB weight) depth (pairT width data)) := by
  refine product_le_last (massB weight) bounds depth (pairT width data) ?_ (.allI (.impI ?_))
  · have initial := (mass_at (Γ := Γ) weight zero width data).eqTrans
      (congrAp2 (sumF (layerB weight)) (pw_zero width) (.eqRefl _))
    have singleton := (sum_succ' (Γ := Γ) (layerB weight) zero (pairT zero data)).eqTrans
      ((congrAdd (sum_zero _ _) (.eqRefl _)).eqTrans (zero_add _))
    exact le_congr (.eqRefl _) (initial.eqTrans singleton).eqSymm h0
  · let j : PTm (n + 1) := var 0
    let b := Syn.shift width
    let x := Syn.shift data
    rw [shift_pairT]
    have localStep := Prf.impE hs.allOpen.wk Prf.hyp0
    have grouped := level_step (layerB weight) (layerB weight) (pw b j) b
      (inst2 bounds j (pairT b x)) (pairT j x) (pairT (succ j) x) localStep
    refine le_congr ((mul_comm _ _).eqTrans (congrMul (mass_at weight j b x).eqSymm (.eqRefl _))) ?_ grouped
    exact (congrAp2 (sumF (layerB weight)) (pw_succ b j).eqSymm (.eqRefl _)).eqTrans
      (mass_at weight (succ j) b x).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeights
