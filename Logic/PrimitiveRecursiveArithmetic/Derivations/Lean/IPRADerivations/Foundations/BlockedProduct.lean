import IPRADerivations.Core.ProdLemmas

/-!
# Products over consecutive equal-width blocks

The flat interval of length rows times width splits into its consecutive
blocks. The block factors use the same original indices and require no
positivity condition on the width.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BlockedProduct

open_ipra
open LeanProofs.ConciseIPRA.PTm (zero succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At row i the factor is the product over the width many following
indices starting at i times width. -/
def blockBody (F : PTm 2) : PTm 2 :=
  let W := fstT (var 1)
  ap2 (prodF (offB F)) W (pairT (var 0*W) (sndT (var 1)))

theorem block_body_at (F : PTm 2) (i W x : PTm n) :
    Γ ⊢[PRAAx] inst2 (blockBody F) i (pairT W x) ≐
      ap2 (prodF (offB F)) W (pairT (i*W) x) := by
  simp only [inst2, blockBody, subst_ap2, subst_pairT, subst_fstT, subst_sndT, PTm.subst_mul,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 _ (fst_pair W x)
    (Common.congrPairT (congrMul (.eqRefl i) (fst_pair W x)) (snd_pair W x))

private theorem flat_zero (F : PTm 2) (W x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF F) (zero*W) x ≐ ap2 (prodF (blockBody F)) zero (pairT W x) :=
  (congrAp2 _ (zero_mul W) (.eqRefl x)).eqTrans ((prod_zero F x).eqTrans (prod_zero _ _).eqSymm)

private theorem flat_step (F : PTm 2) (P W x : PTm n)
    (ih : Γ ⊢[PRAAx] ap2 (prodF F) (P*W) x ≐ ap2 (prodF (blockBody F)) P (pairT W x)) :
    Γ ⊢[PRAAx] ap2 (prodF F) (succ P*W) x ≐ ap2 (prodF (blockBody F)) (succ P) (pairT W x) := by
  have step : Γ ⊢[PRAAx] succ P*W ≐ P*W+W := by ipra_ring
  exact (congrAp2 _ step (.eqRefl x)).eqTrans
    ((prod_split_at F (P*W) W x).eqTrans
      ((congrMul ih (block_body_at F P W x).eqSymm).eqTrans (prod_succ _ _ _).eqSymm))

/-- Flattening the rectangular index preserves the whole natural product. -/
theorem flat_product_eq_blocks (F : PTm 2) (P W x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF F) (P*W) x ≐ ap2 (prodF (blockBody F)) P (pairT W x) := by
  let I : Fm PTm (n+1) :=
    ap2 (prodF F) (var 0*Syn.shift W) (Syn.shift x) ≐
      ap2 (prodF (blockBody F)) (var 0) (pairT (Syn.shift W) (Syn.shift x))
  suffices h : Γ ⊢[PRAAx] I.subst (Syn.inst P) by
    simpa only [I, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_mul, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h
  refine qfIndUpTo P (P := I) trivial ?_ ?_
  · simpa only [I, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_mul, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using flat_zero F W x
  · simp only [I, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_mul, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    exact .impI (flat_step F _ _ _ Prf.hyp1)

end LeanProofs.IPRA.Foundations.BlockedProduct
