import IPRADerivations.Foundations.RuntimePermutationSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.GaussianRationalAdjacentProduct

/-!
# Actual Gaussian finite products reindexed by permutation words

Adjacent swaps preserve the finite product of the actual digit reader.
The checked numerical sorting trajectory reaches the identity
permutation and supplies the complete reindexing.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianRationalPermutationProduct

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (horizon permutationBit)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums (data subst_data reader reader_at)
open GaussianRationalFiniteProduct (qprod product_congr_bounded product_index_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def product (f : PTm 2) (m w x : PTm n) : PTm n := qprod (reader f) m (data m w x)
ipra_subst product

theorem product_congr (f : PTm 2) {m m' w w' x x' : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ m') (hw : Γ ⊢[PRAAx] w ≐ w') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] product f m w x ≐ product f m' w' x' :=
  product_index_congr (reader f) hm (congrPairT (congrPairT hw hm) hx)

private theorem adjacent_product (f : PTm 2) (m w j x : PTm n) (hj : Γ ⊢[PRAAx] lt (succ j) m) : Γ ⊢[PRAAx]
    product f m (Foundations.RuntimeAdjacentPermutationSwap.swapWord m w j) x ≐ product f m w x := by
  refine (product_congr_bounded (reader f) (Foundations.RuntimeAdjacentPermutationSwap.sumSwapBody (reader f)) m
    (data m (Foundations.RuntimeAdjacentPermutationSwap.swapWord m w j) x) (pairT j (data m w x)) ?_).eqTrans
      (GaussianRationalAdjacentProduct.adjacent_product _ _ _ _ hj)
  have hjs : Γ.map Fm.shift ⊢[PRAAx] lt (succ (Syn.shift j)) (Syn.shift m) := by
    simpa only [Fm.shift,subst_lt,ConciseIPRA.PTm.subst_succ,Syn.shift] using hj.shift
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have low := reader_at (Γ := Δ) f (Syn.shift m)
    (Foundations.RuntimeAdjacentPermutationSwap.swapWord (Syn.shift m) (Syn.shift w) (Syn.shift j)) (Syn.shift x) (var 0)
  have swapped := congrInst2 (Γ := Δ) f
    (Foundations.RuntimeAdjacentPermutationSwap.swapped_digit (Syn.shift m) (Syn.shift w) (Syn.shift j) (var 0) hjs.wk Prf.hyp0) (.eqRefl (Syn.shift x))
  have upper := (Foundations.RuntimeAdjacentPermutationSwap.sum_swap_body_at (Γ := Δ) (reader f) (Syn.shift j) (var 0)
    (data (Syn.shift m) (Syn.shift w) (Syn.shift x))).eqTrans
      (reader_at _ _ _ _ (Foundations.RuntimeAdjacentPermutationSwap.tau (Syn.shift j) (var 0)))
  simpa only [Δ,Syn.shift,subst_data,subst_pairT,Foundations.RuntimeAdjacentPermutationSwap.subst_swapWord] using
    low.eqTrans (swapped.eqTrans upper.eqSymm)

private theorem step_product (f : PTm 2) (m w x : PTm n) : Γ ⊢[PRAAx]
    product f m (Foundations.RuntimeWordSorting.sortStep m w) x ≐ product f m w x := by
  refine .orE (Foundations.RuntimeWordSorting.active_cases m w) ?_ ?_
  · exact product_congr f (.eqRefl _) (Foundations.RuntimeWordSorting.step_inactive _ _
      (Foundations.RuntimeWordSorting.inactive_of_active_zero _ _ Prf.hyp0)) (.eqRefl _)
  · exact (product_congr f (.eqRefl _) (Foundations.RuntimeWordSorting.step_active _ _ Prf.hyp0) (.eqRefl _)).eqTrans
      (adjacent_product _ _ _ _ _ (.andE₁ (Foundations.RuntimeWordSorting.descent_found _ _ Prf.hyp0)))

/-- One new observable equation along the SAME already constructed trace.
No range/checker guard or incoming trace invariant is assumed here. -/
private theorem sorting_product (f : PTm 2) (m w x t : PTm n) : Γ ⊢[PRAAx]
    product f m (Foundations.RuntimeWordSorting.state m w t) x ≐ product f m w x := by
  have all : Γ ⊢[PRAAx] .all (product f (Syn.shift m)
      (Foundations.RuntimeWordSorting.state (Syn.shift m) (Syn.shift w) (var 0)) (Syn.shift x) ≐
        product f (Syn.shift m) (Syn.shift w) (Syn.shift x)) := by
    ipra_qfind (trivial) [subst_product, Foundations.RuntimeWordSorting.subst_state]
    · exact product_congr f (.eqRefl _) (Foundations.RuntimeWordSorting.state_zero _ _) (.eqRefl _)
    · exact (product_congr f (.eqRefl _) (Foundations.RuntimeWordSorting.state_succ _ _ _) (.eqRefl _)).eqTrans
        ((step_product _ _ _ _).eqTrans Prf.hyp0)
  ipra_simpa_inst [Fm.subst_eq,subst_product,Foundations.RuntimeWordSorting.subst_state] using all.allE t
private theorem identity_product (f : PTm 2) (m x : PTm n) : Γ ⊢[PRAAx]
    product f m (Foundations.RuntimeWordSorting.identityCode m) x ≐ qprod f m x := by
  apply product_congr_bounded
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have low := reader_at (Γ := Δ) f (Syn.shift m) (Foundations.RuntimeWordSorting.identityCode (Syn.shift m)) (Syn.shift x) (var 0)
  have identity := congrInst2 (Γ := Δ) f (Foundations.RuntimeWordSorting.identity_code_digit (Syn.shift m) (var 0) Prf.hyp0) (.eqRefl (Syn.shift x))
  simpa only [Δ,Syn.shift,subst_data,Foundations.RuntimeWordSorting.subst_identityCode] using low.eqTrans identity
theorem permutation_product (f : PTm 2) (m w x : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) : Γ ⊢[PRAAx] product f m w x ≐ qprod f m x :=
  (sorting_product f m w x (Foundations.RuntimeWordSorting.fuel m)).eqSymm.eqTrans
    ((product_congr f (.eqRefl _) (Foundations.RuntimeWordSorting.permutation_final_identity _ _ hw hp) (.eqRefl _)).eqTrans
      (identity_product f m x))

end LeanProofs.IPRA.Analysis.GaussianRationalPermutationProduct
