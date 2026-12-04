import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative

/-!
# Reindexing a finite Gaussian sum over positive multiples

With indices starting at zero, the positive multiples in a prefix
of length d*L occupy the last row of each block of size d. Read those
exact rows using Euclidean division and the existing block fold.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalMultiples

open_ipra
open GaussianRationalHorner (qzero qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFiniteSum (sum sum_index_congr sum_congr_bounded termsEqual)
open GaussianRationalBlockSums (blockBody blockTotal sum_blocks block_body_at maskBody mask_zero mask_kept)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multipleBit : PTm 2 := eqb (rem (succ (var 0)) (var 1)) zero

def multipleBody (f : PTm 2) : PTm 2 := maskBody multipleBit f

/-- The zero on the left makes this row canonical even when the supplied
body has a noncanonical numerical code. -/
def strideBody (f : PTm 2) : PTm 2 :=
  qadd qzero (inst2 f (pred (fstT (var 1)*succ (var 0))) (sndT (var 1)))

theorem bit_at (i d : PTm n) :
    inst2 multipleBit i d = eqb (rem (succ i) d) zero := by
  simp [multipleBit,inst2,subst_eqb,rem,subst_ap2]

theorem stride_at (f : PTm 2) (d j x : PTm n) : Γ ⊢[PRAAx]
    inst2 (strideBody f) j (pairT d x) ≐ qadd qzero (inst2 f (pred (d*succ j)) x) := by
  have h : inst2 (strideBody f) j (pairT d x) =
      qadd qzero (inst2 f (pred (fstT (pairT d x)*succ j)) (sndT (pairT d x))) := by
    simp only [strideBody,inst2,GaussianRationalHorner.subst_qadd,GaussianRationalHorner.subst_qzero,
      Syn.subst_subst]
    congr 2
    funext v
    fin_cases v <;> simp
  rw [h]
  exact qadd_congr (.eqRefl _) (congrInst2 f (congrPred (congrMul (fst_pair _ _) (.eqRefl _))) (snd_pair _ _))

private theorem remainder_before_last (d j i : PTm n)
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hi : Γ ⊢[PRAAx] lt i (pred d)) :
    Γ ⊢[PRAAx] rem (succ (d*j+i)) d ≐ succ i := by
  have hb : Γ ⊢[PRAAx] lt (succ i) d := lt_of_le_of_lt (show Γ ⊢[PRAAx] le (succ i) (pred d) from hi)
    (show Γ ⊢[PRAAx] le (succ (pred d)) d from le_congr (.eqRefl _) hd.eqSymm (le_refl _))
  exact (div_mod_unique_at hd (by ipra_ring : Γ ⊢[PRAAx] succ (d*j+i) ≐ d*j+succ i) hb).andE₂

theorem last_index (d j : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] d*j+pred d ≐ pred (d*succ j) := by
  have e := ((add_succ (d*j) (pred d)).eqSymm.eqTrans (congrAdd (.eqRefl _) hd.eqSymm)).eqTrans
    (mul_succ d j).eqSymm
  exact (pred_succ (d*j+pred d)).eqSymm.eqTrans (congrPred e)

theorem successor_stride (d j : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] succ (pred (d*succ j)) ≐ d*succ j :=
  (Common.pos_of_one_le (GaussianRationalHorner.positive_product d (succ j)
    (Common.one_le_of_pos hd) (Common.one_le_succ j))).eqSymm

private theorem leading_zero (f : PTm 2) (d j x i : PTm n)
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hi : Γ ⊢[PRAAx] lt i (pred d)) :
    Γ ⊢[PRAAx] inst2 (offB (multipleBody f)) i (pairT (d*j) (pairT d x)) ≐ qzero := by
  have hrem := remainder_before_last d j i hd hi
  have nzero : Γ ⊢[PRAAx] neg (rem (succ (d*j+i)) d ≐ zero) :=
    .impI (succ_ne_zero' _ (hrem.wk.eqSymm.eqTrans Prf.hyp0))
  have hbit : Γ ⊢[PRAAx] inst2 multipleBit (d*j+i) d ≐ zero := by rw [bit_at]; exact eqb_of_ne nzero
  exact (offset_at (multipleBody f) (d*j) i (pairT d x)).eqTrans
    (mask_zero multipleBit f d x (d*j+i) hbit)

private theorem leading_sum_zero (f : PTm 2) (d j x : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] sum (offB (multipleBody f)) (pred d) (pairT (d*j) (pairT d x)) ≐ qzero := by
  apply sum_zero_of_terms
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (pred (sh d)) :: Γ.map Fm.shift
  have hds : Δ ⊢[PRAAx] sh d ≐ succ (pred (sh d)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hd.shift.wk
  simpa only [Δ,sh,i,Syn.shift,subst_pairT,PTm.subst_mul,PTm.subst_pred] using
    leading_zero f (sh d) (sh j) (sh x) i hds (Prf.hyp0 : Δ ⊢[PRAAx] lt i (pred (sh d)))

private theorem block_at (f : PTm 2) (d j x : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] inst2 (blockBody (multipleBody f)) j (pairT d (pairT d x)) ≐
      inst2 (strideBody f) j (pairT d x) := by
  let B := offB (multipleBody f)
  let X := pairT (d*j) (pairT d x)
  have el := last_index d j hd
  have ex := (congrSucc el).eqTrans (successor_stride d j hd)
  have hz := (div_mod_unique_at hd (ex.eqTrans (add_zero _).eqSymm)
    (Order.zero_lt_of_eq_succ hd)).andE₂
  have bit : Γ ⊢[PRAAx] inst2 multipleBit (d*j+pred d) d ≐ one := by rw [bit_at]; exact eqb_of_eq hz
  have nzero : Γ ⊢[PRAAx] neg (inst2 multipleBit (d*j+pred d) d ≐ zero) :=
    .impI (succ_ne_zero' _ (bit.wk.eqSymm.eqTrans Prf.hyp0))
  have last := (offset_at (multipleBody f) (d*j) (pred d) (pairT d x)).eqTrans
    ((mask_kept multipleBit f d x (d*j+pred d) nzero).eqTrans (congrInst2 f el (.eqRefl _)))
  exact (block_body_at (multipleBody f) d j (pairT d x)).eqTrans
    ((sum_index_congr B hd (.eqRefl X)).eqTrans
      ((GaussianRationalFiniteSum.sum_succ B (pred d) X).eqTrans
        ((qadd_congr (leading_sum_zero f d j x hd) last).eqTrans (stride_at f d j x).eqSymm)))

/-- On the exact aligned prefix, the masked sum equals the positive
multiples reindexed from one to the number of whole blocks. -/
theorem sum_multiples (f : PTm 2) (d L x : PTm n) (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] sum (multipleBody f) (d*L) (pairT d x) ≐ sum (strideBody f) L (pairT d x) := by
  refine (sum_blocks (multipleBody f) d L (pairT d x)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded (blockBody (multipleBody f)) (strideBody f) L (pairT d (pairT d x))
    (pairT d x) (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh L) :: Γ.map Fm.shift
  have hds : Δ ⊢[PRAAx] sh d ≐ succ (pred (sh d)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hd.shift.wk
  simpa only [Δ,sh,i,Syn.shift,subst_pairT] using block_at f (sh d) i (sh x) hds

end LeanProofs.IPRA.Analysis.GaussianRationalMultiples
