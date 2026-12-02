import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnSelection
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.GaussianRationalPermutationProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum
import IPRADerivations.Foundations.RuntimePermutationInverseParity

/-!
# Transposition of the actual scalar determinant

Retained permutation ranks are paired with their inverse ranks. Inverting
a permutation preserves its sign, and the transposed factors give the
same finite product after reordering its columns by that permutation.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantTranspose

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianScalarDeterminant
  (scalarDet scalarSum scalar_leibniz factorBody factorData subst_factorData factor_body_at
    rawProduct signedTerm signedBody signed_body_at)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (signPoint)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalMetric (qnegative)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalPermutationSum (boundedRange inverseLaw mappedBody inst2_mappedBody)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse
  (inverse subst_inverse inverseRank digit_inverse_left rank_transport rank_involution)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums (reader reader_at)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)

local notation "wordDigit" => Foundations.RuntimePermutationWords.digit
local notation "wordBound" => Foundations.RuntimePermutationWords.horizon
local notation "wordBit" => Foundations.RuntimePermutationWords.permutationBit
local notation "retainedCount" => Foundations.RuntimePermutationWords.count

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem raw_product_transpose (A m w : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (wordBound m)) (hp : Γ ⊢[PRAAx] wordBit m w ≐ one) : Γ ⊢[PRAAx]
    rawProduct (transpose A m m) m w ≐ rawProduct A m (inverse m w) := by
  have factors : Γ ⊢[PRAAx] termsEqual factorBody (reader factorBody) m
      (factorData (transpose A m m) m w) (Foundations.RuntimePermutationSums.data m w (factorData A m (inverse m w))) := by
    refine .allI (.impI ?_)
    let A' := Syn.shift A
    let m' := Syn.shift m
    let w' := Syn.shift w
    let j : PTm (n + 1) := var 0
    let Δ := lt j m' :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
    have ws : Δ ⊢[PRAAx] lt w' (wordBound m') := by
      simpa only [Δ,j,m',w',Syn.shift,Foundations.RuntimePermutationWords.subst_horizon] using (Order.shift_lt hw).wk
    have ps : Δ ⊢[PRAAx] wordBit m' w' ≐ one := by
      simpa only [Δ,j,m',w',Fm.shift,Fm.subst_eq,Foundations.RuntimePermutationWords.subst_permutationBit,
        Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hp.shift.wk
    have hRow := Foundations.RuntimePermutationWords.digit_bound m' w' j hj
    have left := (factor_body_at (Γ := Δ) (transpose A' m' m') m' w' j).eqTrans
      (transpose_lookup A' m' m' (wordDigit m' w' j) j hRow hj)
    have right := (reader_at (Γ := Δ) factorBody m' w' (factorData A' m' (inverse m' w')) j).eqTrans
      ((factor_body_at A' m' (inverse m' w') (wordDigit m' w' j)).eqTrans
        (GaussianScalarColumnSelection.cell_congr (.eqRefl A') (digit_inverse_left m' w' j ws ps hj) (.eqRefl _)))
    simpa only [Δ,A',m',w',j,Syn.shift,subst_factorData,subst_transpose,subst_inverse,
      Foundations.RuntimePermutationSums.subst_data] using left.eqTrans right.eqSymm
  exact (GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ factors).eqTrans
    (GaussianRationalPermutationProduct.permutation_product factorBody m w (factorData A m (inverse m w)) hw hp)

private theorem inverse_sign (m w : PTm n) (hw : Γ ⊢[PRAAx] lt w (wordBound m))
    (hp : Γ ⊢[PRAAx] wordBit m w ≐ one) : Γ ⊢[PRAAx] signPoint m (inverse m w) ≐ signPoint m w := by
  ipra_congr (sel (var 0) (qnegative qone) qone : PTm 1) with
    [Foundations.RuntimePermutationInverseParity.inverse_parity m w hw hp] using [signPoint]

theorem signed_transpose (A m t : PTm n) (ht : Γ ⊢[PRAAx] lt t (retainedCount m)) : Γ ⊢[PRAAx]
    signedTerm (transpose A m m) m t ≐ signedTerm A m (inverseRank m t) := by
  let w := wordCode m t
  have hw : Γ ⊢[PRAAx] lt w (wordBound m) := Foundations.RuntimePermutationWords.retained_bound _ _ ht
  have hp : Γ ⊢[PRAAx] wordBit m w ≐ one :=
    (Foundations.RuntimePermutationWords.checker_reflection _ _).iffMpr (Foundations.RuntimePermutationWords.retained_valid _ _ ht)
  have code : Γ ⊢[PRAAx] inverse m w ≐ wordCode m (inverseRank m t) := (rank_transport m t ht).andE₂.eqSymm
  have sign := (inverse_sign m w hw hp).eqSymm.eqTrans (GaussianDeterminantSignTransport.sign_congr (.eqRefl _) code)
  have prod : Γ ⊢[PRAAx] rawProduct A m (inverse m w) ≐ rawProduct A m (wordCode m (inverseRank m t)) := by
    ipra_congr (rawProduct (var 0) (var 1) (var 2) : PTm 3) with [Prf.eqRefl A, Prf.eqRefl m, code]
  exact qmul_congr sign ((raw_product_transpose A m w hw hp).eqTrans prod)

private def inverseRankBody : PTm 2 := inverseRank (sndT (var 1)) (var 0)

private theorem rank_body_at (A m t : PTm n) : Γ ⊢[PRAAx]
    inst2 inverseRankBody t (pairT A m) ≐ inverseRank m t := by
  ipra_congr (inverseRank (var 0) (var 1) : PTm 2) with [snd_pair A m, Prf.eqRefl t] using [inverseRankBody,inst2]

private theorem rank_range (A m : PTm n) : Γ ⊢[PRAAx] boundedRange inverseRankBody (retainedCount m) (pairT A m) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (retainedCount (Syn.shift m)) :: Γ.map Fm.shift
  have ht : Δ ⊢[PRAAx] lt (var 0) (retainedCount (Syn.shift m)) := Prf.hyp0
  have e := lt_congr (rank_body_at (Syn.shift A) (Syn.shift m) (var 0)).eqSymm (.eqRefl _)
    (rank_transport _ _ ht).andE₁
  simpa only [Δ,Syn.shift,subst_pairT,Foundations.RuntimePermutationWords.subst_count] using e

private theorem rank_inverse (A m : PTm n) : Γ ⊢[PRAAx]
    inverseLaw inverseRankBody inverseRankBody (retainedCount m) (pairT A m) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (retainedCount (Syn.shift m)) :: Γ.map Fm.shift
  have ht : Δ ⊢[PRAAx] lt (var 0) (retainedCount (Syn.shift m)) := Prf.hyp0
  have e := (congrInst2 (Γ := Δ) inverseRankBody (rank_body_at (Syn.shift A) (Syn.shift m) (var 0)) (.eqRefl _)).eqTrans
    ((rank_body_at (Syn.shift A) (Syn.shift m) (inverseRank (Syn.shift m) (var 0))).eqTrans (rank_involution _ _ ht))
  simpa only [Δ,Syn.shift,subst_pairT,Foundations.RuntimePermutationWords.subst_count] using e

/-- The determinant of the actual transpose is the original scalar determinant. -/
theorem scalar_det_transpose (A m : PTm n) : Γ ⊢[PRAAx]
    scalarDet (transpose A m m) m ≐ scalarDet A m := by
  have terms : Γ ⊢[PRAAx] termsEqual signedBody (mappedBody signedBody inverseRankBody) (retainedCount m)
      (pairT (transpose A m m) m) (pairT A m) := by
    refine .allI (.impI ?_)
    let A' := Syn.shift A
    let m' := Syn.shift m
    let t : PTm (n + 1) := var 0
    let Δ := lt t (retainedCount m') :: Γ.map Fm.shift
    have ht : Δ ⊢[PRAAx] lt t (retainedCount m') := Prf.hyp0
    have r : Δ ⊢[PRAAx] inst2 (mappedBody signedBody inverseRankBody) t (pairT A' m') ≐
        signedTerm A' m' (inverseRank m' t) := by
      rw [inst2_mappedBody]
      exact (congrInst2 signedBody (rank_body_at A' m' t) (.eqRefl _)).eqTrans (signed_body_at _ _ _)
    have e := (signed_body_at (Γ := Δ) (transpose A' m' m') m' t).eqTrans
      ((signed_transpose A' m' t ht).eqTrans r.eqSymm)
    simpa only [Δ,A',m',t,Syn.shift,subst_pairT,subst_transpose,Foundations.RuntimePermutationWords.subst_count] using e
  exact (scalar_leibniz (transpose A m m) m).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans
      ((GaussianRationalPermutationSum.permutation_sum signedBody inverseRankBody inverseRankBody (retainedCount m)
        (pairT A m) (rank_range A m) (rank_range A m) (rank_inverse A m) (rank_inverse A m)).eqTrans
          (scalar_leibniz A m).eqSymm))

theorem scalar_det_transpose_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (scalarDet (transpose (var 0) (var 1) (var 1)) (var 1) ≐ scalarDet (var 0) (var 1)) :=
  closeUniv 2 (scalar_det_transpose _ _)

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantTranspose
