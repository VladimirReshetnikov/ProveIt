import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourAppendPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleResidueSampling
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.Polynomials.Coefficients.Operations.GaussianPolynomialCoefficientDifferences

/-! The computed contour's appended occurrence reverses just the principal pole residue. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalResidueSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length append_left)
open GaussianRationalHorner (qadd qmul qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_one)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalFiniteSum (sum_index_congr)
open RetainedContourAppendPoint (appendPoint append_point_length subst_appendPoint)
open RetainedRectangleResidueSampling (residueRow subst_residueRow residueFold foldBody foldData
  fold_body_at subst_foldData residue_fold_scale)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original mask and root kernel are unchanged on the initial occurrences. -/
theorem residue_fold_append (p y h J S X U R P : PTm n) :
    let Q := appendPoint R P
    Γ ⊢[PRAAx] residueFold p y h J S X U Q ≐
      qadd (residueFold p y h J S X U R) (residueRow p y h J S X U (entry Q (length R))) := by
  intro Q
  let d := foldData p y h J S X U Q
  let e := foldData p y h J S X U R
  let m := length R
  have prefixEq : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum foldBody m d ≐ GaussianRationalFiniteSum.sum foldBody m e := by
    refine GaussianRationalFiniteSum.sum_congr_bounded foldBody foldBody m d e (.allI (.impI ?_))
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (length (s R)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (length (s R)) := Prf.hyp0
    have old : Δ ⊢[PRAAx] entry (appendPoint (s R) (s P)) i ≐ entry (s R) i := append_left hi
    have row : Δ ⊢[PRAAx] residueRow (s p) (s y) (s h) (s J) (s S) (s X) (s U)
        (entry (appendPoint (s R) (s P)) i) ≐
          residueRow (s p) (s y) (s h) (s J) (s S) (s X) (s U) (entry (s R) i) := by
      ipra_congr (residueRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,old]
        using [subst_residueRow]
    have left := fold_body_at (Γ := Δ) (s p) (s y) (s h) (s J) (s S) (s X) (s U) (appendPoint (s R) (s P)) i
    have right := fold_body_at (Γ := Δ) (s p) (s y) (s h) (s J) (s S) (s X) (s U) (s R) i
    simpa only [s,i,d,e,Q,m,Δ,subst_length,subst_foldData,subst_appendPoint,Syn.shift] using left.eqTrans (row.eqTrans right.eqSymm)
  exact (sum_index_congr foldBody (append_point_length R P) (.eqRefl d)).eqTrans
    ((GaussianRationalFiniteSum.sum_succ foldBody m d).eqTrans (qadd_congr prefixEq (fold_body_at p y h J S X U Q m)))

private theorem double_product (A B : PTm n) : Γ ⊢[PRAAx]
    qmul (radiusPoint two one) (qmul A B) ≐ qadd (qmul A B) (qmul A B) := by
  let C := qmul A B
  have double : Γ ⊢[PRAAx] radiusPoint two one ≐ qadd (radiusPoint one one) (radiusPoint one one) :=
    (radius_congr (by ipra_ring) (.eqRefl one)).eqTrans (radius_add_same one one one (le_refl one)).eqSymm
  have single : Γ ⊢[PRAAx] qmul C (radiusPoint one one) ≐ C :=
    (qmul_congr (.eqRefl C) radius_one).eqTrans (qmul_one_right C (qmul_canonical A B))
  exact (qmul_commutative _ C).eqTrans ((qmul_congr (.eqRefl C) double).eqTrans
    ((qmul_add C _ _).eqTrans (qadd_congr single single)))

/-- On the original coarse mask, reversing the appended occurrence
subtracts its one residue, with the same winding sample on both terms. -/
theorem corrected_residue_split (p y h J S X U F R P turn : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) :
    let Q := appendPoint R P
    let C := residueRow p y h J S X U (entry Q (length R))
    let W := residueFold p y h J S X U R
    Γ ⊢[PRAAx] qsub (qmul (residueFold p y h J (F*S) (F*X) (F*U) Q) turn)
      (qmul (radiusPoint two one) (qmul C turn)) ≐ qmul (qsub W C) turn := by
  intro Q C W
  have sample : Γ ⊢[PRAAx] residueFold p y h J (F*S) (F*X) (F*U) Q ≐ qadd W C :=
    (residue_fold_scale p y h J S X U Q F hF).eqTrans (residue_fold_append p y h J S X U R P)
  have split : Γ ⊢[PRAAx] qmul (residueFold p y h J (F*S) (F*X) (F*U) Q) turn ≐
      qadd (qmul W turn) (qmul C turn) :=
    (qmul_congr sample (.eqRefl turn)).eqTrans ((qmul_commutative _ turn).eqTrans
      ((qmul_add turn W C).eqTrans (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _))))
  exact (qsub_congr split (double_product C turn)).eqTrans
    ((GaussianNameArithmetic.sum_difference_cancel_right (qmul W turn) (qmul C turn) (qmul C turn)).eqTrans
      ((qsub_congr (qmul_commutative W turn) (qmul_commutative C turn)).eqTrans
        ((GaussianPolynomialCoefficientDifferences.scalar_scaled_difference turn W C).eqTrans
          (qmul_commutative turn (qsub W C)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalResidueSplit
