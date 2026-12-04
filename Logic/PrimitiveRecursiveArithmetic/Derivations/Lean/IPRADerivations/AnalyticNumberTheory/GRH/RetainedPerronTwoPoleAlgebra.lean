import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticDivision
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalInverseQuadraticAlgebra
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-! Exact synthetic reduction of a scalar Perron numerator at the two
rational poles of `1/(z*(z+1))`. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronTwoPoleAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul qzero canonical evaluate horner_canonical qadd_canonical
  qmul_canonical positive_product)
open GaussianRationalMetric (qsub qsub_canonical qnegative qnegative_canonical)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianRationalSyntheticDivision (quotient quotient_length division_evaluation qone qone_canonical
  qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRationalLowerBounds (lower product_lower reciprocal_identity_of_lower)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qadd_commutative qmul_associative qmul_one_right)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalInverseQuadraticAlgebra (cancel_nested_product)
open GaussianInverseBinomialRows (negative_product negative_congr)
open GaussianRationalReconstruction (qsub_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Synthetic quotient after removing both prescribed poles. Its length
is the input length minus two. -/
def regularBuffer (C d : PTm n) : PTm n :=
  quotient (quotient C qzero (succ d)) (qnegative qone) d

theorem regular_buffer_length (C d : PTm n) : Γ ⊢[PRAAx] length (regularBuffer C d) ≐ d :=
  quotient_length _ _ _

private theorem same_inverse (a u v : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (iu : Γ ⊢[PRAAx] qmul a u ≐ qone) (iv : Γ ⊢[PRAAx] qmul a v ≐ qone) :
    Γ ⊢[PRAAx] u ≐ v :=
  (qmul_one_right u hu).eqSymm.eqTrans ((qmul_congr (.eqRefl _) iv.eqSymm).eqTrans
    (cancel_nested_product u a v hv ((qmul_commutative _ _).eqTrans iu)))

private theorem negative_unit (e : PTm n) (hc : Γ ⊢[PRAAx] canonical e) :
    Γ ⊢[PRAAx] qmul (qnegative qone) e ≐ qnegative e :=
  (negative_product qone e).eqSymm.eqTrans
    (negative_congr ((qmul_commutative qone e).eqTrans (qmul_one_right e hc)))

private theorem second_remainder (C d : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ (succ d)) :
    Γ ⊢[PRAAx] evaluate (quotient C qzero (succ d)) (qnegative qone) ≐
      qsub (evaluate C qzero) (evaluate C (qnegative qone)) := by
  let m : PTm n := qnegative qone
  let a := evaluate C qzero
  let b := evaluate C m
  let e := evaluate (quotient C qzero (succ d)) m
  have hc : Γ ⊢[PRAAx] canonical e := horner_canonical _ _ _
  have b₀ : Γ ⊢[PRAAx] b ≐ qadd (qnegative e) a :=
    (division_evaluation C qzero m (succ d) hC).eqTrans (qadd_congr
      ((qmul_congr (qsub_zero_right m (qnegative_canonical qone)) (.eqRefl e)).eqTrans
        (negative_unit e hc)) (.eqRefl a))
  have eq : Γ ⊢[PRAAx] qadd b e ≐ a :=
    (qadd_congr (b₀.eqTrans (qadd_commutative _ _)) (.eqRefl e)).eqTrans
      ((qadd_associative a (qnegative e) e).eqTrans
        ((qadd_congr (.eqRefl a) ((qadd_commutative _ _).eqTrans (GaussianCoefficientNormOrder.qsub_self e))).eqTrans
          ((qadd_commutative _ _).eqTrans (GaussianRationalSyntheticDivision.qzero_add a (horner_canonical _ _ _)))))
  exact ((qsub_congr eq.eqSymm (.eqRefl b)).eqTrans (qadd_sub_cancel b e hc)).eqSymm

/-- Two synthetic divisions with the actual rational evaluation codes at
0 and -1. The leading residue difference is determined by the numerator. -/
theorem two_pole_numerator (C d z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ (succ d))
    (hz : Γ ⊢[PRAAx] canonical z) :
    let a := evaluate C qzero
    let b := evaluate C (qnegative qone)
    let c := evaluate (regularBuffer C d) z
    let w := qadd z qone
    Γ ⊢[PRAAx] evaluate C z ≐ qadd (qmul z (qadd (qmul w c) (qsub a b))) a := by
  let m : PTm n := qnegative qone
  let Q := quotient C qzero (succ d)
  let w := qadd z qone
  have ew : Γ ⊢[PRAAx] qsub z m ≐ w := qadd_congr (.eqRefl z)
    (GaussianDeterminantSignTransport.negative_involution qone qone_canonical)
  have eq := (division_evaluation Q m z d (quotient_length C qzero (succ d))).eqTrans
    (qadd_congr (qmul_congr ew (.eqRefl _)) (second_remainder C d hC))
  exact (division_evaluation C qzero z (succ d) hC).eqTrans
    (qadd_congr (qmul_congr (qsub_zero_right z hz) eq) (.eqRefl _))

private theorem reciprocal_difference (z : PTm n)
    (hz : Γ ⊢[PRAAx] canonical z)
    (iz : Γ ⊢[PRAAx] qmul z (reciprocal z) ≐ qone)
    (iw : Γ ⊢[PRAAx] qmul (qadd z qone) (reciprocal (qadd z qone)) ≐ qone)
    (ip : Γ ⊢[PRAAx] qmul (qmul z (qadd z qone)) (reciprocal (qmul z (qadd z qone))) ≐ qone) :
    Γ ⊢[PRAAx] reciprocal (qmul z (qadd z qone)) ≐ qsub (reciprocal z) (reciprocal (qadd z qone)) := by
  let w := qadd z qone
  let p := qmul z w
  let r := reciprocal p
  let u := reciprocal z
  let v := reciprocal w
  have ca : Γ ⊢[PRAAx] qmul p u ≐ w := (qmul_commutative p u).eqTrans
    (cancel_nested_product u z w (qadd_canonical _ _) ((qmul_commutative u z).eqTrans iz))
  have cb : Γ ⊢[PRAAx] qmul p v ≐ z := (qmul_commutative p v).eqTrans
    ((qmul_congr (.eqRefl v) (qmul_commutative z w)).eqTrans
      (cancel_nested_product v w z hz ((qmul_commutative v w).eqTrans iw)))
  have iuv := (multiplication_difference p u v).eqSymm.eqTrans
    ((qsub_congr ca cb).eqTrans (qadd_sub_cancel z qone qone_canonical))
  exact same_inverse p r (qsub u v) (reciprocal_canonical _) (qsub_canonical _ _) ip iuv

/-- The exact Perron quotient is a polynomial plus simple-pole terms
with residues P(0) and -P(-1) at the two original denominator zeros. -/
theorem two_pole_quotient (C d z A B E F : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (succ d)) (hz : Γ ⊢[PRAAx] canonical z)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (lx : Γ ⊢[PRAAx] lower z A B) (ly : Γ ⊢[PRAAx] lower (qadd z qone) E F) :
    let w := qadd z qone
    let a := evaluate C qzero
    let b := evaluate C (qnegative qone)
    Γ ⊢[PRAAx] qmul (evaluate C z) (reciprocal (qmul z w)) ≐
      qadd (evaluate (regularBuffer C d) z) (qsub (qmul a (reciprocal z)) (qmul b (reciprocal w))) := by
  let w := qadd z qone
  let a := evaluate C qzero
  let b := evaluate C (qnegative qone)
  let c := evaluate (regularBuffer C d) z
  let k := qsub a b
  let r := reciprocal (qmul z w)
  let u := reciprocal z
  let v := reciprocal w
  have iZ := reciprocal_identity_of_lower z A B hA hB lx
  have iW := reciprocal_identity_of_lower w E F hE hF ly
  have iP := reciprocal_identity_of_lower (qmul z w) (A*E) (B*F)
    (positive_product _ _ hA hE) (positive_product _ _ hB hF)
    (product_lower z w A B E F hB hF lx ly)
  have factored : Γ ⊢[PRAAx] qmul w (qmul r z) ≐ qone :=
    (qmul_commutative _ _).eqTrans ((qmul_associative r z w).eqTrans ((qmul_commutative _ _).eqTrans iP))
  have rZ : Γ ⊢[PRAAx] qmul r z ≐ v :=
    same_inverse w _ _ (qmul_canonical _ _) (reciprocal_canonical _) factored iW
  have strip : Γ ⊢[PRAAx] qmul r (qmul z (qadd (qmul w c) k)) ≐ qadd c (qmul v k) :=
    (qmul_associative r z _).eqSymm.eqTrans ((qmul_congr rZ (.eqRefl _)).eqTrans
      ((qmul_add v (qmul w c) k).eqTrans (qadd_congr
        (cancel_nested_product v w c (horner_canonical _ _ _) ((qmul_commutative v w).eqTrans iW)) (.eqRefl _))))
  have rightTerm : Γ ⊢[PRAAx] qmul v k ≐ qsub (qmul a v) (qmul b v) :=
    (multiplication_difference v a b).eqSymm.eqTrans (qsub_congr (qmul_commutative _ _) (qmul_commutative _ _))
  have leftTerm : Γ ⊢[PRAAx] qmul r a ≐ qsub (qmul a u) (qmul a v) :=
    (qmul_commutative r a).eqTrans ((qmul_congr (.eqRefl a) (reciprocal_difference z hz iZ iW iP)).eqTrans
      (multiplication_difference a u v).eqSymm)
  have collapse : Γ ⊢[PRAAx] qadd (qmul v k) (qmul r a) ≐ qsub (qmul a u) (qmul b v) :=
    (qadd_commutative _ _).eqTrans ((qadd_congr leftTerm rightTerm).eqTrans
      (GaussianReconstructionRoots.difference_chain (qmul a u) (qmul a v) (qmul b v)))
  exact (qmul_commutative _ _).eqTrans ((qmul_congr (.eqRefl r) (two_pole_numerator C d z hC hz)).eqTrans
    ((qmul_add r _ a).eqTrans ((qadd_congr strip (.eqRefl _)).eqTrans
      ((qadd_associative c (qmul v k) (qmul r a)).eqTrans (qadd_congr (.eqRefl c) collapse)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronTwoPoleAlgebra
