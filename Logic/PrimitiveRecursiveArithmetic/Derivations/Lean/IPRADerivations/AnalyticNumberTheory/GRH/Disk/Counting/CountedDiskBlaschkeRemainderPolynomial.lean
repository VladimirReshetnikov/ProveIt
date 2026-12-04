import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeFactorization
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct

/-! # The computed polynomial for the local Blaschke remainder -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeRemainderPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (append append_length append_left append_right length subst_length)
open GaussianRationalDeflation (singleton singleton_length singleton_entry subst_singleton)
open GaussianRationalHorner (evaluate horner hornerF horner_zero horner_succ qmul qadd qzero subst_evaluate)
open GaussianRationalMetric (qsub qnegative qnegative_canonical bounded)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_add qmul_congr
  qadd_congr qmul_zero_left qmul_zero_right)
open GaussianRationalReconstruction (singleton_evaluation)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalPolynomialProduct (product product_length product_evaluation subst_product)
open GaussianRationalConjugation (point)
open CountedDiskRationalBlaschke (denominator)
open CountedDiskBlaschkeFactorization
  (denominatorBody denominatorProduct denominator_at linearProduct factorized_value)
open CountedDiskRationalBlaschkeProduct (rootProduct)
open CountedDiskBlaschkeCount (rootRadii)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominatorCoefficients (a : PTm n) : PTm n :=
  append (singleton (qnegative (point a))) (singleton qone)

ipra_subst denominatorCoefficients

private theorem den_length (a : PTm n) : Γ ⊢[PRAAx] length (denominatorCoefficients a) ≐ two :=
  (append_length _ _).eqTrans ((congrAdd (singleton_length _) (singleton_length _)).eqTrans (by ipra_ring))

private theorem den_zero (a : PTm n) :
    Γ ⊢[PRAAx] entry (denominatorCoefficients a) zero ≐ qnegative (point a) :=
  (append_left (lt_congr (.eqRefl _) (singleton_length _).eqSymm (le_refl one))).eqTrans (singleton_entry _)

private theorem den_one (a : PTm n) :
    Γ ⊢[PRAAx] entry (denominatorCoefficients a) one ≐ qone := by
  have i : Γ ⊢[PRAAx] one ≐ length (singleton (qnegative (point a)))+zero :=
    ((congrAdd (singleton_length _) (.eqRefl zero)).eqTrans (add_zero one)).eqSymm
  have right := append_right (Γ := Γ) (a := singleton (qnegative (point a))) (b := singleton qone) (i := zero)
    (lt_congr (.eqRefl _) (singleton_length _).eqSymm (le_refl one))
  exact (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (.eqRefl _) i).eqTrans
    (right.eqTrans (singleton_entry _))

private theorem den_evaluation (a z : PTm n) :
    Γ ⊢[PRAAx] evaluate (denominatorCoefficients a) z ≐ denominator a z := by
  let C := denominatorCoefficients a
  let p := point a
  have first : Γ ⊢[PRAAx] horner C z one ≐ qnegative p :=
    (horner_succ C z zero).eqTrans
      ((qadd_congr ((qmul_congr (horner_zero C z) (.eqRefl _)).eqTrans (qmul_zero_left z))
        (den_zero a)).eqTrans (qzero_add _ (qnegative_canonical _)))
  have negP : Γ ⊢[PRAAx] qsub qzero p ≐ qnegative p :=
    qzero_add _ (qnegative_canonical _)
  have aMul : Γ ⊢[PRAAx] qmul (qnegative p) z ≐ qsub qzero (qmul p z) :=
    (qmul_commutative _ _).eqTrans
      ((qmul_congr (.eqRefl _) negP.eqSymm).eqTrans
        ((multiplication_difference z qzero p).eqSymm.eqTrans
          (GaussianRationalSyntheticDivision.qsub_congr (qmul_zero_right _)
            (qmul_commutative _ _))))
  have t : Γ ⊢[PRAAx] qadd (qmul (qnegative p) z) qone ≐ denominator a z :=
    (qadd_congr aMul (.eqRefl _)).eqTrans
      ((qadd_commutative _ _).eqTrans
        (qadd_congr (.eqRefl _) (qzero_add _ (qnegative_canonical _))))
  exact (congrAp3 hornerF (den_length a) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_succ C z one).eqTrans ((qadd_congr (qmul_congr first (.eqRefl _)) (den_one a)).eqTrans t))

def foldStep : PTm 3 := product (var 1) (denominatorCoefficients (entry (var 2) (var 0))) (var 0) one

def denominatorBuffer (R N : PTm n) : PTm n := ap2 (rec2 (singleton qone) foldStep) N R

ipra_subst denominatorBuffer

private theorem buffer_zero (R : PTm n) : Γ ⊢[PRAAx] denominatorBuffer R zero ≐ singleton qone := by
  simpa only [denominatorBuffer,subst_singleton,GaussianRationalSyntheticDivision.subst_qone]
    using rec2_zero (Γ := Γ) (singleton qone : PTm 1) foldStep R

private theorem buffer_succ (R N : PTm n) :
    Γ ⊢[PRAAx] denominatorBuffer R (succ N) ≐
      product (denominatorBuffer R N) (denominatorCoefficients (entry R N)) N one := by
  simpa only [denominatorBuffer,foldStep,subst_product,subst_denominatorCoefficients,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,
    one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    using rec2_succ (Γ := Γ) (singleton qone : PTm 1) foldStep N R

private def foldLaw (R N z : PTm n) : Fm PTm n :=
  length (denominatorBuffer R N) ≐ succ N ⋏ evaluate (denominatorBuffer R N) z ≐ denominatorProduct R N z

ipra_subst foldLaw

private theorem fold_zero (R z : PTm n) : Γ ⊢[PRAAx] foldLaw R zero z :=
  .andI ((congrFst (buffer_zero R)).eqTrans (singleton_length _))
    ((GaussianRationalReconstruction.evaluate_congr (buffer_zero R) (.eqRefl _)).eqTrans
      ((singleton_evaluation z).eqTrans (GaussianRationalFiniteProduct.product_zero _ _).eqSymm))

private theorem fold_succ (R N z : PTm n) (ih : Γ ⊢[PRAAx] foldLaw R N z) :
    Γ ⊢[PRAAx] foldLaw R (succ N) z := by
  have em := product_evaluation _ _ N one z ih.andE₁ (den_length (entry R N))
  have eval := (GaussianRationalReconstruction.evaluate_congr (buffer_succ R N) (.eqRefl z)).eqTrans
    (em.eqTrans (qmul_congr ih.andE₂ (den_evaluation (entry R N) z)))
  have step := GaussianRationalFiniteProduct.product_succ (Γ := Γ) denominatorBody N (pairT R z)
  exact .andI ((congrFst (buffer_succ R N)).eqTrans
    ((product_length _ _ N one).eqTrans (by ipra_ring)))
    (eval.eqTrans (step.eqTrans (qmul_congr (.eqRefl _) (denominator_at R z N))).eqSymm)

/-- The actual coefficient buffer multiplies the N affine denominators
and its Horner evaluation agrees with the original scalar factor fold. -/
theorem denominator_buffer (R N z : PTm n) :
    Γ ⊢[PRAAx] length (denominatorBuffer R N) ≐ succ N ⋏
      evaluate (denominatorBuffer R N) z ≐ denominatorProduct R N z := by
  have all : Γ ⊢[PRAAx] .all (foldLaw (Syn.shift R) (var 0) (Syn.shift z)) := by
    ipra_qfind (⟨trivial, trivial⟩) [subst_foldLaw]
    · exact fold_zero R z
    · exact fold_succ _ _ _ Prf.hyp0
  change Γ ⊢[PRAAx] foldLaw R N z
  simpa only [subst_foldLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

def remainderBuffer (C R d N : PTm n) : PTm n := product C (denominatorBuffer R N) d N

ipra_subst remainderBuffer

/-- The polynomial remainder, obtained from the unselected polynomial
by finite convolution, is the one in the exact Blaschke factorization. -/
theorem remainder_factorization (C R d N f z : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hr : Γ ⊢[PRAAx] rootRadii R N)
    (hf : Γ ⊢[PRAAx] f ≐ qmul (evaluate C z) (linearProduct R N z)) :
    Γ ⊢[PRAAx] f ≐ qmul (evaluate (remainderBuffer C R d N) z) (rootProduct R N z) := by
  have rows := denominator_buffer (Γ := Γ) R N z
  have e : Γ ⊢[PRAAx] evaluate (remainderBuffer C R d N) z ≐
      qmul (evaluate C z) (denominatorProduct R N z) :=
    (product_evaluation _ _ d N z hc rows.andE₁).eqTrans (qmul_congr (.eqRefl _) rows.andE₂)
  exact (factorized_value R N z f (evaluate C z) hz hr hf).eqTrans (qmul_congr e.eqSymm (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeRemainderPolynomial
