import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalLinearDerivative
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm

/-! # Logarithmic derivative of the actual finite rational root product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalRootLogDerivative

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical qzero qmul qadd horner_canonical)
open GaussianRationalHornerDerivative (evaluate prefixF)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalReciprocal (reciprocal subst_reciprocal reciprocal_identity normNumerator)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr qmul_zero_left qmul_zero_right)
open GaussianRationalReconstruction (reconstruct factors factors_succ reconstruction_evaluation reconstruct_succ
  reconstruct_canonical product)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The summand reads the root at the literal occurrence index. -/
def rootBody : PTm 2 :=
  reciprocal (qsub (sndT (var 1)) (entry (fstT (var 1)) (var 0)))

def rootSum (R N z : PTm n) : PTm n := GaussianRationalFiniteSum.sum rootBody N (pairT R z)

private def reversePrefix (R N z k : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum (reverseBody rootBody) k (pairT N (pairT R z))

ipra_subst rootSum
ipra_subst reversePrefix

theorem term_at (R z i : PTm n) : Γ ⊢[PRAAx]
    inst2 rootBody i (pairT R z) ≐ reciprocal (qsub z (entry R i)) := by
  simp only [rootBody,inst2,subst_reciprocal,subst_qsub,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (reciprocal (qsub (var 0) (entry (var 1) (var 2))) : PTm 3)
    with [snd_pair _ _,fst_pair _ _,.eqRefl i]

theorem derivative_congr {A B z w : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B) (hz : Γ ⊢[PRAAx] z ≐ w) :
    Γ ⊢[PRAAx] evaluate A z ≐ evaluate B w :=
  congrAp3 prefixF (congrFst h) h hz

/-- Positivity of the actual norm numerator excludes the literal zero code. -/
theorem nonzero_of_norm_positive (z : PTm n) (hz : Γ ⊢[PRAAx] le one (normNumerator z)) :
    Γ ⊢[PRAAx] neg (z ≐ qzero) := by
  refine .impI ?_
  have hn := GaussianRationalL1.raw_den_positive (Γ := (z ≐ qzero) :: Γ) (qzero : PTm n)
  have zeroNorm : (z ≐ qzero) :: Γ ⊢[PRAAx] normNumerator (qzero : PTm n) ≐ zero :=
    GaussianRationalMetric.bounded_zero_norm _ _ _ one hn (le_refl one) (GaussianRationalL1.raw_represents _)
      (GaussianMonicResidualRadius.zero_bounded zero one (le_refl _))
  have bad := le_congr (.eqRefl one) ((GaussianRationalProductWitness.normNumerator_congr Prf.hyp0).eqTrans zeroNorm) hz.wk
  exact succ_ne_zero' _ ((monus_zero one).eqSymm.eqTrans bad)

private theorem parts_nonzero (a b : PTm n) (h : Γ ⊢[PRAAx] neg (qmul a b ≐ qzero)) :
    Γ ⊢[PRAAx] neg (a ≐ qzero) ⋏ neg (b ≐ qzero) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact .impE h.wk ((qmul_congr Prf.hyp0 (.eqRefl b)).eqTrans (qmul_zero_left b))
  · exact .impE h.wk ((qmul_congr (.eqRefl a) Prf.hyp0).eqTrans (qmul_zero_right a))

private theorem root_step (f p s : PTm n) (hp : Γ ⊢[PRAAx] canonical p)
    (hinv : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone) :
    Γ ⊢[PRAAx] qadd (qmul f (qmul p s)) p ≐ qmul (qmul f p) (qadd s (reciprocal f)) := by
  have r : Γ ⊢[PRAAx] qmul (qmul f p) (reciprocal f) ≐ p :=
    (qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_commutative p (reciprocal f))).eqTrans
        (GaussianRationalInvertibleNorm.qmul_roundtrip f (reciprocal f) p hinv hp))
  exact (qadd_congr (qmul_associative f p s).eqSymm r.eqSymm).eqTrans (qmul_add _ _ _).eqSymm

private def productLaw (R N z k : PTm n) : Fm PTm n :=
  neg (factors R N z k ≐ qzero) ⟶
    evaluate (reconstruct R N k) z ≐ qmul (factors R N z k) (reversePrefix R N z k)

ipra_subst productLaw

private theorem product_law_zero (R N z : PTm n) : Γ ⊢[PRAAx] productLaw R N z zero := by
  have hC : Γ ⊢[PRAAx] length (reconstruct R N zero) ≐ one := GaussianRationalReconstruction.reconstruct_length _ _ _
  let Δ := neg (factors R N z zero ≐ qzero) :: Γ
  have he : Δ ⊢[PRAAx] reversePrefix R N z zero ≐ qzero :=
    GaussianRationalFiniteSum.sum_zero (reverseBody rootBody) (pairT N (pairT R z))
  have hp : Δ ⊢[PRAAx] qmul (factors R N z zero) (reversePrefix R N z zero) ≐ qzero :=
    (qmul_congr (.eqRefl _) he).eqTrans (qmul_zero_right _)
  exact .impI ((GaussianRationalHornerDerivative.evaluate_constant (reconstruct R N zero) z hC.wk).eqTrans hp.eqSymm)

private theorem product_law_step (R N z k : PTm n)
    (ih : Γ ⊢[PRAAx] productLaw R N z k) :
    Γ ⊢[PRAAx] productLaw R N z (succ k) := by
  refine .impI ?_
  let P := reconstruct R N k
  let r := entry R (monus N (succ k))
  let f := qsub z r
  let p := factors R N z k
  let s := reversePrefix R N z k
  let Δ := neg (factors R N z (succ k) ≐ qzero) :: Γ
  have he := factors_succ (Γ := Δ) R N z k
  have nonzero : Δ ⊢[PRAAx] neg (qmul f p ≐ qzero) := .impI
    (.impE Prf.hyp1 (he.wk.eqTrans Prf.hyp0))
  have hn := parts_nonzero f p nonzero
  have hp := GaussianRationalHorner.canonical_congr (reconstruction_evaluation (Γ := Δ) R N z k).eqSymm
    (horner_canonical _ _ _)
  have hf := GaussianRationalFiniteRoots.norm_positive_of_nonzero f (GaussianRationalMetric.qsub_canonical _ _) hn.andE₁
  have hder := (derivative_congr (reconstruct_succ (Γ := Δ) R N k) (.eqRefl z)).eqTrans
    (GaussianRationalLinearDerivative.linear_derivative P r z (length P) (.eqRefl _) (reconstruct_canonical R N k))
  have hs : Δ ⊢[PRAAx] reversePrefix R N z (succ k) ≐ qadd s (reciprocal f) :=
    (GaussianRationalFiniteSum.sum_succ (reverseBody rootBody) k (pairT N (pairT R z))).eqTrans
      (qadd_congr (.eqRefl _) ((reverse_body_at rootBody k N (pairT R z)).eqTrans (term_at R z (monus N (succ k)))))
  exact hder.eqTrans ((qadd_congr (qmul_congr (.eqRefl f) (.impE ih.wk hn.andE₂))
    (reconstruction_evaluation R N z k)).eqTrans
      ((root_step f p s hp (reciprocal_identity f hf)).eqTrans (qmul_congr he.eqSymm hs.eqSymm)))

/-- Exact denominator-cleared derivative of the literal reconstructed
polynomial. Reversal returns the sum in the original row order. -/
theorem derivative_product (R N z : PTm n) (h : Γ ⊢[PRAAx] neg (product R N z ≐ qzero)) :
    Γ ⊢[PRAAx] evaluate (reconstruct R N N) z ≐ qmul (product R N z) (rootSum R N z) := by
  have all : Γ ⊢[PRAAx] .all (productLaw (Syn.shift R) (Syn.shift N) (Syn.shift z) (var 0)) := by
    ipra_qfind (⟨⟨trivial,trivial⟩,trivial⟩) [subst_productLaw]
    · exact product_law_zero R N z
    · exact product_law_step _ _ _ _ Prf.hyp0
  have rule : Γ ⊢[PRAAx] productLaw R N z N := by
    simpa only [subst_productLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N
  exact (.impE rule h : Γ ⊢[PRAAx] evaluate (reconstruct R N N) z ≐
      qmul (product R N z) (reversePrefix R N z N)).eqTrans
    (qmul_congr (.eqRefl _) (sum_reverse rootBody N (pairT R z)))

/-- Exact logarithmic derivative with the original, scaled Horner value
as denominator. The nonzero fact is required only for that denominator. -/
theorem scaled_log_derivative (R N z leading : PTm n)
    (hden : Γ ⊢[PRAAx] le one (normNumerator
      (GaussianRationalHorner.evaluate (GaussianRationalCoefficientScaling.scaled (reconstruct R N N) leading) z))) :
    let C := GaussianRationalCoefficientScaling.scaled (reconstruct R N N) leading
    Γ ⊢[PRAAx] qmul (evaluate C z) (reciprocal (GaussianRationalHorner.evaluate C z)) ≐ rootSum R N z := by
  let P := reconstruct R N N
  let C := GaussianRationalCoefficientScaling.scaled P leading
  let D := GaussianRationalHorner.evaluate C z
  let s := rootSum R N z
  have he : Γ ⊢[PRAAx] D ≐ qmul leading (product R N z) :=
    (GaussianRationalCoefficientScaling.evaluation_linearity P leading z).eqTrans
      (qmul_congr (.eqRefl _) (GaussianRationalReconstruction.product_evaluation R N z))
  have hp : Γ ⊢[PRAAx] neg (product R N z ≐ qzero) := .impI
    (.impE (nonzero_of_norm_positive D hden).wk
      (he.wk.eqTrans ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))))
  have hd : Γ ⊢[PRAAx] evaluate C z ≐ qmul D s :=
    (GaussianRationalLinearDerivative.scaled_derivative P leading z).eqTrans
      ((qmul_congr (.eqRefl _) (derivative_product R N z hp)).eqTrans
        ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr he.eqSymm (.eqRefl _))))
  exact (qmul_congr hd (.eqRefl _)).eqTrans
    ((qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_commutative s (reciprocal D))).eqTrans
        (GaussianRationalInvertibleNorm.qmul_roundtrip D (reciprocal D) s (reciprocal_identity D hden)
          (GaussianRationalFiniteSum.sum_canonical rootBody N (pairT R z)))))

end LeanProofs.IPRA.Analysis.GaussianRationalRootLogDerivative
