import IPRADerivations.AnalyticNumberTheory.GRH.CountedDiskBlaschkeRemainderPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.CountedDiskUnitCenteredMean

/-! # Reflect the exact selected factors on the unit circle -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReflectedCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskRationalBlaschke (denominator)
open CountedDiskBlaschkeFactorization (linearBody linearProduct linear_at denominatorBody denominatorProduct denominator_at)
open CountedDiskBlaschkeRemainderPolynomial (denominatorBuffer denominator_buffer remainderBuffer subst_remainderBuffer)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open GaussianRationalHorner (canonical qmul qzero evaluate subst_canonical subst_evaluate)
open GaussianRationalMetric (bounded qsub qnormSq qnormSq_represents qnormSq_canonical subst_qnormSq)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qone qone_canonical qmul_zero_right)
open GaussianRationalConjugation (point point_sub point_mul point_one point_represents point_involution_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalProductWitness (norm_multiply qnormSq_congr)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalGaussianEmbedding (embed_congr embed_one)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalPolynomialProduct (product_length product_evaluation)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem conjugate_norm (q : PTm n) : Γ ⊢[PRAAx] qnormSq (point q) ≐ qnormSq q := by
  let x := rawGaussian q
  let D := rawDen q
  have hD := raw_den_positive (Γ := Γ) q
  have hQ := raw_represents (Γ := Γ) q
  have hD2 := GaussianRationalHorner.positive_product _ _ hD hD
  apply RationalFiniteSum.canonical_equal _ _ _ _ (D*D) (D*D)
    (qnormSq_canonical _) (qnormSq_canonical _)
    (qnormSq_represents _ _ _ hD (point_represents _ _ _ hD hQ))
    (qnormSq_represents _ _ _ hD hQ) hD2 hD2
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  rw [natEq (GaussianRationalReciprocal.norm_conjugate (Γ := Γ) x)]

/-- Reflection preserves the linear factor norm on the exact unit
circle for every canonical root, independently of its radius. -/
theorem unit_boundary_norm (a z : PTm n) (hca : Γ ⊢[PRAAx] canonical a)
    (hcz : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] qnormSq (qsub z a) ≐ qnormSq (denominator a z) := by
  let d := denominator a z
  have circle : Γ ⊢[PRAAx] qmul z (point z) ≐ qone :=
    (GaussianRationalNormSquareTransport.actual_squared_norm z).eqTrans ((embed_congr hz).eqTrans embed_one)
  have conjD : Γ ⊢[PRAAx] point d ≐ qsub qone (qmul a (point z)) :=
    (point_sub qone _).eqTrans (qsub_congr point_one
      ((point_mul _ _).eqTrans (qmul_congr (point_involution_canonical a hca) (.eqRefl _))))
  have rotate : Γ ⊢[PRAAx] qmul z (qmul a (point z)) ≐ a :=
    (qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr circle (.eqRefl _)).eqTrans
          ((qmul_commutative _ _).eqTrans (qmul_one_right a hca))))
  have numerator : Γ ⊢[PRAAx] qmul z (point d) ≐ qsub z a :=
    (qmul_congr (.eqRefl _) conjD).eqTrans
      ((GaussianRationalRoundedPower.multiplication_difference _ _ _).eqSymm.eqTrans
        (qsub_congr (qmul_one_right z hcz) rotate))
  exact (qnormSq_congr numerator.eqSymm).eqTrans
    ((norm_multiply z (point d)).eqTrans
      ((RationalAlgebra.multiply_congr hz (conjugate_norm d)).eqTrans
        ((RationalAlgebra.multiply_commutative _ _).eqTrans
          (RationalSumConstants.multiply_one_right _ (qnormSq_canonical _)))))

private theorem product_norm_congr (f g : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      qnormSq (inst2 f (var 0) (Syn.shift x)) ≐ qnormSq (inst2 g (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] qnormSq (qprod f N x) ≐ qnormSq (qprod g N x) := by
  let E : Fm PTm (n+1) := qnormSq (qprod f (var 0) (Syn.shift x)) ≐ qnormSq (qprod g (var 0) (Syn.shift x))
  have step :
      Γ ⊢[PRAAx] E.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simp only [E,Fm.subst_eq,subst_qnormSq,subst_qprod,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact qnormSq_congr ((product_zero f x).eqTrans (product_zero g x).eqSymm)
    · simp only [E,Fm.subst_eq,subst_qnormSq,subst_qprod,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      refine .impI ((qnormSq_congr (product_succ f (var 0) (Syn.shift x))).eqTrans ?_)
      exact (norm_multiply _ _).eqTrans
        ((RationalAlgebra.multiply_congr Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0)).eqTrans
          ((norm_multiply _ _).eqSymm.eqTrans (qnormSq_congr (product_succ g (var 0) (Syn.shift x)).eqSymm)))
  simpa only [E,Fm.subst_eq,subst_qnormSq,subst_qprod,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using step

def canonicalRoots (R N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ canonical (entry (Syn.shift R) (var 0)))

ipra_subst canonicalRoots [subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem unit_boundary_product_norm (R N z : PTm n) (hroots : Γ ⊢[PRAAx] canonicalRoots R N)
    (hcz : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] qnormSq (linearProduct R N z) ≐ qnormSq (denominatorProduct R N z) := by
  refine product_norm_congr linearBody denominatorBody N (pairT R z) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let r := Syn.shift R
  let w := Syn.shift z
  let i : PTm (n+1) := var 0
  have a : Δ ⊢[PRAAx] canonical (entry r i) := hroots.allOpen.wk.impE Prf.hyp0
  have c : Δ ⊢[PRAAx] canonical w := by
    simpa only [Δ,w,Fm.shift,Syn.shift,subst_canonical] using hcz.shift.wk
  have ev : Δ ⊢[PRAAx] qnormSq w ≐ fraction one one := by
    simpa only [Δ,w,Fm.shift,Fm.subst_eq,Syn.shift,subst_qnormSq,subst_fraction,PTm.subst_succ,PTm.subst_zero]
      using hz.shift.wk
  rw [show Syn.shift (pairT R z) = pairT r w by simp only [r,w,Syn.shift,subst_pairT]]
  exact (qnormSq_congr (linear_at r w i)).eqTrans
    ((unit_boundary_norm (entry r i) w a c ev).eqTrans (qnormSq_congr (denominator_at r w i)).eqSymm)

private theorem remainder_value (C R d N z : PTm n) (hc : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (remainderBuffer C R d N) z ≐ qmul (evaluate C z) (denominatorProduct R N z) := by
  have rows := denominator_buffer (Γ := Γ) R N z
  exact (product_evaluation _ _ d N z hc rows.andE₁).eqTrans (qmul_congr (.eqRefl _) rows.andE₂)

theorem remainder_boundary_norm (C R d N f z : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d) (hroots : Γ ⊢[PRAAx] canonicalRoots R N)
    (hcz : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one)
    (he : Γ ⊢[PRAAx] f ≐ qmul (evaluate C z) (linearProduct R N z)) :
    Γ ⊢[PRAAx] qnormSq f ≐ qnormSq (evaluate (remainderBuffer C R d N) z) :=
  (qnormSq_congr he).eqTrans ((norm_multiply _ _).eqTrans
    ((RationalAlgebra.multiply_congr (.eqRefl _) (unit_boundary_product_norm R N z hroots hcz hz)).eqTrans
      ((norm_multiply _ _).eqSymm.eqTrans (qnormSq_congr (remainder_value C R d N z hc)).eqSymm)))

private theorem denominator_product_center (R N : PTm n) :
    Γ ⊢[PRAAx] denominatorProduct R N qzero ≐ qone := by
  refine GaussianRationalProductAlgebra.product_one_of_terms denominatorBody N (pairT R qzero)
    (.allI (.impI ?_))
  rw [show Syn.shift (pairT R (qzero : PTm n)) = pairT (Syn.shift R) qzero by
    simp only [Syn.shift,subst_pairT,GaussianRationalHorner.subst_qzero]]
  exact (denominator_at (Syn.shift R) qzero (var 0)).eqTrans
    ((qsub_congr (.eqRefl _) (qmul_zero_right _)).eqTrans
      (GaussianRationalReconstruction.qsub_zero_right qone qone_canonical))

/-- The reflected denominators are exactly one at the chart center. -/
theorem remainder_center_value (C R d N : PTm n) (hc : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (remainderBuffer C R d N) qzero ≐ evaluate C qzero :=
  (remainder_value C R d N qzero hc).eqTrans
    ((qmul_congr (.eqRefl _) (denominator_product_center R N)).eqTrans
      (qmul_one_right _ (GaussianRationalHorner.horner_canonical _ _ _)))

/-- Selected linear factorization at the prescribed unit-circle queries. -/
def sourceFactorization (P C R N : PTm n) : Fm PTm n :=
  let z : PTm (n+1) := var 0
  .all ((canonical z ⋏ qnormSq z ≐ fraction one one) ⟶
    (evaluate (Syn.shift P) z ≐ qmul (evaluate (Syn.shift C) z) (linearProduct (Syn.shift R) (Syn.shift N) z)))

theorem remainder_circle_cap (P C R d N M : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d) (hroots : Γ ⊢[PRAAx] canonicalRoots R N)
    (hf : Γ ⊢[PRAAx] sourceFactorization P C R N) (hcap : Γ ⊢[PRAAx] unitCircleCap P M) :
    Γ ⊢[PRAAx] unitCircleCap (remainderBuffer C R d N) M := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let z : PTm (n+1) := var 0
  let U := canonical z ⋏ qnormSq z ≐ fraction one one
  let Δ := U :: Γ.map Fm.shift
  have hu : Δ ⊢[PRAAx] U := .hyp0
  have hC : Δ ⊢[PRAAx] length (s C) ≐ succ (s d) := by
    simpa only [Δ,s,Fm.shift,Fm.subst_eq,Syn.shift,subst_length,PTm.subst_succ] using hc.shift.wk
  have roots : Δ ⊢[PRAAx] canonicalRoots (s R) (s N) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_canonicalRoots] using hroots.shift.wk
  have eq := remainder_boundary_norm (s C) (s R) (s d) (s N) (evaluate (s P) z) z hC roots
    hu.andE₁ hu.andE₂ (hf.allOpen.wk.impE hu)
  have cap : Δ ⊢[PRAAx] bounded (evaluate (s P) z) (s M) one := hcap.allOpen.wk.impE hu
  have result := RationalArgmin.rationalLE_congr eq (.eqRefl _) cap
  simpa only [Δ,U,z,s,Syn.shift,subst_remainderBuffer,bounded] using result

/-- The exact unit-circle mean supplies the reflected center cap with the
same constant as the bound for the source polynomial. -/
theorem remainder_center_cap (P C R d N M : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d) (hroots : Γ ⊢[PRAAx] canonicalRoots R N)
    (hf : Γ ⊢[PRAAx] sourceFactorization P C R N) (hcap : Γ ⊢[PRAAx] unitCircleCap P M) :
    Γ ⊢[PRAAx] bounded (evaluate (remainderBuffer C R d N) qzero) M one :=
  CountedDiskUnitCenteredMean.center_upper _ (d+N) _
    (product_length C (denominatorBuffer R N) d N) (remainder_circle_cap P C R d N M hc hroots hf hcap)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReflectedCenter
