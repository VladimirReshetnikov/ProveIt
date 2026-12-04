import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskAffineBoundaryCap

/-! # A counted norm margin for the actual reflected remainder -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRemainderNormMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul qzero subst_evaluate subst_qmul subst_qzero)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_congr product_lower cancel_bounded_product)
open GaussianRationalReciprocal (bound_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open CountedDiskMercatorFactor (chartPoint)
open CountedDiskMercatorSchedule (outsideRoots)
open CountedDiskMercatorNormalization (affineProduct)
open CountedDiskPoissonKernelMean (query)
open CountedDiskAffineNormMargin (normExponent)
open CountedDiskAffineBoundaryCap (boundaryNormCap circleData norm_cap_to_affine_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_chart {m : ℕ} (σ : Fin n → PTm m) (z : PTm n) :
    Syn.subst σ (chartPoint z) = chartPoint (Syn.subst σ z) := by
  simp [chartPoint,CountedDiskMercatorFactor.circleRadius,GaussianDominantPairAlgebra.radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator]

private theorem subst_affine {m : ℕ} (σ : Fin n → PTm m) (R U z : PTm n) :
    Syn.subst σ (affineProduct R U z) = affineProduct (Syn.subst σ R) (Syn.subst σ U) (Syn.subst σ z) := by
  simp only [affineProduct,GaussianRationalFiniteProduct.subst_qprod,PTm.subst_add,
    LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,subst_pairT,
    CountedDiskMercatorSchedule.subst_slopes]

private theorem subst_under_shift (t : PTm n) :
    Syn.subst (Syn.up (fun i : Fin n => var i.succ)) (Syn.shift t) = Syn.shift (Syn.shift t) := by
  rw [Syn.subst_shift]
  simp only [Syn.up_succ]
  exact (Syn.shift_subst _ _).symm

def normalization (G R U : PTm n) : Fm PTm n := .all
  (evaluate (Syn.shift G) (chartPoint (var 0)) ≐
    qmul (evaluate (Syn.shift G) qzero) (affineProduct (Syn.shift R) (Syn.shift U) (var 0)))

theorem normalization_at (G R U z : PTm n) (he : Γ ⊢[PRAAx] normalization G R U) :
    Γ ⊢[PRAAx] evaluate G (chartPoint z) ≐ qmul (evaluate G qzero) (affineProduct R U z) := by
  simpa only [normalization,Fm.subst_eq,subst_evaluate,subst_chart,subst_qmul,subst_qzero,
    subst_affine,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using he.allE z

def boundaryRemainderCap (G R U B M : PTm n) : Fm PTm n :=
  let (Z,m) := circleData R U B
  .all (lt (var 0) (Syn.shift m) ⟶
    bounded (evaluate (Syn.shift G) (chartPoint (entry (Syn.shift Z) (var 0)))) (Syn.shift M) one)

private theorem normalized_bound (G R U z c M B : PTm n)
    (he : Γ ⊢[PRAAx] evaluate G (chartPoint z) ≐ qmul (evaluate G qzero) (affineProduct R U z))
    (hc : Γ ⊢[PRAAx] lower (evaluate G qzero) one (pw two c))
    (hM : Γ ⊢[PRAAx] bounded (evaluate G (chartPoint z)) M one)
    (hB : Γ ⊢[PRAAx] le (M*pw two c) (pw two B)) :
    Γ ⊢[PRAAx] bounded (affineProduct R U z) (pw two B) one := by
  let q := evaluate G qzero
  let d := affineProduct R U z
  have h := bound_congr (he.eqTrans (qmul_commutative q d)) (.eqRefl _) (.eqRefl _) hM
  have b := cancel_bounded_product d q M one (pw two c)
    (GaussianRationalFiniteProduct.product_canonical _ _ _)
    (le_refl one) (pw_one_le (Common.one_le_succ one) c) hc h
  exact bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm hB) b

/-- A common cap on the computed orbit and a lower bound at zero give the
counted lower norm of the original reflected polynomial. -/
theorem remainder_lower (G R U B c M v : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) (hv : Γ ⊢[PRAAx] bounded v (num 12) one)
    (he : Γ ⊢[PRAAx] normalization G R U)
    (hc : Γ ⊢[PRAAx] lower (evaluate G qzero) one (pw two c))
    (hM : Γ ⊢[PRAAx] boundaryRemainderCap G R U B M)
    (hB : Γ ⊢[PRAAx] le (M*pw two c) (pw two B)) :
    Γ ⊢[PRAAx] lower (evaluate G (chartPoint (query v))) one (pw two (c+normExponent B)) := by
  let Z := (circleData R U B).1
  let m := (circleData R U B).2
  have cb : Γ ⊢[PRAAx] boundaryNormCap R U B := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let w := entry (Syn.shift Z) (var 0)
    let A := Syn.shift G
    let S := Syn.shift R
    let T := Syn.shift U
    let b := Syn.shift B
    let e := Syn.shift c
    let K := Syn.shift M
    have read : Δ ⊢[PRAAx] evaluate A (chartPoint w) ≐ qmul (evaluate A qzero) (affineProduct S T w) := by
      have shifted : Γ.map Fm.shift ⊢[PRAAx] normalization A S T := by
        simpa only [A,S,T,normalization,Fm.shift,Fm.subst_all,Fm.subst_eq,subst_evaluate,
          subst_chart,subst_qmul,subst_qzero,subst_affine,subst_under_shift,Syn.up_zero,
          Syn.subst_var] using he.shift
      exact (normalization_at A S T w shifted).wk
    have zero_lower : Δ ⊢[PRAAx] lower (evaluate A qzero) one (pw two e) := by
      simpa only [A,e,Δ,Fm.shift,Syn.shift,GaussianRationalLowerBounds.subst_lower,subst_evaluate,
        subst_qzero,pw,subst_ap2,PTm.subst_succ,PTm.subst_zero] using hc.shift.wk
    have cap : Δ ⊢[PRAAx] bounded (evaluate A (chartPoint w)) K one :=
      hM.allOpen.wk.impE Prf.hyp0
    have budget : Δ ⊢[PRAAx] le (K*pw two e) (pw two b) := by
      simpa only [K,e,b,Δ,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,pw,subst_ap2,
        PTm.subst_succ,PTm.subst_zero] using hB.shift.wk
    exact normalized_bound A S T w e K b read zero_lower cap budget
  have ap := norm_cap_to_affine_lower R U B v hR hU hv cb
  have product := product_lower _ _ one (pw two c) one (pw two (normExponent B))
    (pw_one_le (Common.one_le_succ one) c) (pw_one_le (Common.one_le_succ one) _) hc ap
  exact lower_congr (normalization_at G R U (query v) he).eqSymm
    (Common.mul_one_right _) (pw_add two c (normExponent B)).eqSymm product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRemainderNormMargin
