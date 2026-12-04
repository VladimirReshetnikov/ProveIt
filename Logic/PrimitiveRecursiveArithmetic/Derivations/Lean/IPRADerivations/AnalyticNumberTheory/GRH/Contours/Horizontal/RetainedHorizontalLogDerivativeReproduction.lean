import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativePolynomial
import IPRADerivations.Analysis.Euler.VerticalBounds.Projections.GaussianEulerVerticalProjection

/-! Replace the finite kernel by the exact rational derivative kernel
on the same computed orbit and polynomial observations. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeReproduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalHorner (evaluate qmul subst_evaluate subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq subst_bounded)
open GaussianRationalReciprocal (bounded_power bound_congr subst_reciprocal)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianBalancedRadiusSyntax (coefficient unit unit_positive subst_unit)
open GaussianInitialCoefficientBound (coefficient_bound)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianExponentialRealPart (projection subst_projection)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open RetainedHorizontalLogDerivativeSeries (order partialKernel paid_kernel_error)
open RetainedHorizontalLogDerivativeKernel (kernel)
open RetainedHorizontalLogDerivativePolynomial
  (data subst_data evaluate_as_sum coefficientCap subst_coefficientCap derivative paid_polynomial_mean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boundaryCap (C J : PTm n) : PTm n := succ J*coefficientCap C J
ipra_subst boundaryCap

private theorem projection_bound (C J ξ : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ J) (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (projection (evaluate C ξ)) (boundaryCap C J) one := by
  let X := GaussianRationalPowerExpansion.data C J ξ
  let B := coefficientCap C J
  have rows : Γ ⊢[PRAAx] summandsBounded termBody (succ J) X B one := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (succ J)) :: Γ.map Fm.shift
    let R := Syn.shift C
    let D := Syn.shift J
    let Z := Syn.shift ξ
    let A := coefficientCap R D
    let j : PTm (n+1) := var 0
    have norm : Δ ⊢[PRAAx] qnormSq Z ≐ fraction one one := by
      simpa only [Z, Fm.shift, Syn.shift, Fm.subst_eq, GaussianRationalMetric.subst_qnormSq,
        GaussianEuclideanDistanceName.subst_fraction, ConciseIPRA.PTm.subst_zero,
        ConciseIPRA.PTm.subst_succ] using hξ.shift.wk
    have coeff : Δ ⊢[PRAAx] bounded (coefficient R D j) A one :=
      GaussianMonicResidualRadius.bounded_of_l1 _ _ (coefficient_bound R (succ D) (monus D j)
        (Order.lt_succ_of_le (Common.monus_le_self D j)))
    have p := bound_congr (.eqRefl _) (pw_base_one j) (pw_base_one j)
      (bounded_power Z one one j (le_refl one) (unit_bounded Z norm))
    have term : Δ ⊢[PRAAx] bounded (inst2 termBody j (GaussianRationalPowerExpansion.data R D Z)) A one :=
      bound_congr (term_body_at R D Z j).eqSymm (Common.mul_one_right A) (one_mul one)
        (GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) coeff p)
    simpa only [Δ, R, D, Z, A, j, X, B, Syn.shift, GaussianRationalPowerExpansion.subst_data,
      subst_coefficientCap, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using term
  exact GaussianEulerVerticalProjection.projection_bound _ _ _ (le_refl one)
    (bound_congr (evaluate_as_sum C J ξ hC).eqSymm (.eqRefl _) (.eqRefl _)
      (uniform_sum_bound termBody _ X B one (le_refl one) rows))

private theorem subst_kernel {m : ℕ} (σ : Fin n → PTm m) (ξ z : PTm n) :
    Syn.subst σ (kernel ξ z) = kernel (Syn.subst σ ξ) (Syn.subst σ z) := by
  simp [kernel, GaussianDominantPairAlgebra.subst_radiusPoint, subst_reciprocal, two, one]

private theorem subst_partialKernel {m : ℕ} (σ : Fin n → PTm m) (ξ z d : PTm n) :
    Syn.subst σ (partialKernel ξ z d) = partialKernel (Syn.subst σ ξ) (Syn.subst σ z) (Syn.subst σ d) := by
  simp [partialKernel, RetainedHorizontalLogDerivativeSeries.argument, two, one]

def observation (ξ z C : PTm n) : PTm n := qmul (kernel ξ z) (projection (evaluate C ξ))
ipra_subst observation [subst_kernel]

def orbitBody : PTm 2 :=
  observation (entry (fstT (var 1)) (var 0)) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1)))))

theorem orbit_at (S d z C J i : PTm n) :
    Γ ⊢[PRAAx] inst2 orbitBody i (data S d z C J) ≐ observation (entry S i) z C := by
  simp only [orbitBody, data, inst2, subst_observation, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let p := snd_pair (Γ := Γ) S (pairT d (pairT z (pairT C J)))
  ipra_congr (observation (entry (var 0) (var 1)) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _, .eqRefl i, p.sndE.fstE, p.sndE.sndE.fstE]

def orbitMean (a T d z C J : PTm n) : PTm n :=
  let N := sampleCount a
  qmul (inversePoint N) (sum orbitBody N (data (samples a T) d z C J))

/-- At each rational point the finite-kernel error scales by the same
rough polynomial cap. Averaging cancels the number of observations. -/
theorem exact_kernel_transfer (a T d z C J p : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ J)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20))
    (hd : Γ ⊢[PRAAx] succ d ≐ order p) :
    Γ ⊢[PRAAx] distanceBounded (orbitMean a T d z C J)
      (RetainedHorizontalLogDerivativePolynomial.orbitMean a T d z C J)
      (boundaryCap C J) (unit p) := by
  let S := samples a T
  let N := sampleCount a
  let X := data S d z C J
  let A := boundaryCap C J
  let V := unit p
  let t := RetainedHorizontalLogDerivativePolynomial.orbitBody
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  have hV : Γ ⊢[PRAAx] le one V := unit_positive _
  have rows : Γ ⊢[PRAAx] termsDistance orbitBody t N X X A V := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let a' := Syn.shift a
    let T' := Syn.shift T
    let D := Syn.shift d
    let Z := Syn.shift z
    let R := Syn.shift C
    let J' := Syn.shift J
    let P := Syn.shift p
    let i : PTm (n+1) := var 0
    let Q := samples a' T'
    let ξ := entry Q i
    let w := projection (evaluate R ξ)
    let F := kernel ξ Z
    let K := partialKernel ξ Z (succ D)
    have hi : Δ ⊢[PRAAx] lt i (sampleCount a') := by
      simpa only [Δ, i, a', N, Syn.shift, subst_sampleCount] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N))
    have circle := (orbit_entry_unit (rotation a' T') (sampleCount a') i hi (rotation_unit a' T')).andE₂
    have len : Δ ⊢[PRAAx] length R ≐ succ J' := by
      simpa only [R, J', Fm.shift, Syn.shift, Fm.subst_eq, LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
        ConciseIPRA.PTm.subst_succ] using hC.shift.wk
    have z' : Δ ⊢[PRAAx] bounded Z (num 19) (num 20) := by
      simpa only [Z, Fm.shift, Syn.shift, subst_bounded, PTm.subst_num,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hz.shift.wk
    have d' : Δ ⊢[PRAAx] succ D ≐ order P := by
      simpa only [D, P, Fm.shift, Syn.shift, Fm.subst_eq, order, PTm.subst_add, PTm.subst_mul, PTm.subst_num,
        ConciseIPRA.PTm.subst_succ] using hd.shift.wk
    have read : Δ ⊢[PRAAx] K ≐ partialKernel ξ Z (order P) := by
      ipra_congr (partialKernel (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl ξ, .eqRefl Z, d'] using [subst_partialKernel]
    have hp := paid_kernel_error ξ Z P circle z'
    have dist := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (unit_positive P)
      (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) hp)
    have error := distance_mul_left_one (unit_positive P) (projection_bound R J' ξ len circle) dist
    have lhs : Δ ⊢[PRAAx] inst2 orbitBody i (data Q D Z R J') ≐ qmul w F :=
      (orbit_at Q D Z R J' i).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative F w)
    have rhs : Δ ⊢[PRAAx] inst2 t i (data Q D Z R J') ≐ qmul w K :=
      (RetainedHorizontalLogDerivativePolynomial.orbit_at Q D Z R J' i).eqTrans
        (GaussianRationalPowerAlgebra.qmul_commutative K w)
    have paid : Δ ⊢[PRAAx] distanceBounded (inst2 orbitBody i (data Q D Z R J')) (inst2 t i (data Q D Z R J'))
        (boundaryCap R J') (unit P) :=
      distance_congr lhs.eqSymm rhs.eqSymm (Common.mul_one_right _) (.eqRefl _) error
    simpa only [Δ, a', T', D, Z, R, J', P, i, Q, S, N, X, A, V, Syn.shift, subst_data,
      subst_samples, subst_boundaryCap, subst_unit] using paid
  have total := sum_distance orbitBody t N X X A V hV rows
  have mean := distance_mul_left hN hV (GaussianRationalDivisionByNatural.inverse_bound N hN) total
  exact distance_radius_mono _ _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ hN hV) hV
    (le_congr (by ipra_ring) (by ipra_ring) (le_refl ((N*A)*V))) mean

def kernelPrecision (C J k : PTm n) : PTm n := (succ k+binaryLength (boundaryCap C J))+J
def kernelDegree (C J k : PTm n) : PTm n := pred (order (kernelPrecision C J k))

def paidMeanExact (C J z k : PTm n) : PTm n :=
  let D := kernelDegree C J k
  let a := RetainedHorizontalLogDerivativeMonomial.level D J
  let T := RetainedHorizontalLogDerivativeMonomial.precision D J (coefficientCap C J)
    (RetainedHorizontalLogDerivativePolynomial.reserve J (succ k))
  orbitMean a T D z C J

/-- A computed exact-kernel fold reproduces the finite derivative
to any requested dyadic accuracy on the selected disk. -/
theorem paid_exact_mean (C J z k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ J) (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    Γ ⊢[PRAAx] distanceBounded (paidMeanExact C J z k) (derivative C J z) one (unit k) := by
  let p := kernelPrecision C J k
  let D := kernelDegree C J k
  let v := succ k
  let a := RetainedHorizontalLogDerivativeMonomial.level D J
  let T := RetainedHorizontalLogDerivativeMonomial.precision D J (coefficientCap C J)
    (RetainedHorizontalLogDerivativePolynomial.reserve J v)
  let B := boundaryCap C J
  have hP : Γ ⊢[PRAAx] le one (order p) :=
    GaussianRationalHorner.positive_product _ _ (Common.one_le_succ (num 13))
      (le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) p))
  have hd : Γ ⊢[PRAAx] succ D ≐ order p := (Common.pos_of_one_le hP).eqSymm
  have hD : Γ ⊢[PRAAx] le J (succ D) := le_congr (.eqRefl _) hd.eqSymm
    (le_trans (le_add_left J (v+binaryLength B))
      (le_trans (le_add_right p (num 12))
        (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (p+num 12) (Common.one_le_succ (num 13))))))
  have h20 : Γ ⊢[PRAAx] le one (num 20 : PTm n) := Common.one_le_succ (num 19)
  have zOne : Γ ⊢[PRAAx] bounded z one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h20 (le_refl one)
      (le_of_eq_add (d := one) (by ipra_ring)) hz
  have pay : Γ ⊢[PRAAx] le (B*unit v) (unit p) :=
    le_trans (le_congr (mul_comm (unit v) B) (pw_add two v (binaryLength B)).eqSymm
      (mul_le_mul_left (unit v) (binary_length_correct (Γ := Γ) B).andE₁))
      (pw_le_pw_exp Common.one_le_two (le_add_right _ J))
  have first := distance_radius_mono _ _ _ _ _ _ (unit_positive p) (unit_positive v)
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay) (exact_kernel_transfer a T D z C J p hC hz hd)
  have second := paid_polynomial_mean D z C J v hC zOne hD
  have both := distance_triangle_same _ _ _ one one (unit v) (unit_positive v) first second
  have half := pw_succ (Γ := Γ) two k
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive v) (unit_positive k)
    (le_congr (by ipra_ring) (one_mul _).eqSymm (le_congr (.eqRefl _) half.eqSymm (le_refl (unit k*two)))) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeReproduction
