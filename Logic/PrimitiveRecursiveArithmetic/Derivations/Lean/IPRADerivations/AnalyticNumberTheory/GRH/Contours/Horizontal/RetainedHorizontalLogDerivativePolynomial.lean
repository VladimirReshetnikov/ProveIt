import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeMonomial

/-! Sum the monomial derivative approximation at one common orbit for
the real part of an actual boundary polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativePolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalHorner (evaluate hornerF qmul subst_evaluate subst_qmul)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini
  (row rowBody row_entry rowFirst rowSumBody row_sum_at column columnBody column_entry columnFirst columnSumBody column_sum_at)
open GaussianRationalRiemannRefinement (sum_distance termsDistance)
open GaussianRationalPowerExpansion (termBody term_body_at terms terms_length power_expansion)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient unit unit_positive subst_unit)
open GaussianInitialCoefficientBound (initialBound coefficient_bound subst_initialBound)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalCoefficientRecursion (inversePoint subst_inversePoint)
open GaussianExponentialRealPart (projection subst_projection)
open RationalGaussianRealPart (realBody embedBody real_sum embed_sum embed_congr)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open RetainedHorizontalLogDerivativeSeries (partialKernel)
open RetainedHorizontalLogDerivativeMonomial (orbitMean derivativeMonomial level precision paid_orbit_mean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (S d z C J : PTm n) : PTm n := pairT S (pairT d (pairT z (pairT C J)))
ipra_subst data

def observation (ξ d z C : PTm n) : PTm n :=
  qmul (partialKernel ξ z (succ d)) (projection (evaluate C ξ))

private theorem subst_partialKernel {m : ℕ} (σ : Fin n → PTm m) (ξ z d : PTm n) :
    Syn.subst σ (partialKernel ξ z d) = partialKernel (Syn.subst σ ξ) (Syn.subst σ z) (Syn.subst σ d) := by
  simp [partialKernel,RetainedHorizontalLogDerivativeSeries.argument,two,one]

ipra_subst observation [subst_partialKernel]

def orbitBody : PTm 2 :=
  observation (entry (fstT (var 1)) (var 0)) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (fstT (sndT (sndT (sndT (var 1)))))

theorem orbit_at (S d z C J i : PTm n) :
    Γ ⊢[PRAAx] inst2 orbitBody i (data S d z C J) ≐ observation (entry S i) d z C := by
  simp only [orbitBody, data, inst2, subst_observation, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let p := snd_pair (Γ := Γ) S (pairT d (pairT z (pairT C J)))
  ipra_congr (observation (entry (var 0) (var 1)) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair _ _, .eqRefl i, p.fstE, p.sndE.fstE, p.sndE.sndE.fstE]

def gridTerm (ξ d z C J j : PTm n) : PTm n :=
  RetainedHorizontalLogDerivativeGrid.observation ξ d z (coefficient C J j) j
ipra_subst gridTerm

def gridBody : PTm 3 :=
  gridTerm (entry (fstT (var 2)) (var 0)) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (fstT (sndT (sndT (sndT (var 2))))) (sndT (sndT (sndT (sndT (var 2))))) (var 1)

private theorem grid_at (S d z C J i j : PTm n) :
    Γ ⊢[PRAAx] inst3 gridBody i j (data S d z C J) ≐ gridTerm (entry S i) d z C J j := by
  simp only [gridBody, data, inst3, subst_gridTerm, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let p := snd_pair (Γ := Γ) S (pairT d (pairT z (pairT C J)))
  ipra_congr (gridTerm (entry (var 0) (var 1)) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [fst_pair _ _, .eqRefl i, p.fstE, p.sndE.fstE, p.sndE.sndE.fstE, p.sndE.sndE.sndE, .eqRefl j]

theorem evaluate_as_sum (C J ξ : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ J) :
    Γ ⊢[PRAAx] evaluate C ξ ≐ sum termBody (succ J) (GaussianRationalPowerExpansion.data C J ξ) :=
  (power_expansion C J ξ hC).eqTrans (congrAp3 hornerF (terms_length C J ξ) (.eqRefl _) (.eqRefl qone))

private theorem row_sum (S d z C J i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ J) :
    Γ ⊢[PRAAx] row gridBody i (succ J) (data S d z C J) ≐ observation (entry S i) d z C := by
  let ξ := entry S i
  let K := partialKernel ξ z (succ d)
  let V := GaussianRationalPowerExpansion.data C J ξ
  let r := embedBody (realBody termBody)
  have real : Γ ⊢[PRAAx] projection (evaluate C ξ) ≐ sum r (succ J) V :=
    (embed_congr ((congrFst (evaluate_as_sum C J ξ hC)).eqTrans (real_sum termBody (succ J) V))).eqTrans
      (embed_sum (realBody termBody) (succ J) V)
  have read : Γ ⊢[PRAAx] row gridBody i (succ J) (data S d z C J) ≐
      sum (multiplyBody r) (succ J) (pairT K V) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody gridBody) (multiplyBody r) _ _ _
      (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift (succ J)) :: Γ.map Fm.shift
    let D := Syn.shift d
    let Z := Syn.shift z
    let A := Syn.shift C
    let B := Syn.shift J
    let I := Syn.shift i
    let T := Syn.shift S
    let j : PTm (n+1) := var 0
    let q := entry T I
    let L := partialKernel q Z (succ D)
    let U := GaussianRationalPowerExpansion.data A B q
    have rt : inst2 r j U = projection (inst2 termBody j U) := by
      simp [r, embedBody, realBody, projection, inst2]
    have lhs := (row_entry (Γ := Δ) gridBody I j _).eqTrans (grid_at T D Z A B I j)
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody r) j (pairT L U) ≐ gridTerm q D Z A B j := by
      have atProj : Δ ⊢[PRAAx] projection (inst2 termBody j U) ≐
          projection (GaussianOffDominantTerms.term A B q j) := by
        ipra_congr (projection (var 0) : PTm 1) with [term_body_at A B q j]
      have h := multiply_body_at (Γ := Δ) r L j U
      rw [rt] at h
      exact h.eqTrans (qmul_congr (.eqRefl _) atProj)
    simpa only [ξ, K, V, Δ, D, Z, A, B, I, T, j, q, L, U, Syn.shift, subst_pairT,
      subst_data, subst_entry, subst_partialKernel, ConciseIPRA.PTm.subst_succ,
      GaussianRationalPowerExpansion.subst_data] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans ((sum_multiply r K (succ J) V).eqTrans (qmul_congr (.eqRefl _) real.eqSymm))

private theorem column_sum (S d z C J N j : PTm n) :
    Γ ⊢[PRAAx] column gridBody j N (data S d z C J) ≐
      sum RetainedHorizontalLogDerivativeGrid.orbitBody N
        (RetainedHorizontalLogDerivativeGrid.data S d z (coefficient C J j) j) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody gridBody) _ N _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let D := Syn.shift d
  let Z := Syn.shift z
  let A := Syn.shift C
  let B := Syn.shift J
  let K := Syn.shift j
  let T := Syn.shift S
  let i : PTm (n+1) := var 0
  let c := coefficient A B K
  have lhs := (column_entry (Γ := Δ) gridBody i K _).eqTrans (grid_at T D Z A B i K)
  have rhs := RetainedHorizontalLogDerivativeGrid.orbit_at (Γ := Δ) T D Z c K i
  simpa only [Δ, D, Z, A, B, K, T, i, c, Syn.shift, subst_data, subst_pairT, subst_coefficient,
    RetainedHorizontalLogDerivativeGrid.subst_data] using lhs.eqTrans rhs.eqSymm

def orbitMean (a T d z C J : PTm n) : PTm n :=
  let N := sampleCount a
  qmul (inversePoint N) (sum orbitBody N (data (samples a T) d z C J))

def degreeTerm (a T d z C J j : PTm n) : PTm n :=
  RetainedHorizontalLogDerivativeMonomial.orbitMean a T d z (coefficient C J j) j
ipra_subst degreeTerm [RetainedHorizontalLogDerivativeMonomial.orbitMean, RetainedHorizontalLogDerivativeGrid.subst_data]

def degreeData (a T d z C J : PTm n) : PTm n := pairT a (pairT T (pairT d (pairT z (pairT C J))))
ipra_subst degreeData

def degreeBody : PTm 2 :=
  degreeTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (fstT (sndT (sndT (sndT (sndT (var 1))))))
    (sndT (sndT (sndT (sndT (sndT (var 1)))))) (var 0)

theorem degree_at (a T d z C J j : PTm n) :
    Γ ⊢[PRAAx] inst2 degreeBody j (degreeData a T d z C J) ≐ degreeTerm a T d z C J j := by
  simp only [degreeBody, degreeData, inst2, subst_degreeTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let p := snd_pair (Γ := Γ) a (pairT T (pairT d (pairT z (pairT C J))))
  ipra_congr (degreeTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [fst_pair _ _, p.fstE, p.sndE.fstE, p.sndE.sndE.fstE, p.sndE.sndE.sndE.fstE, p.sndE.sndE.sndE.sndE, .eqRefl j]

/-- All monomials use the same exact orbit and the same kernel. -/
theorem polynomial_orbit_by_degree (a T d z C J : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ J) :
    Γ ⊢[PRAAx] orbitMean a T d z C J ≐ sum degreeBody (succ J) (degreeData a T d z C J) := by
  let S := samples a T
  let N := sampleCount a
  let X := data S d z C J
  let M := succ J
  let F := inversePoint N
  let t := columnSumBody gridBody
  have orbit : Γ ⊢[PRAAx] sum orbitBody N X ≐ rowFirst gridBody N M X := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let A := Syn.shift C
    let B := Syn.shift J
    let R := Syn.shift S
    let D := Syn.shift d
    let Z := Syn.shift z
    let i : PTm (n+1) := var 0
    have len : Δ ⊢[PRAAx] length A ≐ succ B := by
      simpa only [A, B, Fm.shift, Syn.shift, Fm.subst_eq, LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
        ConciseIPRA.PTm.subst_succ] using hC.shift.wk
    have lhs := orbit_at (Γ := Δ) R D Z A B i
    have rhs := (row_sum_at (Γ := Δ) gridBody i (succ B) (data R D Z A B)).eqTrans (row_sum R D Z A B i len)
    simpa only [Δ, A, B, R, D, Z, i, M, X, Syn.shift, subst_data, subst_pairT,
      ConciseIPRA.PTm.subst_succ] using lhs.eqTrans rhs.eqSymm
  have degree : Γ ⊢[PRAAx] sum (multiplyBody t) M (pairT F (pairT N X)) ≐
      sum degreeBody M (degreeData a T d z C J) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let a' := Syn.shift a
    let T' := Syn.shift T
    let A := Syn.shift C
    let B := Syn.shift J
    let D := Syn.shift d
    let Z := Syn.shift z
    let R := samples a' T'
    let L := sampleCount a'
    let U := data R D Z A B
    let j : PTm (n+1) := var 0
    have lhs := (multiply_body_at (Γ := Δ) t (inversePoint L) j (pairT L U)).eqTrans
      (qmul_congr (.eqRefl _) ((column_sum_at gridBody j L U).eqTrans (column_sum R D Z A B L j)))
    simpa only [Δ, a', T', A, B, D, Z, R, L, U, j, X, F, S, N, Syn.shift, subst_pairT, subst_data,
      subst_samples, subst_sampleCount, subst_inversePoint, subst_degreeData] using
      lhs.eqTrans (degree_at a' T' D Z A B j).eqSymm
  exact (qmul_congr (.eqRefl F) (orbit.eqTrans (GaussianRationalFubini.fubini gridBody N M X))).eqTrans
    ((sum_multiply t F M (pairT N X)).eqSymm.eqTrans degree)

def derivativeTerm (C J z j : PTm n) : PTm n := derivativeMonomial z (coefficient C J j) j
ipra_subst derivativeTerm [RetainedHorizontalLogDerivativeMonomial.derivativeMonomial]

def derivativeData (C J z : PTm n) : PTm n := pairT C (pairT J z)
ipra_subst derivativeData

def derivativeBody : PTm 2 :=
  derivativeTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def derivative (C J z : PTm n) : PTm n := sum derivativeBody (succ J) (derivativeData C J z)

theorem derivative_at (C J z j : PTm n) :
    Γ ⊢[PRAAx] inst2 derivativeBody j (derivativeData C J z) ≐ derivativeTerm C J z j := by
  simp only [derivativeBody, derivativeData, inst2, subst_derivativeTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let p := snd_pair (Γ := Γ) C (pairT J z)
  ipra_congr (derivativeTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _, p.fstE, p.sndE, .eqRefl j]

def coefficientCap (C J : PTm n) : PTm n := initialBound C (succ J)
ipra_subst coefficientCap

def reserve (J k : PTm n) : PTm n := k+binaryLength (succ J)
ipra_subst reserve

def paidMean (d z C J k : PTm n) : PTm n :=
  orbitMean (level d J) (precision d J (coefficientCap C J) (reserve J k)) d z C J

private theorem subst_level {m : ℕ} (σ : Fin n → PTm m) (d J : PTm n) :
    Syn.subst σ (level d J) = level (Syn.subst σ d) (Syn.subst σ J) := by
  simp [level]

private theorem subst_precision {m : ℕ} (σ : Fin n → PTm m) (d J A k : PTm n) :
    Syn.subst σ (precision d J A k) = precision (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ A) (Syn.subst σ k) := by
  simp [precision, RetainedHorizontalLogDerivativeMonomial.sumBudget, subst_level]

/-- The actual common-orbit partial kernel reproduces the coefficient
derivative of the polynomial to the requested dyadic precision. -/
theorem paid_polynomial_mean (d z C J k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ J) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hd : Γ ⊢[PRAAx] le J (succ d)) :
    Γ ⊢[PRAAx] distanceBounded (paidMean d z C J k) (derivative C J z) one (unit k) := by
  let M := succ J
  let a := level d J
  let p := reserve J k
  let A := coefficientCap C J
  let T := precision d J A p
  let X := degreeData a T d z C J
  let Y := derivativeData C J z
  have rows : Γ ⊢[PRAAx] termsDistance degreeBody derivativeBody M X Y one (unit p) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let D := Syn.shift d
    let Z := Syn.shift z
    let R := Syn.shift C
    let B := Syn.shift J
    let A' := coefficientCap R B
    let p' := Syn.shift p
    let a' := level D B
    let T' := precision D B A' p'
    let j : PTm (n+1) := var 0
    have bin : Δ ⊢[PRAAx] le j B := Order.le_of_lt_succ (by
      simpa only [Δ, j, M, B, Syn.shift, ConciseIPRA.PTm.subst_succ] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt j (Syn.shift M)))
    have depth : Δ ⊢[PRAAx] le B (succ D) := by
      simpa only [D, B, Fm.shift, Syn.shift, subst_le, ConciseIPRA.PTm.subst_succ] using hd.shift.wk
    have smallZ : Δ ⊢[PRAAx] bounded Z one one := by
      simpa only [Z, Fm.shift, Syn.shift, subst_bounded, ConciseIPRA.PTm.subst_zero,
        ConciseIPRA.PTm.subst_succ] using hz.shift.wk
    have smallC : Δ ⊢[PRAAx] bounded (coefficient R B j) A' one :=
      GaussianMonicResidualRadius.bounded_of_l1 _ _ (coefficient_bound R (succ B) (monus B j)
        (Order.lt_succ_of_le (Common.monus_le_self _ _)))
    have err := paid_orbit_mean D B Z (coefficient R B j) j A' p' smallZ smallC bin (le_trans bin depth)
    have lhs := degree_at (Γ := Δ) a' T' D Z R B j
    have rhs := derivative_at (Γ := Δ) R B Z j
    have paid : Δ ⊢[PRAAx] distanceBounded
        (inst2 degreeBody j (degreeData a' T' D Z R B))
        (inst2 derivativeBody j (derivativeData R B Z)) one (unit p') :=
      GaussianRationalDistanceOrder.distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _) err
    have leftData : Syn.shift X = degreeData a' T' D Z R B := by
      simp only [D, Z, R, B, A', p', a', T', X, a, T, A, Syn.shift, subst_degreeData,
        subst_level, subst_precision, subst_coefficientCap]
    have rightData : Syn.shift Y = derivativeData R B Z := by
      simp only [R, B, Z, Y, Syn.shift, subst_derivativeData]
    change Δ ⊢[PRAAx] distanceBounded (inst2 degreeBody j (Syn.shift X))
      (inst2 derivativeBody j (Syn.shift Y)) (Syn.shift one) (Syn.shift (unit p))
    rw [leftData, rightData]
    simpa only [p', Syn.shift, subst_unit, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using paid
  have bound := sum_distance degreeBody derivativeBody M X Y one (unit p) (unit_positive p) rows
  have budget : Γ ⊢[PRAAx] le (M*unit k) (unit p) :=
    le_congr (mul_comm (unit k) M) (pw_add two k (binaryLength M)).eqSymm
      (mul_le_mul_left (unit k) (binary_length_correct (Γ := Γ) M).andE₁)
  exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ (unit_positive p) (unit_positive k)
    (le_congr (congrMul (Common.mul_one_right M) (.eqRefl _)).eqSymm (one_mul _).eqSymm budget)
    (GaussianRationalDistanceOrder.distance_congr (polynomial_orbit_by_degree a T d z C J hC).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _) bound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativePolynomial
