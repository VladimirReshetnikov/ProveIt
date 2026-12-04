import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeFrequencies

/-! Move the actual rational orbit fold against a real boundary monomial
to the degree columns of the finite derivative kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (evaluate hornerF qadd qmul subst_qadd subst_qmul)
open GaussianRationalMetric (qnormSq)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini
  (row rowBody row_entry rowFirst rowSumBody row_sum_at columnFirst)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents natScale_as_product)
open GaussianRationalOrbitMoments (subst_powerSum)
open GaussianDominantPairAlgebra (radiusPoint radius_represents)
open GaussianEuclideanDistanceName (fraction)
open GaussianExponentialRealPart (projection subst_projection conjugate_sum)
open GaussianRationalPowerExpansion (terms_length power_expansion termBody term_body_at)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside subst_exponentCoefficient)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open RetainedHorizontalLogDerivativeSeries (partialKernel argument)
open RetainedHorizontalLogDerivativeCoefficients (squareTable square_length partial_kernel_table subst_squareTable)
open RetainedHorizontalLogDerivativeFrequencies (shiftedKernelPower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem natural_two : Γ ⊢[PRAAx] naturalPoint (two : PTm n) ≐ radiusPoint two one := by
  apply GaussianRationalHorner.canonical_unique _ _ _ one
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one))
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)) (le_refl one)
    (natural_point_represents two)
  apply GaussianRationalHorner.represents_congr (.eqRefl _) _ (.eqRefl _) (radius_represents two one (le_refl one))
  apply GaussianRootAlgebra.equal_of_values <;>
    simp [GaussianDominantPairAlgebra.radiusNumerator,GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,
      GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one,ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]

private theorem subst_partialKernel {m : ℕ} (σ : Fin n → PTm m) (ξ z d : PTm n) :
    Syn.subst σ (partialKernel ξ z d) = partialKernel (Syn.subst σ ξ) (Syn.subst σ z) (Syn.subst σ d) := by
  simp [partialKernel,argument,two,one]

def data (S d z c j : PTm n) : PTm n := pairT S (pairT d (pairT z (pairT c j)))
ipra_subst data

def readTerm (ξ d z c j e : PTm n) : PTm n :=
  let x := qmul c (power ξ j)
  let u := exponentCoefficient (squareTable d) (d+d) e
  qmul (qadd x (point x)) (qmul u (shiftedKernelPower ξ z e))
ipra_subst readTerm [shiftedKernelPower,argument]

def gridBody : PTm 3 :=
  readTerm (entry (fstT (var 2)) (var 0)) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (fstT (sndT (sndT (sndT (var 2))))) (sndT (sndT (sndT (sndT (var 2))))) (var 1)

theorem grid_at (S d z c j i e : PTm n) :
    Γ ⊢[PRAAx] inst3 gridBody i e (data S d z c j) ≐ readTerm (entry S i) d z c j e := by
  simp only [gridBody, data, inst3, subst_readTerm, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let rest := snd_pair (Γ := Γ) S (pairT d (pairT z (pairT c j)))
  ipra_congr (readTerm (entry (var 0) (var 1)) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [fst_pair _ _, .eqRefl i, rest.fstE, rest.sndE.fstE, rest.sndE.sndE.fstE, rest.sndE.sndE.sndE, .eqRefl e]

def observation (ξ d z c j : PTm n) : PTm n :=
  qmul (partialKernel ξ z (succ d)) (projection (qmul c (power ξ j)))
ipra_subst observation [subst_partialKernel]

def orbitBody : PTm 2 :=
  observation (entry (fstT (var 1)) (var 0)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1)))))

theorem orbit_at (S d z c j i : PTm n) :
    Γ ⊢[PRAAx] inst2 orbitBody i (data S d z c j) ≐ observation (entry S i) d z c j := by
  simp only [orbitBody, data, inst2, subst_observation, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let rest := snd_pair (Γ := Γ) S (pairT d (pairT z (pairT c j)))
  ipra_congr (observation (entry (var 0) (var 1)) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair _ _, .eqRefl i, rest.fstE, rest.sndE.fstE, rest.sndE.sndE.fstE, rest.sndE.sndE.sndE]

private theorem observation_power_sum (ξ d z c j : PTm n)
    (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    let w := argument ξ z
    let x := qmul c (power ξ j)
    let f := qmul (qadd x (point x)) (point ξ)
    let v := GaussianRationalPowerExpansion.data (squareTable d) (d+d) w
    Γ ⊢[PRAAx] observation ξ d z c j ≐ sum (multiplyBody termBody) (succ (d+d)) (pairT f v) := by
  let w := argument ξ z
  let x := qmul c (power ξ j)
  let f := qmul (qadd x (point x)) (point ξ)
  let v := GaussianRationalPowerExpansion.data (squareTable d) (d+d) w
  let V := evaluate (squareTable d) w
  let R := projection x
  let U := radiusPoint (two : PTm n) one
  have twice : Γ ⊢[PRAAx] qmul U R ≐ qadd x (point x) :=
    (qmul_congr natural_two.eqSymm (.eqRefl R)).eqTrans
      ((natScale_as_product two R).eqSymm.eqTrans (conjugate_sum x).eqSymm)
  have factors : Γ ⊢[PRAAx] qmul (qmul (qmul U (point ξ)) V) R ≐ qmul f V :=
    (qmul_congr (qmul_commutative _ _) (.eqRefl R)).eqTrans
      ((qmul_associative V (qmul U (point ξ)) R).eqTrans
        ((qmul_congr (.eqRefl V)
          ((qmul_associative U (point ξ) R).eqTrans
            ((qmul_congr (.eqRefl U) (qmul_commutative (point ξ) R)).eqTrans
              ((qmul_associative U R (point ξ)).eqSymm.eqTrans (qmul_congr twice (.eqRefl _)))))).eqTrans
          (qmul_commutative V f)))
  have terms : Γ ⊢[PRAAx] V ≐ sum termBody (succ (d+d)) v :=
    (power_expansion _ _ w (square_length d)).eqTrans
      (congrAp3 hornerF (terms_length (squareTable d) (d+d) w) (.eqRefl _) (.eqRefl qone))
  exact (qmul_congr (partial_kernel_table ξ z d hξ) (.eqRefl R)).eqTrans
    (factors.eqTrans ((qmul_congr (.eqRefl f) terms).eqTrans (sum_multiply termBody f _ v).eqSymm))

private theorem grid_row (S d z c j i : PTm n)
    (hξ : Γ ⊢[PRAAx] qnormSq (entry S i) ≐ fraction one one) :
    Γ ⊢[PRAAx] row gridBody i (succ (d+d)) (data S d z c j) ≐ observation (entry S i) d z c j := by
  let ξ := entry S i
  let w := argument ξ z
  let x := qmul c (power ξ j)
  let f := qmul (qadd x (point x)) (point ξ)
  let v := GaussianRationalPowerExpansion.data (squareTable d) (d+d) w
  have read : Γ ⊢[PRAAx] row gridBody i (succ (d+d)) (data S d z c j) ≐
      sum (multiplyBody termBody) (succ (d+d)) (pairT f v) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody gridBody) (multiplyBody termBody) _ _ _
      (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift (succ (d+d))) :: Γ.map Fm.shift
    let D := Syn.shift d
    let Z := Syn.shift z
    let C := Syn.shift c
    let J := Syn.shift j
    let I := Syn.shift i
    let T := Syn.shift S
    let q := entry T I
    let X := qmul C (power q J)
    let W := qmul (qadd X (point X)) (point q)
    let e : PTm (n+1) := var 0
    have lim : Δ ⊢[PRAAx] le e (D+D) :=
      Order.le_of_lt_succ (by
        simpa only [Δ, D, e, Syn.shift, ConciseIPRA.PTm.subst_succ, PTm.subst_add] using
          (Prf.hyp0 : Δ ⊢[PRAAx] lt e (Syn.shift (succ (d+d)))))
    let b := exponentCoefficient (squareTable D) (D+D) e
    let V := GaussianRationalPowerExpansion.data (squareTable D) (D+D) (argument q Z)
    have lhs := (row_entry (Γ := Δ) gridBody I e _).eqTrans (grid_at T D Z C J I e)
    have reorder : Δ ⊢[PRAAx] qmul W (qmul b (power (argument q Z) e)) ≐ readTerm q D Z C J e :=
      (qmul_shuffle (qadd X (point X)) (point q) b (power (argument q Z) e)).eqTrans
        (qmul_associative _ _ _)
    have rhs := (multiply_body_at (Γ := Δ) termBody W e V).eqTrans
      ((qmul_congr (.eqRefl W) ((term_body_at (squareTable D) (D+D) (argument q Z) e).eqTrans
        (qmul_congr (exponent_inside _ _ _ lim).eqSymm (.eqRefl _)))).eqTrans reorder)
    simpa only [Δ, ξ, w, x, f, v, D, Z, C, J, I, T, q, X, W, V, e, Syn.shift, subst_pairT,
      subst_data, subst_entry, subst_qmul, subst_qadd, subst_point, subst_power, subst_squareTable,
      GaussianRationalPowerExpansion.subst_data, argument, PTm.subst_add] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (observation_power_sum ξ d z c j hξ).eqSymm

/-- The sample loop in the literal orbit fold can be moved inside the
finite kernel degree loop without changing the Gaussian rational value. -/
theorem orbit_by_degree (a T d z c j : PTm n) :
    let S := samples a T
    let N := sampleCount a
    Γ ⊢[PRAAx] sum orbitBody N (data S d z c j) ≐ columnFirst gridBody N (succ (d+d)) (data S d z c j) := by
  let S := samples a T
  let N := sampleCount a
  let M := succ (d+d)
  have read : Γ ⊢[PRAAx] sum orbitBody N (data S d z c j) ≐ rowFirst gridBody N M (data S d z c j) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded orbitBody (rowSumBody gridBody) _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let A := Syn.shift a
    let B := Syn.shift T
    let D := Syn.shift d
    let Z := Syn.shift z
    let C := Syn.shift c
    let J := Syn.shift j
    let I : PTm (n+1) := var 0
    have hi : Δ ⊢[PRAAx] lt I (sampleCount A) := by
      simpa only [Δ, I, A, N, Syn.shift, subst_sampleCount] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt I (Syn.shift N))
    have unit := (orbit_entry_unit (rotation A B) (sampleCount A) I hi (rotation_unit A B)).andE₂
    have lhs := orbit_at (Γ := Δ) (samples A B) D Z C J I
    have rhs := (row_sum_at (Γ := Δ) gridBody I (succ (D+D)) (data (samples A B) D Z C J)).eqTrans
      (grid_row (samples A B) D Z C J I unit)
    simpa only [Δ, A, B, D, Z, C, J, I, S, M, Syn.shift, subst_samples, subst_data, subst_pairT,
      ConciseIPRA.PTm.subst_succ, PTm.subst_add] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (GaussianRationalFubini.fubini gridBody N M _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeGrid
