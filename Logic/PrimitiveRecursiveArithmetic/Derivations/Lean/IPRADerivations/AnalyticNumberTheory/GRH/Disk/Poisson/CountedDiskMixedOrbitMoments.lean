import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskRationalOrbitRows
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskCircularMeanError
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalDyadicOrbit

/-! # Mixed Fourier moments of the actual rational orbit -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMixedOrbitMoments

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (qone power power_canonical bound_congr)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalConjugation
  (point point_mul point_involution_canonical point_congr point_bound)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (power_add unit_power qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDyadicOrbit (rotation rotation_unit degree_sum)
open GaussianBalancedRadiusSyntax (unit unit_positive)
open CountedDiskRationalOrbitRows (orbitRows orbit_entry_unit orbit_row_sum subst_orbitRows)
open CountedDiskCircularPowerExpansion (momentSum momentBody moment_at)
open CountedDiskCircularMeanError (zeroth_sum)
open GaussianRationalNaturalScale (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mixedPower (z j k : PTm n) : PTm n := qmul (power z j) (point (power z k))
ipra_subst mixedPower

/-- The shared positive and conjugated powers cancel at a unit orbit point. -/
theorem mixed_power_left (z j k : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] mixedPower z (j+k) k ≐ power z j := by
  let p := power z j
  let q := power z k
  have unit : Γ ⊢[PRAAx] qmul q (point q) ≐ qone :=
    (GaussianRationalNormSquareTransport.actual_squared_norm q).eqTrans
      ((RationalGaussianEmbedding.embed_congr (unit_power z k hz)).eqTrans RationalGaussianEmbedding.embed_one)
  exact (qmul_congr (power_add z j k) (.eqRefl (point q))).eqTrans
    ((qmul_associative p q (point q)).eqTrans
      ((qmul_congr (.eqRefl p) unit).eqTrans (qmul_one_right p (power_canonical z j))))

/-- The negative frequency has the conjugated value of the positive one. -/
theorem mixed_power_right (z j k : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] mixedPower z k (j+k) ≐ point (power z j) := by
  have swap : Γ ⊢[PRAAx] point (mixedPower z (j+k) k) ≐ mixedPower z k (j+k) :=
    (point_mul _ _).eqTrans
      ((qmul_congr (.eqRefl _) (point_involution_canonical _ (power_canonical z k))).eqTrans
        (qmul_commutative _ _))
  exact swap.eqSymm.eqTrans (point_congr (mixed_power_left z j k hz))

def mixedBody : PTm 2 :=
  mixedPower (entry (fstT (var 1)) (var 0)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def mixedSum (S m j k : PTm n) : PTm n := sum mixedBody m (pairT S (pairT j k))
ipra_subst mixedSum

theorem mixed_at (S i j k : PTm n) : Γ ⊢[PRAAx]
    inst2 mixedBody i (pairT S (pairT j k)) ≐ mixedPower (entry S i) j k := by
  simp only [mixedBody, inst2, subst_mixedPower, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pair := snd_pair (Γ := Γ) S (pairT j k)
  ipra_congr (mixedPower (entry (var 0) (var 1)) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _, .eqRefl i, pair.fstE, pair.sndE]

private theorem shifted_unit_row (z m : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
      qnormSq (entry (orbitRows (Syn.shift z) (Syn.shift m)) (var 0)) ≐ fraction one one := by
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have unitZ : Δ ⊢[PRAAx] qnormSq (Syn.shift z) ≐ fraction one one := by
    simpa only [Syn.shift, GaussianRationalMetric.subst_qnormSq, GaussianEuclideanDistanceName.subst_fraction,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using (Order.shift_eq hz).wk
  exact (orbit_entry_unit _ _ _ Prf.hyp0 unitZ).andE₂

theorem orbit_mixed_sum_left (z m j k : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] mixedSum (orbitRows z m) m (j+k) k ≐ momentSum (orbitRows z m) m j := by
  refine GaussianRationalFiniteSum.sum_congr_bounded mixedBody momentBody m _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let Z := Syn.shift z
  let N := Syn.shift m
  let S := orbitRows Z N
  let J := Syn.shift j
  let K := Syn.shift k
  have unitRow := shifted_unit_row z m hz
  have read := (mixed_at S (var 0) (J+K) K).eqTrans
    ((mixed_power_left (entry S (var 0)) J K unitRow).eqTrans (moment_at S (var 0) J).eqSymm)
  simpa only [Δ, S, Z, N, J, K, Syn.shift, subst_pairT, subst_orbitRows,
    PTm.subst_add] using read

theorem orbit_mixed_sum_right (z m j k : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] mixedSum (orbitRows z m) m k (j+k) ≐ point (momentSum (orbitRows z m) m j) := by
  have h : Γ ⊢[PRAAx] mixedSum (orbitRows z m) m k (j+k) ≐
      sum (pointBody momentBody) m (pairT (orbitRows z m) j) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded mixedBody (pointBody momentBody) m _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let Z := Syn.shift z
    let N := Syn.shift m
    let S := orbitRows Z N
    let J := Syn.shift j
    let K := Syn.shift k
    have unitRow := shifted_unit_row z m hz
    have target : Δ ⊢[PRAAx] inst2 (pointBody momentBody) (var 0) (pairT S J) ≐
        point (power (entry S (var 0)) J) := by
      rw [point_body_at]
      exact point_congr (moment_at S (var 0) J)
    have read := (mixed_at S (var 0) K (J+K)).eqTrans
      ((mixed_power_right (entry S (var 0)) J K unitRow).eqTrans target.eqSymm)
    simpa only [Δ, S, Z, N, J, K, Syn.shift, subst_pairT, subst_orbitRows,
      PTm.subst_add] using read
  exact h.eqTrans (point_sum momentBody m (pairT (orbitRows z m) j)).eqSymm

/-- Equal frequencies contribute exactly the number of orbit rows. -/
theorem orbit_mixed_diagonal (z m k : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] mixedSum (orbitRows z m) m k k ≐ naturalPoint m := by
  let S := orbitRows z m
  have atZero : Γ ⊢[PRAAx] mixedSum S m (zero+k) k ≐ mixedSum S m k k := by
    ipra_congr (mixedSum (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl S, .eqRefl m, zero_add k, .eqRefl k]
  exact atZero.eqSymm.eqTrans ((orbit_mixed_sum_left z m zero k hz).eqTrans (zeroth_sum S m))

/-- Either sign of a nonzero frequency obeys the same paid dyadic moment bound. -/
theorem dyadic_mixed_bounds (a T j k : PTm n) (hj : Γ ⊢[PRAAx] le one j)
    (hjm : Γ ⊢[PRAAx] lt j (unit (succ a)))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] bounded (mixedSum (orbitRows (rotation a T) (unit (succ a))) (unit (succ a)) (j+k) k)
        (num 8*unit a*unit a*unit a) (unit T) ⋏
      bounded (mixedSum (orbitRows (rotation a T) (unit (succ a))) (unit (succ a)) k (j+k))
        (num 8*unit a*unit a*unit a) (unit T) := by
  let z := rotation a T
  let N := unit (succ a)
  have ordinary := bound_congr (orbit_row_sum z N j).eqSymm (.eqRefl _) (.eqRefl _) (degree_sum a T j hj hjm hf)
  have hz := rotation_unit (Γ := Γ) a T
  exact .andI
    (bound_congr (orbit_mixed_sum_left z N j k hz).eqSymm (.eqRefl _) (.eqRefl _) ordinary)
    (bound_congr (orbit_mixed_sum_right z N j k hz).eqSymm (.eqRefl _) (.eqRefl _)
      (point_bound _ _ _ (unit_positive T) ordinary))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMixedOrbitMoments
