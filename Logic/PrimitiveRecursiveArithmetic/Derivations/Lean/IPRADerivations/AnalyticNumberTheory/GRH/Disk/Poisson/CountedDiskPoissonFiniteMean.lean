import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonReflectedMean

/-! # Reproduction by the actual finite Poisson kernel

The circle rows use the same finite rational kernel program that
approximates the cleared Poisson coefficient. The geometric half
contributes the target monomial and the reflected positive degrees
contribute only the controlled finite-circle error.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonFiniteMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul qadd qzero subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power powerF subst_power)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (rowSumBody row_sum_at)
open GaussianBalancedRadiusSyntax (unit unit_positive)
open GaussianRootSchedule (binary_length_correct)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianReconstructionRoots (distance_zero_iff)
open CountedDiskPoissonSeries (finiteValue subst_finiteValue)
open CountedDiskPoissonGeometricMean (gridData subst_gridData evaluationBody evaluation_at geometricSum)
open CountedDiskPoissonGeometricError
  (geometricMean geometric_mean_error samples sampleCount momentError precision)
open CountedDiskPoissonReflectedMean (rowTail reflectedSum reflected_sum_bound finite_value_halves)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernelBody : PTm 2 :=
  qmul (power (entry (fstT (sndT (var 1))) (var 0)) (sndT (sndT (sndT (var 1)))))
    (finiteValue (qmul (fstT (sndT (sndT (var 1)))) (point (entry (fstT (sndT (var 1))) (var 0))))
      (succ (fstT (var 1))))

theorem kernel_at (S w e M i : PTm n) : Γ ⊢[PRAAx]
    inst2 kernelBody i (pairT M (gridData S w e)) ≐
      qmul (power (entry S i) e) (finiteValue (qmul w (point (entry S i))) (succ M)) := by
  simp only [kernelBody, gridData, inst2, subst_qmul, subst_power, subst_finiteValue, subst_entry, subst_point,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ConciseIPRA.PTm.subst_succ]
  let tail := snd_pair (Γ := Γ) M (gridData S w e)
  let rest := tail.sndE
  have sample : Γ ⊢[PRAAx] entry (fstT (sndT (pairT M (pairT S (pairT w e))))) i ≐ entry S i :=
    LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr tail.fstE (.eqRefl i)
  have arg : Γ ⊢[PRAAx]
      qmul (fstT (sndT (sndT (pairT M (pairT S (pairT w e))))))
        (point (entry (fstT (sndT (pairT M (pairT S (pairT w e))))) i)) ≐ qmul w (point (entry S i)) :=
    qmul_congr rest.fstE (point_congr sample)
  have value : Γ ⊢[PRAAx]
      finiteValue (qmul (fstT (sndT (sndT (pairT M (pairT S (pairT w e))))))
        (point (entry (fstT (sndT (pairT M (pairT S (pairT w e))))) i)))
        (succ (fstT (pairT M (pairT S (pairT w e))))) ≐
      finiteValue (qmul w (point (entry S i))) (succ M) := by
    ipra_congr (finiteValue (var 0) (var 1) : PTm 2)
      with [arg, congrSucc (fst_pair _ _)]
  exact qmul_congr (congrAp2 powerF rest.sndE sample) value

private def geometricBody : PTm 2 :=
  inst2 evaluationBody (var 0) (pairT (succ (fstT (var 1))) (sndT (var 1)))

private theorem geometric_at (S w e M i : PTm n) : Γ ⊢[PRAAx]
    inst2 geometricBody i (pairT M (gridData S w e)) ≐
      inst2 evaluationBody i (pairT (succ M) (gridData S w e)) := by
  have read :
      inst2 geometricBody i (pairT M (gridData S w e)) =
        inst2 evaluationBody i
          (pairT (succ (fstT (pairT M (gridData S w e)))) (sndT (pairT M (gridData S w e)))) := by
    simp only [geometricBody, inst2, Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  rw [read]
  exact congrInst2 evaluationBody (.eqRefl _)
    (congrPairT (congrSucc (fst_pair _ _)) (snd_pair _ _))

def finiteSum (S w e N M : PTm n) : PTm n :=
  sum kernelBody N (pairT M (gridData S w e))

theorem finite_sum_halves (S w e N M : PTm n) : Γ ⊢[PRAAx]
    finiteSum S w e N M ≐ qadd (geometricSum S w e N (succ M)) (reflectedSum S w e N M) := by
  let b := rowSumBody CountedDiskPoissonReflectedMean.gridBody
  let x := pairT M (gridData S w e)
  have read : Γ ⊢[PRAAx] finiteSum S w e N M ≐ sum (GaussianRationalFiniteSum.addBody geometricBody b) N x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded kernelBody (GaussianRationalFiniteSum.addBody geometricBody b)
      N x x (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let T := Syn.shift S
    let W := Syn.shift w
    let E := Syn.shift e
    let L := Syn.shift M
    let I : PTm (n+1) := var 0
    let z := qmul W (point (entry T I))
    let v := power (entry T I) E
    have left : Δ ⊢[PRAAx] inst2 geometricBody I (pairT L (gridData T W E)) ≐ qmul v (GaussianRationalOrbitMoments.powerSum z (succ L)) :=
      (geometric_at T W E L I).eqTrans (evaluation_at T W E (succ L) I)
    have right : Δ ⊢[PRAAx] inst2 b I (pairT L (gridData T W E)) ≐ qmul v (rowTail z L) :=
      (row_sum_at CountedDiskPoissonReflectedMean.gridBody I L _).eqTrans
        (CountedDiskPoissonReflectedMean.grid_row T W E I L)
    have both : Δ ⊢[PRAAx] inst2 kernelBody I (pairT L (gridData T W E)) ≐
        qadd (inst2 geometricBody I (pairT L (gridData T W E))) (inst2 b I (pairT L (gridData T W E))) :=
      (kernel_at T W E L I).eqTrans ((qmul_congr (.eqRefl v) (finite_value_halves z L)).eqTrans
        ((qmul_add _ _ _).eqTrans (qadd_congr left.eqSymm right.eqSymm)))
    simpa only [Δ, x, I, T, W, E, L, Syn.shift, subst_pairT, subst_gridData, GaussianRationalFiniteSum.inst2_addBody] using both
  have positivePart : Γ ⊢[PRAAx] sum geometricBody N x ≐ geometricSum S w e N (succ M) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded geometricBody evaluationBody N x _ (.allI (.impI ?_))
    simpa only [x, Syn.shift, subst_pairT, subst_gridData, ConciseIPRA.PTm.subst_succ] using
      (geometric_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
        (Syn.shift S) (Syn.shift w) (Syn.shift e) (Syn.shift M) (var 0))
  exact read.eqTrans ((GaussianRationalFiniteSum.sum_add geometricBody b N x).eqTrans (qadd_congr positivePart (.eqRefl _)))

def finiteMean (a T w e M : PTm n) : PTm n :=
  qmul (inversePoint (sampleCount a)) (finiteSum (samples a T) w e (sampleCount a) M)

theorem finite_mean_error (a T w e M : PTm n) (hw : Γ ⊢[PRAAx] bounded w one one)
    (he : Γ ⊢[PRAAx] lt e (succ M)) (hM : Γ ⊢[PRAAx] lt (e+M) (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] distanceBounded (finiteMean a T w e M) (power w e)
      ((succ M+M)*momentError a) (sampleCount a*unit T) := by
  let S := samples a T
  let N := sampleCount a
  let c := inversePoint N
  let r := qmul c (reflectedSum S w e N M)
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  have hT : Γ ⊢[PRAAx] le one (unit T) := unit_positive _
  have hD : Γ ⊢[PRAAx] le one (N*unit T) := GaussianRationalHorner.positive_product _ _ hN hT
  have read : Γ ⊢[PRAAx] finiteMean a T w e M ≐ qadd (geometricMean a T w e (succ M)) r :=
    (qmul_congr (.eqRefl c) (finite_sum_halves S w e N M)).eqTrans (qmul_add _ _ _)
  have size : Γ ⊢[PRAAx] le (succ M) N := lt_of_le_of_lt (le_add_left M e) hM
  have hp := geometric_mean_error a T w e (succ M) hw he size hf
  have hn : Γ ⊢[PRAAx] distanceBounded r qzero (M*momentError a) (N*unit T) :=
    (distance_zero_iff _ _ _ hD).iffMpr
      (GaussianRationalDivisionByNatural.division_bound _ _ _ _ hN hT (reflected_sum_bound a T w e M hw hM hf))
  exact distance_congr read.eqSymm
    (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalReciprocal.power_canonical w e))
    (by ipra_ring) (.eqRefl _)
    (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD hp hn)

/-- The actual finite Poisson circle mean reproduces a monomial to a
computed dyadic error on the prescribed rational rotation. -/
theorem paid_finite_mean (a w e M k : PTm n) (hw : Γ ⊢[PRAAx] bounded w one one)
    (he : Γ ⊢[PRAAx] lt e (succ M)) (hM : Γ ⊢[PRAAx] lt (e+M) (sampleCount a)) :
    Γ ⊢[PRAAx] distanceBounded (finiteMean a (precision a (succ M+M) k) w e M)
      (power w e) one (unit k) := by
  let A := num 4*unit a*unit a
  let C := ((succ M+M)*momentError a)*unit k
  let T := precision a (succ M+M) k
  let N := sampleCount a
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  have hT : Γ ⊢[PRAAx] le one (unit T) := unit_positive T
  have large : Γ ⊢[PRAAx] le (A+C) (unit T) := (binary_length_correct (A+C)).andE₁
  have hA : Γ ⊢[PRAAx] le A (unit T) := le_trans (le_add_right A C) large
  have hC : Γ ⊢[PRAAx] le C (N*unit T) :=
    le_trans (le_trans (le_add_left C A) large)
      (le_congr (one_mul (unit T)) (.eqRefl _) (mul_le_mul_right (unit T) hN))
  exact distance_radius_mono _ _ _ _ _ _
    (GaussianRationalHorner.positive_product _ _ hN hT) (unit_positive k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm hC) (finite_mean_error a T w e M hw he hM hA)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonFiniteMean
