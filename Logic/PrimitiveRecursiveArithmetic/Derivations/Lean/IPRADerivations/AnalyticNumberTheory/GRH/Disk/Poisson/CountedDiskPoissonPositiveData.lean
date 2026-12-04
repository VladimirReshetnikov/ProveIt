import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonKernelMean
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity

/-! # The positive-data Poisson inequality on the actual rational circle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonPositiveData

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum term termwiseLE sum_monotone)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalSupMetric (numeratorOf)
open CountedDiskPoissonArithmetic (kernel rational_kernel_bounds)
open CountedDiskPoissonKernelMean (circle circle_norm subst_circle subst_kernel)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskRationalOrbitRows (orbit_entry_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valuesBody : PTm 2 := entry (var 1) (var 0)
def data (S X v : PTm n) : PTm n := pairT S (pairT X v)
ipra_subst data

def weightedBody : PTm 2 :=
  multiply (entry (fstT (sndT (var 1))) (var 0))
    (kernel (circle (entry (fstT (var 1)) (var 0))) (sndT (sndT (var 1))))

private theorem weighted_at (S X v i : PTm n) : Γ ⊢[PRAAx]
    term weightedBody i (data S X v) ≐ multiply (entry X i) (kernel (circle (entry S i)) v) := by
  simp only [term, weightedBody, data, inst2, subst_multiply, subst_entry, subst_kernel, subst_circle,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let tail := snd_pair (Γ := Γ) S (pairT X v)
  have point : Γ ⊢[PRAAx] kernel (circle (entry (fstT (pairT S (pairT X v))) i))
      (sndT (sndT (pairT S (pairT X v)))) ≐ kernel (circle (entry S i)) v := by
    ipra_congr (kernel (circle (var 0)) (var 1) : PTm 2)
      with [entry_congr (fst_pair _ _) (.eqRefl i), tail.sndE]
  exact RationalAlgebra.multiply_congr (entry_congr tail.fstE (.eqRefl i)) point

/-- Nonnegative supplied values on the actual computed orbit. -/
def nonnegativeRows (X N : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
      le (numeratorOf (entry (Syn.shift X) (var 0))).neg (numeratorOf (entry (Syn.shift X) (var 0))).pos)

ipra_subst nonnegativeRows [RationalSupMetric.numeratorOf, Syn.subst_shift, Syn.shift_subst]

def weightedSum (a T X v : PTm n) : PTm n :=
  sum weightedBody (sampleCount a) (data (samples a T) X v)

/-- The exact rational Poisson weighted fold of nonnegative data is
at most thirteen times the unweighted fold on the same orbit. -/
theorem weighted_sum_upper (a T X v : PTm n) (hv : Γ ⊢[PRAAx] bounded v (num 12) one)
    (hX : Γ ⊢[PRAAx] nonnegativeRows X (sampleCount a)) :
    Γ ⊢[PRAAx] rationalLE (weightedSum a T X v)
      (multiply (fraction (num 13) one) (sum valuesBody (sampleCount a) X)) := by
  let N := sampleCount a
  let S := samples a T
  let c : PTm n := fraction (num 13) one
  have rows : Γ ⊢[PRAAx] termwiseLE weightedBody (scaledBody valuesBody) N (data S X v) (pairT c X) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let A := Syn.shift a
    let B := Syn.shift T
    let V := Syn.shift v
    let X' := Syn.shift X
    let i : PTm (n+1) := var 0
    let ξ := entry (samples A B) i
    let f := entry X' i
    have range : Δ ⊢[PRAAx] lt i (sampleCount A) := by
      simpa only [Δ, i, A, N, Syn.shift, subst_sampleCount] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N))
    have vb : Δ ⊢[PRAAx] bounded V (num 12) one := by
      simpa only [V, Fm.shift, Syn.shift, subst_bounded, PTm.subst_num,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hv.shift.wk
    have shifted : Γ.map Fm.shift ⊢[PRAAx] nonnegativeRows X' (Syn.shift N) := by
      simpa only [X', Fm.shift, Syn.shift, subst_nonnegativeRows] using hX.shift
    have rules : Δ ⊢[PRAAx] lt i (Syn.shift N) ⟶ le (numeratorOf f).neg (numeratorOf f).pos := by
      simpa only [nonnegativeRows, Fm.subst_imp, subst_lt, subst_le, RationalSupMetric.numeratorOf,
        subst_entry, subst_fstT, subst_sndT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, f] using
        (shifted.allE i).wk
    have pos : Δ ⊢[PRAAx] le (numeratorOf f).neg (numeratorOf f).pos := .impE rules Prf.hyp0
    have unit : Δ ⊢[PRAAx] GaussianRationalMetric.qnormSq ξ ≐ fraction one one :=
      (orbit_entry_unit (rotation A B) (sampleCount A) i range (rotation_unit A B)).andE₂
    have bound := (rational_kernel_bounds (circle ξ) V (circle_norm ξ unit) vb).andE₂
    have right : Δ ⊢[PRAAx] term (scaledBody valuesBody) i (pairT (fraction (num 13) one) X') ≐
        multiply f (fraction (num 13) one) :=
      by
        have readValue : term valuesBody i X' = f := by simp [term, valuesBody, inst2, f]
        have readScale := scaled_term (Γ := Δ) valuesBody i (fraction (num 13) one) X'
        rw [readValue] at readScale
        exact readScale.eqTrans (RationalAlgebra.multiply_commutative _ _)
    have read := rationalLE_congr (weighted_at (samples A B) X' V i).eqSymm right.eqSymm
      (RationalArithmetic.multiply_monotone f _ _ pos bound)
    simpa only [Δ, N, S, c, A, B, V, X', i, Syn.shift, subst_data, subst_samples, subst_pairT,
      subst_fraction, PTm.subst_num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using read
  exact rationalLE_congr (.eqRefl _) (sum_homogeneous valuesBody N c X) (sum_monotone _ _ _ _ _ rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonPositiveData
