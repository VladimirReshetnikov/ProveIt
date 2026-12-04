import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskCircularPowerExpansion
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalOrbitMoments

/-! # Actual unit-circle sample rows from a rational rotation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalOrbitRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical qmul ofGaussian)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power subst_power power_canonical)
open GaussianRationalMetric (qnormSq)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalOrbitMoments (powerBody powerSum orbitMoment)
open CountedDiskCircularPowerExpansion (momentSum moment_at)
open ComplexLogarithmRemainder (oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orbitRows (z m : PTm n) : PTm n := sequence powerBody m z

ipra_subst orbitRows

theorem orbit_length (z m : PTm n) : Γ ⊢[PRAAx] length (orbitRows z m) ≐ m :=
  sequence_length _ _ _

theorem orbit_entry (z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (orbitRows z m) i ≐ power z i := by
  have read : inst2 powerBody i z = power z i := by
    simp only [powerBody, inst2, subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← read]
  exact sequence_decode powerBody hi

/-- Every original orbit observation is an exact rational unit. -/
theorem orbit_entry_unit (z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] canonical (entry (orbitRows z m) i) ⋏
      qnormSq (entry (orbitRows z m) i) ≐ fraction one one := by
  have read := orbit_entry z m i hi
  have hc := GaussianRationalHorner.canonical_congr read (power_canonical z i)
  have norm : Γ ⊢[PRAAx] qnormSq (entry (orbitRows z m) i) ≐ qnormSq (power z i) := by
    ipra_congr (qnormSq (var 0) : PTm 1) with [read]
  exact .andI hc (norm.eqTrans (GaussianRationalPowerAlgebra.unit_power z i hz))

/-- Read the actual table moment as the unnormalized rotation sum. -/
theorem orbit_row_sum (z m j : PTm n) : Γ ⊢[PRAAx]
    momentSum (orbitRows z m) m j ≐ powerSum (power z j) m := by
  let a := CountedDiskCircularPowerExpansion.momentBody
  let b := GaussianRationalOrbitMoments.momentBody
  have read : Γ ⊢[PRAAx] momentSum (orbitRows z m) m j ≐ GaussianRationalFiniteSum.sum b m (pairT z j) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded a b m (pairT (orbitRows z m) j) (pairT z j) ?_
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let Z := Syn.shift z
    let J := Syn.shift j
    let N := Syn.shift m
    have l : Δ ⊢[PRAAx] inst2 a (var 0) (pairT (orbitRows Z N) J) ≐ power (power Z (var 0)) J := by
      refine (moment_at (orbitRows Z N) (var 0) J).eqTrans ?_
      ipra_congr (power (var 0) (var 1) : PTm 2) with [orbit_entry Z N (var 0) Prf.hyp0, .eqRefl J]
    have r : Δ ⊢[PRAAx] inst2 b (var 0) (pairT Z J) ≐ power (power Z (var 0)) J := by
      simp only [b, GaussianRationalOrbitMoments.momentBody, inst2, subst_power, subst_fstT, subst_sndT,
        Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      ipra_congr (power (power (var 0) (var 1)) (var 2) : PTm 3)
        with [fst_pair _ _, .eqRefl _, snd_pair _ _]
    simpa only [Δ, Z, J, N, Syn.shift, subst_pairT, subst_orbitRows] using l.eqTrans r.eqSymm
  exact read.eqTrans (GaussianRationalOrbitMoments.moment_power_sum z m j)

/-- The finite degree moment of these actual stored rows is the
rotation moment with precisely the same numerical sample count. -/
theorem orbit_row_moment (z m j : PTm n) : Γ ⊢[PRAAx]
    qmul (ofGaussian oneCode m) (momentSum (orbitRows z m) m j) ≐ orbitMoment z m j :=
  qmul_congr (.eqRefl _) ((orbit_row_sum z m j).eqTrans
    (GaussianRationalOrbitMoments.moment_power_sum z m j).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalOrbitRows
