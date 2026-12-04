import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.GeneratedChangedLevelTaylorReading
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerObservationTable

/-!
# The actual Euler correction and the two scheduled grid values

The correction table is computed at the original principal slot or
retained packet. The inflated slot is computed by the verified packet
lift. Both Taylor samples and all local observations refer to one
literal report vertex.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedChangedLevelEulerGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardGaussian (readGaussian)
open GeneratedChangedLevelTaylorReading (reportVertex changed_nonprincipal_vertex_error changed_principal_vertex_error)
open GeneratedVertexNormSamples (vertexValues)
open GeneratedExponentTables (block count)
open ChangedLevelExponentPacket (changedIndex)
open InflatedReportBoxMargin (regularizedFactor)
open GaussianEulerCorrectionUnitSamples (unitCorrection)
open LocalEulerObservationTable (principalTable principalTable_error retainedTable retainedTable_error)
open NonprincipalExponentCoefficient (TableMatches)
open QuarticTaylorApproximation (anchor innerRadius)

variable {n : ℕ}

private theorem local_precision_payment {s : ℕ} (hs : 4 ≤ s) :
    (1 / 2 : ℝ)^s ≤ 1 / 16 :=
  (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hs).trans_eq (by norm_num)

/-- Correct the actual inflated retained value using the actual local
Euler observations from the source packet. -/
theorem retained_grid_error (q Q J K k l S H i j r s : PTm n) (a : Fin n → ℕ)
    [NeZero (termValue q a)] [NeZero (termValue Q a)]
    (χ : DirichletCharacter ℂ (termValue q a)) (hc : χ ≠ 1)
    (hdiv : termValue q a ∣ termValue Q a) (hS : 0 < termValue S a)
    (hr : termValue r a < termValue (count q) a)
    (hm : let packet := entry (block q) r; TableMatches (sndT packet) q (fstT packet) a χ)
    (hi : termValue i a ≤ 4 * termValue S a) (hj : termValue j a ≤ 2 * termValue H a * termValue S a)
    (hJ : ‖reportVertex S H i j a - (anchor (termValue J a) : ℂ)‖ ≤ innerRadius (termValue J a))
    (hK : ‖reportVertex S H i j a - (anchor (termValue K a) : ℂ)‖ ≤ innerRadius (termValue K a))
    (hz : (1 / 8 : ℝ) ≤ (reportVertex S H i j a).re) (hs : 4 ≤ termValue s a) :
    ‖readGaussian (entry (vertexValues Q K l S H i j) (succ (changedIndex q Q r))) a -
      readGaussian (entry (vertexValues q J k S H i j) (succ r)) a *
        readGaussian (unitCorrection Q (retainedTable q r s Q S H i j)) a‖ ≤
      (1 / 2 : ℝ)^(termValue l a) +
        ‖regularizedFactor χ (reportVertex S H i j a)‖ *
          (((termValue Q a).primeFactors.card : ℝ) * (1 / 2 : ℝ)^(termValue s a) * termValue Q a) +
        (1 / 2 : ℝ)^(termValue k a) * termValue Q a := by
  refine changed_nonprincipal_vertex_error q Q J K k l S H i j r (retainedTable q r s Q S H i j)
    a χ hc hdiv hS hr hm hJ hK hz (by positivity) (local_precision_payment hs) ?_
  intro p hp
  exact retainedTable_error q r s Q S H i j a p (Nat.pos_of_ne_zero (NeZero.ne _)) hr
    (Nat.prime_of_mem_primeFactors hp).pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.dvd_of_mem_primeFactors hp)) hS hi hj χ hm

/-- Correct the actual inflated principal value with the separately
computed principal Euler samples. -/
theorem principal_grid_error (q Q J K k l S H i j s : PTm n) (a : Fin n → ℕ)
    [NeZero (termValue q a)] [NeZero (termValue Q a)]
    (hdiv : termValue q a ∣ termValue Q a) (hS : 0 < termValue S a)
    (hi : termValue i a ≤ 4 * termValue S a) (hj : termValue j a ≤ 2 * termValue H a * termValue S a)
    (hJ : ‖reportVertex S H i j a - (anchor (termValue J a) : ℂ)‖ ≤ innerRadius (termValue J a))
    (hK : ‖reportVertex S H i j a - (anchor (termValue K a) : ℂ)‖ ≤ innerRadius (termValue K a))
    (hz : (1 / 8 : ℝ) ≤ (reportVertex S H i j a).re) (hs : 4 ≤ termValue s a) :
    ‖readGaussian (entry (vertexValues Q K l S H i j) zero) a -
      readGaussian (entry (vertexValues q J k S H i j) zero) a *
        readGaussian (unitCorrection Q (principalTable q s Q S H i j)) a‖ ≤
      (1 / 2 : ℝ)^(termValue l a) +
        ‖regularizedFactor (1 : DirichletCharacter ℂ (termValue q a)) (reportVertex S H i j a)‖ *
          (((termValue Q a).primeFactors.card : ℝ) * (1 / 2 : ℝ)^(termValue s a) * termValue Q a) +
        (1 / 2 : ℝ)^(termValue k a) * termValue Q a := by
  refine changed_principal_vertex_error q Q J K k l S H i j (principalTable q s Q S H i j)
    a hdiv hS hJ hK hz (by positivity) (local_precision_payment hs) ?_
  intro p hp
  exact principalTable_error q s Q S H i j a p (Nat.pos_of_ne_zero (NeZero.ne _))
    (Nat.prime_of_mem_primeFactors hp).pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.dvd_of_mem_primeFactors hp)) hS hi hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedChangedLevelEulerGrid
