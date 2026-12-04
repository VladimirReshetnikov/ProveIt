import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronProperPowerCount
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums

/-! Discard the proper-power correction with a square-root count, at the
literal clocks of the sampled Euler average and of the sampled prime sum. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronPrimeAverageError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalBlockSums (filteredData maskBody selectedBody filtered_sum selected_body_at
  subst_filteredData mask_zero mask_kept)
open GaussianRationalFiniteSum (sum sum_congr_bounded)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qzero)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength subst_binaryLength binary_length_correct)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GeneratedExponentTables (count subst_count)
open RetainedPerronPrimeCutoff (properPowerBit properPowerBody properPowerSum proper_power_row_cases
  sampledPrimeSum sampled_average_against_prime_cutoff)
open RetainedPerronProperPowerCount (supportBody support_body_at proper_power_count)
open RetainedPrimePowerCoefficients (coefficientData subst_coefficientData coefficient_bound)
open RetainedPrimePowerEulerName (charClock clock subst_charClock subst_clock)
open RetainedRightPerronSmoothedAverage (sampledAverage)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem masked_row (q o c p j L : PTm n) :
    let x := coefficientData q o c p
    Γ ⊢[PRAAx] inst2 (maskBody supportBody properPowerBody) j (pairT L (pairT x x)) ≐
      inst2 properPowerBody j (pairT x x) := by
  let x := coefficientData q o c p
  have cases := proper_power_row_cases (Γ := Γ) q o c p j
  refine .orE cases ?_ ?_
  · let w := inst2 properPowerBody j (pairT x x)
    let Δ := ((properPowerBit j ≐ zero) ⋏ (w ≐ qzero)) :: Γ
    have off : Δ ⊢[PRAAx] inst2 supportBody j L ≐ zero := by
      rw [support_body_at]
      exact Prf.hyp0.andE₁
    exact (mask_zero supportBody properPowerBody L (pairT x x) j off).eqTrans Prf.hyp0.andE₂.eqSymm
  · apply mask_kept
    rw [support_body_at]
    exact .impI (succ_ne_zero (Prf.hyp1.andE₁.eqSymm.eqTrans Prf.hyp0))

private theorem filtered_proper_power_sum (s y q o L : PTm n) :
    let x := coefficientData q o (charClock s) (clock s)
    Γ ⊢[PRAAx] sum (selectedBody supportBody properPowerBody) (rank supportBody (succ y) L)
      (filteredData (succ y) L (pairT x x)) ≐ properPowerSum s y q o := by
  let x := coefficientData q o (charClock s) (clock s)
  refine (filtered_sum supportBody properPowerBody (succ y) L (pairT x x)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded (maskBody supportBody properPowerBody) properPowerBody
    (succ y) (pairT L (pairT x x)) (pairT x x) (.allI (.impI ?_))
  simpa only [x,Syn.shift,subst_pairT,subst_coefficientData,subst_charClock,subst_clock] using
    masked_row (Syn.shift q) (Syn.shift o) (charClock (Syn.shift s)) (clock (Syn.shift s)) (var 0) (Syn.shift L)

private theorem remainder_row_bound (s j y q o : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hj : Γ ⊢[PRAAx] le j y) :
    let x := coefficientData q o (charClock s) (clock s)
    Γ ⊢[PRAAx] bounded (inst2 properPowerBody j (pairT x x)) (num 65*binaryLength y) (num 64) := by
  have cases := proper_power_row_cases (Γ := Γ) q o (charClock s) (clock s) j
  refine .orE cases ?_ ?_
  · exact bound_congr Prf.hyp0.andE₂.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianMonicResidualRadius.zero_bounded _ _ (Common.one_le_succ (num 63)))
  · exact bound_congr Prf.hyp0.andE₂.andE₁.eqSymm (.eqRefl _) (.eqRefl _)
      (coefficient_bound q o (charClock s) (clock s) j y hq.wk ho.wk (le_add_left _ _) hj.wk)

private theorem selected_proper_power_bound (s y q o L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let x := coefficientData q o (charClock s) (clock s)
    Γ ⊢[PRAAx] bounded (sum (selectedBody supportBody properPowerBody) (rank supportBody (succ y) L)
      (filteredData (succ y) L (pairT x x))) ((rank supportBody (succ y) L)*(num 65*binaryLength y)) (num 64) := by
  let x := coefficientData q o (charClock s) (clock s)
  refine uniform_sum_bound _ _ _ _ _ (Common.one_le_succ (num 63)) (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let P := succ (sh y)
  let I := lt i (rank supportBody P (sh L))
  let Δ := I :: Γ.map Fm.shift
  let j := sel supportBody i P (sh L)
  let a := coefficientData (sh q) (sh o) (charClock (sh s)) (clock (sh s))
  have hi : Δ ⊢[PRAAx] lt i (rank supportBody P (sh L)) := Prf.hyp0
  have hj : Δ ⊢[PRAAx] le j (sh y) := Order.le_of_lt_succ (sel_spec supportBody hi).andE₁
  have hh : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk (ψ := I)
  have bound := remainder_row_bound (Γ := Δ) (sh s) j (sh y) (sh q) (sh o)
    (Order.shift_one_le hq).wk hh hj
  have read := selected_body_at (Γ := Δ) supportBody properPowerBody P (sh L) (pairT a a) i
  simpa only [sh,x,a,P,Δ,I,i,Syn.shift,subst_filteredData,subst_pairT,subst_coefficientData,subst_charClock,
    subst_clock,PTm.subst_succ,PTm.subst_mul,PTm.subst_num,subst_binaryLength,PTm.subst_zero,rank,subst_ap2] using
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) bound

/-- The proper-power remainder costs one coefficient modulus for
each element of a bounded rectangle of possible base/exponent pairs. -/
theorem proper_power_sum_bound (s y q o r L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hr : Γ ⊢[PRAAx] lt y (succ r*succ r))
    (hL : Γ ⊢[PRAAx] lt y (pw two (succ L))) :
    Γ ⊢[PRAAx] bounded (properPowerSum s y q o)
      ((succ (succ r*succ L))*(num 65*binaryLength y)) (num 64) := by
  have raw := bound_congr (filtered_proper_power_sum s y q o L) (.eqRefl _) (.eqRefl _)
    (selected_proper_power_bound s y q o L hq ho)
  have cap := mul_le_mul_right (num 65*binaryLength y) (proper_power_count y r L hr hL)
  have D : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  exact bounded_radius_mono _ _ _ _ _ D D (mul_le_mul_right (num 64) cap) raw

private theorem binary_length_successor_bound (y : PTm n) : Γ ⊢[PRAAx] lt y (pw two (succ (binaryLength y))) := by
  let L := binaryLength y
  have step : Γ ⊢[PRAAx] pw two (succ L) ≐ unit L+unit L :=
    (pw_succ two L).eqTrans (by unfold unit; ipra_ring)
  exact lt_of_le_of_lt (binary_length_correct y).andE₁
    (le_congr (succ_eq_add_one (unit L)).eqSymm step.eqSymm (add_le_add_left (unit L) (unit_positive L)))

/-- The actual sampled average and raw log-weighted prime sum differ
only by the original one-sided ramp and the effective proper-power tail. -/
theorem sampled_average_against_literal_primes (s y h q o : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hh : Γ ⊢[PRAAx] le one h) :
    let r := isqrt y
    let L := binaryLength y
    Γ ⊢[PRAAx] distanceBounded (sampledAverage s y h q o) (sampledPrimeSum s y q o)
      (h*(num 65*binaryLength (y+h))+(succ (succ r*succ L))*(num 65*L)) (num 64) := by
  have hr : Γ ⊢[PRAAx] lt y (succ (isqrt y)*succ (isqrt y)) :=
    lt_congr (.eqRefl _) ((congrMul (succ_eq_add_one _) (succ_eq_add_one _)).eqSymm)
      (LeanProofs.IPRA.lt_isqrt_succ_sq y)
  exact sampled_average_against_prime_cutoff s y h q o _ hq ho hh
    (proper_power_sum_bound s y q o (isqrt y) (binaryLength y) hq ho hr (binary_length_successor_bound y))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronPrimeAverageError
