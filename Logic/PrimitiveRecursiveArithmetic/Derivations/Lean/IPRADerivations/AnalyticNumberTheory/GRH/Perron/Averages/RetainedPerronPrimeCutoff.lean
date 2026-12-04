import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedRightPerronSmoothedAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPrimePowerCoefficients
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder

/-! Read the smoothed Euler sample against the literal prime cutoff at
the same character and logarithm clocks, and isolate proper prime powers. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronPrimeCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP isP_of_prime prime_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_isP)
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open ChangedLevelCharacterSamples (sample subst_sample)
open ComplexPhase (logSample subst_logSample)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul qmul_canonical qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero natural_point_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qsub_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open RetainedPrimeAverageUnsmoothing (average_distance cutoff)
open RetainedPrimePowerCoefficients (base exponent indicator indicator_support coefficient coefficient_at_power
  coefficient_body_at coefficientBody coefficientData coefficient_canonical coefficient_inactive subst_coefficient
  window_coefficients_bounded subst_indicator)
open RetainedPrimePowerEulerName (charClock clock)
open RetainedRightPerronSmoothedAverage (sampledAverage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The ordinary prime term with the same literal raw character and
harmonic logarithm observations as the prime-power coefficient. -/
def primeCoefficient (q o c p j : PTm n) : PTm n :=
  qmul (naturalPoint (isP j)) (qmul (sample q o c j) (logSample p j))

ipra_subst primeCoefficient [subst_naturalPoint,subst_isP,subst_sample,subst_logSample]

def primeBody : PTm 2 :=
  let r := sndT (var 1)
  let a := sndT r
  primeCoefficient (fstT (var 1)) (fstT r) (fstT a) (sndT a) (var 0)

/-- Sum over the literal indices 0 through y with the prime mask. -/
def sampledPrimeSum (s y q o : PTm n) : PTm n :=
  cutoff primeBody y (coefficientData q o (charClock s) (clock s))

def properPowerBit (j : PTm n) : PTm n := indicator j*monus one (isP j)

ipra_subst properPowerBit [subst_indicator,subst_isP,one]

def properPowerBody : PTm 2 := differenceBody coefficientBody primeBody

def properPowerSum (s y q o : PTm n) : PTm n :=
  let x := coefficientData q o (charClock s) (clock s)
  sum properPowerBody (succ y) (pairT x x)

theorem prime_body_at (q o c p j : PTm n) :
    Γ ⊢[PRAAx] inst2 primeBody j (coefficientData q o c p) ≐ primeCoefficient q o c p j := by
  let x := coefficientData q o c p
  have qr : Γ ⊢[PRAAx] fstT x ≐ q := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT x ≐ pairT o (pairT c p) := snd_pair _ _
  have a : Γ ⊢[PRAAx] sndT (sndT x) ≐ pairT c p := (congrSnd r).eqTrans (snd_pair _ _)
  simp only [inst2,primeBody,subst_primeCoefficient,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (primeCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [qr,(congrFst r).eqTrans (fst_pair _ _),(congrFst a).eqTrans (fst_pair _ _),
      (congrSnd a).eqTrans (snd_pair _ _),.eqRefl _]

theorem proper_power_row_at (q o c p j : PTm n) :
    let x := coefficientData q o c p
    Γ ⊢[PRAAx] inst2 properPowerBody j (pairT x x) ≐
      GaussianRationalMetric.qsub (coefficient q o c p j) (primeCoefficient q o c p j) :=
  (difference_body_at coefficientBody primeBody j _ _).eqTrans
    (qsub_congr (coefficient_body_at q o c p j) (prime_body_at q o c p j))

private theorem prime_coefficient_zero (q o c p j : PTm n) (off : Γ ⊢[PRAAx] isP j ≐ zero) :
    Γ ⊢[PRAAx] primeCoefficient q o c p j ≐ qzero := by
  have mask : Γ ⊢[PRAAx] naturalPoint (isP j) ≐ naturalPoint zero := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [off] using [subst_naturalPoint]
  exact (qmul_congr (mask.eqTrans natural_point_zero) (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem prime_coefficient_readback (q o c p j : PTm n) (hp : Γ ⊢[PRAAx] prime j) :
    Γ ⊢[PRAAx] primeCoefficient q o c p j ≐ qmul (sample q o c j) (logSample p j) := by
  have mask : Γ ⊢[PRAAx] naturalPoint (isP j) ≐ naturalPoint one := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [isP_of_prime hp] using [subst_naturalPoint]
  let z := qmul (sample q o c j) (logSample p j)
  have hm : Γ ⊢[PRAAx] naturalPoint one ≐ qone := natural_point_one
  exact (qmul_congr (mask.eqTrans hm) (.eqRefl z)).eqTrans
    ((qmul_commutative qone z).eqTrans (qmul_one_right z (qmul_canonical _ _)))

private theorem coefficient_on_prime (q o c p j : PTm n) (hp : Γ ⊢[PRAAx] prime j) :
    Γ ⊢[PRAAx] coefficient q o c p j ≐ primeCoefficient q o c p j := by
  have c₀ : Γ ⊢[PRAAx] coefficient q o c p (pw j one) ≐ coefficient q o c p j := by
    ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,pw_one j] using [subst_coefficient]
  have χ : Γ ⊢[PRAAx] sample q o c (pw j one) ≐ sample q o c j := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _,.eqRefl _,.eqRefl _,pw_one j] using [subst_sample]
  exact c₀.eqSymm.eqTrans ((coefficient_at_power q o c p j one hp (le_refl one)).eqTrans
    ((qmul_congr χ (.eqRefl _)).eqTrans (prime_coefficient_readback q o c p j hp).eqSymm))

/-- Every nonzero remainder row is a proper power of its actual least
prime factor, and the remainder there is the original coefficient. -/
theorem proper_power_row_cases (q o c p j : PTm n) :
    let x := coefficientData q o c p
    let w := inst2 properPowerBody j (pairT x x)
    Γ ⊢[PRAAx] ((properPowerBit j ≐ zero) ⋏ (w ≐ qzero)) ⋎
      ((properPowerBit j ≐ one) ⋏ (w ≐ coefficient q o c p j) ⋏
        prime (base j) ⋏ le two (exponent j) ⋏ (pw (base j) (exponent j) ≐ j)) := by
  have row := proper_power_row_at (Γ := Γ) q o c p j
  refine .orE (isP_01 j) ?_ ?_
  · let Δ := (isP j ≐ zero) :: Γ
    have offBit : Δ ⊢[PRAAx] isP j ≐ zero := Prf.hyp0
    have off := prime_coefficient_zero q o c p j offBit
    have raw := row.wk.eqTrans ((qsub_congr (.eqRefl _) off).eqTrans
      (qsub_zero_right _ (coefficient_canonical q o c p j)))
    have mask : ((isP j ≐ zero) :: Γ) ⊢[PRAAx] (indicator j ≐ zero) ⋎ (indicator j ≐ one) := by
      unfold indicator
      exact LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases _ _
    refine .orE mask ?_ ?_
    · exact .orI₁ (.andI (mul_eq_zero_of_left Prf.hyp0)
        (raw.wk.eqTrans (coefficient_inactive q o c p j Prf.hyp0)))
    let Θ := (indicator j ≐ one) :: Δ
    have bit : Θ ⊢[PRAAx] properPowerBit j ≐ one :=
      (congrMul Prf.hyp0 ((congrMonus (.eqRefl one) Prf.hyp1).eqTrans (monus_zero one))).eqTrans (one_mul one)
    have active := indicator_support (Γ := Θ) j Prf.hyp0
    have proper : Θ ⊢[PRAAx] le two (exponent j) := by
      refine .orE (lt_or_le one (exponent j)) Prf.hyp0 ?_
      have e := le_antisymm Prf.hyp0 active.andE₂.andE₁.wk
      have same := (congrAp2 powF e (.eqRefl (base j))).eqTrans (pw_one (base j))
      have b := active.andE₂.andE₂.wk.eqSymm.eqTrans same
      have hp := prime_congr b.eqSymm active.andE₁.wk
      exact succ_ne_zero' _ ((isP_of_prime hp).eqSymm.eqTrans offBit.wk.wk)
    exact .orI₂ (.andI bit (.andI raw.wk (.andI active.andE₁ (.andI proper active.andE₂.andE₂))))
  · have e := coefficient_on_prime (Γ := (isP j ≐ one) :: Γ) q o c p j (prime_of_isP Prf.hyp0)
    exact .orI₁ (.andI (mul_eq_zero_of_right ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_self one)))
      (row.wk.eqTrans ((qsub_congr e (.eqRefl _)).eqTrans (qsub_self _))))

theorem proper_power_support (j : PTm n) (h : Γ ⊢[PRAAx] neg (properPowerBit j ≐ zero)) :
    Γ ⊢[PRAAx] prime (base j) ⋏ le two (exponent j) ⋏ (pw (base j) (exponent j) ≐ j) := by
  refine .orE (proper_power_row_cases zero zero zero zero j) ?_ ?_
  · exact .botE _ (.impE h.wk Prf.hyp0.andE₁)
  · exact Prf.hyp0.andE₂.andE₂

/-- At the exact original clocks, the finite ramp error is paid only
by the coefficient rows in the original interval (y,y+h]. -/
theorem sampled_average_unsmoothing (s y h q o : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] le one h) :
    let x := coefficientData q o (charClock s) (clock s)
    Γ ⊢[PRAAx] distanceBounded (sampledAverage s y h q o)
      (cutoff coefficientBody y x) (h*(num 65*binaryLength (y+h))) (num 64) :=
  average_distance coefficientBody y h _ _ _ hh (Common.one_le_succ (num 63))
    (window_coefficients_bounded q o (charClock s) (clock s) y h hq ho (le_add_left _ _))

/-- Transfer any budget for the isolated proper-power sum to the
literal sampled prime cutoff, without retiming either coefficient clock. -/
theorem sampled_average_against_prime_cutoff (s y h q o A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] le one h)
    (tail : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (properPowerSum s y q o) A (num 64)) :
    Γ ⊢[PRAAx] distanceBounded (sampledAverage s y h q o) (sampledPrimeSum s y q o)
      (h*(num 65*binaryLength (y+h))+A) (num 64) := by
  let x := coefficientData q o (charClock s) (clock s)
  exact distance_triangle_same _ _ _ _ _ _ (Common.one_le_succ (num 63))
    (sampled_average_unsmoothing s y h q o hq ho hh)
    (GaussianRationalReciprocal.bound_congr (finite_sum_difference coefficientBody primeBody (succ y) x x)
      (.eqRefl _) (.eqRefl _) tail)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronPrimeCutoff
