import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorScheduledTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorUnitWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RawExponentTableProgram
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightFacts

/-! The finite principal pole correction at cutoff N is the residue
density times (N^{1-z}). This uses the literal cutoff and logarithm
clock at each degree of the scheduled coefficient program. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one_left bound_congr)
open GaussianRationalSyntheticDivision (qadd_sub_cancel)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open RawExponentTableProgram (totientT read_totientT subst_totientT)
open NonprincipalTaylorWeightBounds (weight subst_weight)
open NonprincipalTaylorUnitWeight (weight_bounded_by_power)
open PrincipalTaylorCoefficientProgram
  (cutoff headStage scheduledCoefficient subst_cutoff subst_headStage subst_scheduledCoefficient)
open QuarticTaylorCoefficientProgram (anchor logStage subst_anchor subst_logStage)
open QuarticTaylorBudgets (anchor_positive)
open StandardGaussian (readGaussian readInteger_nat)
open StandardArithmetic (eval_zero holds_le)
open StandardGaussianFiniteFolds (read_naturalPoint)
open QuarticTaylorCoefficientReading (logObservation read_weighted_numerator)
open ComplexPhaseReading (read_qadd read_qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact average of the original principal unit bits. -/
def mean (q : PTm n) : PTm n := radiusPoint (totientT q) q

def boundaryValue (q N w : PTm n) : PTm n :=
  qmul (mean q) (qmul (radiusPoint N one) w)

def boundaryCoefficient (q N p a j : PTm n) : PTm n := boundaryValue q N (weight p a j N)

/-- As with the original head, use the clock determined by the
current coefficient degree. -/
def boundaryAtSchedule (q J s j : PTm n) : PTm n :=
  let N := cutoff J s
  boundaryCoefficient q N (logStage N j (headStage J s)) (anchor J) j

def correctedCoefficient (q J s j : PTm n) : PTm n :=
  qadd (scheduledCoefficient q J s j) (boundaryAtSchedule q J s j)

ipra_subst mean [subst_radiusPoint,subst_totientT]
ipra_subst boundaryValue [subst_radiusPoint]
ipra_subst boundaryCoefficient [subst_weight]
ipra_subst boundaryAtSchedule [subst_cutoff,subst_headStage,subst_anchor,subst_logStage]
ipra_subst correctedCoefficient [subst_scheduledCoefficient]

theorem mean_bounded (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (mean q) one one := by
  have ht : Γ ⊢[PRAAx] le (totientT q) q :=
    SieveWeightFacts.phi_le (Common.pos_of_one_le hq)
  exact bounded_radius_mono _ _ _ _ _ hq (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm ht)
    (radius_bounded (totientT q) q hq)

theorem boundary_bounded (q N p a j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le (num 3) a) :
    Γ ⊢[PRAAx] bounded (boundaryCoefficient q N p a j) one N := by
  let D := pw N a
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le hN _
  have cube : Γ ⊢[PRAAx] pw N (num 3) ≐ N*N*N :=
    (congrAp2 powF (by ipra_ring) (.eqRefl N)).eqTrans
      ((pw_add N two one).eqTrans (congrMul (Common.pw_two N) (Common.pw_one N)))
  have pay : Γ ⊢[PRAAx] le ((N*N)*N) (one*D) :=
    le_congr cube (one_mul D).eqSymm (pw_le_pw_exp hN ha)
  have h := bounded_product_one_left hD (radius_bounded N one (le_refl one)) (weight_bounded_by_power p a j N hN)
  have m := bounded_product_one_left hD (mean_bounded q hq) h
  exact bounded_radius_mono _ _ _ _ _ hD hN pay (bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) m)

private theorem anchor_three (J : PTm n) : Γ ⊢[PRAAx] le (num 3) (anchor J) := by
  have hp : Γ ⊢[PRAAx] le (num 3) (pw two (num 10)) :=
    le_congr (.eqRefl _) (pw_numeral 2 10).eqSymm (le_of_eq_add (d := num 1021) (by ipra_ring))
  have hJ : Γ ⊢[PRAAx] le one (J+num 12) :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
  exact le_congr (Common.mul_one_right _) (.eqRefl _) (le_mul_mono hp (pw_one_le hJ two))

/-- At every degree, adding the finite pole correction perturbs the
original scheduled coefficient by at most one dyadic unit. -/
theorem corrected_coefficient_error (q J s j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] distanceBounded (correctedCoefficient q J s j) (scheduledCoefficient q J s j)
      one (unit (succ s)) := by
  let N := cutoff J s
  let p := logStage N j (headStage J s)
  have hBase : Γ ⊢[PRAAx] le one (anchor J+two) :=
    le_trans (anchor_positive J) (le_add_right _ _)
  have hUnit := unit_positive (Γ := Γ) (succ s)
  have hN : Γ ⊢[PRAAx] le one N := positive_product _ _ hBase hUnit
  have hPay : Γ ⊢[PRAAx] le (one*unit (succ s)) (one*N) :=
    le_congr (.eqRefl _) (one_mul N).eqSymm (mul_le_mul_right (unit (succ s)) hBase)
  have hc := boundary_bounded q N p (anchor J) j hq hN (anchor_three J)
  exact distance_radius_mono _ _ _ _ _ _ hN hUnit hPay
    (bound_congr (qadd_sub_cancel _ _ (qmul_canonical _ _)).eqSymm (.eqRefl _) (.eqRefl _) hc)

/-- Standard reading of the literal finite correction, retaining the
actual sampled logarithm at the boundary index. -/
theorem read_boundary (q N p a j : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hN : 0 < termValue N e) :
    readGaussian (boundaryCoefficient q N p a j) e =
      ((termValue q e).totient : ℂ) / (termValue q e : ℂ) *
        ((termValue N e : ℂ) /
          ((termValue N e : ℂ)^(termValue a e)*((termValue j e).factorial : ℂ))) *
        (-(logObservation (termValue p e) (termValue N e) : ℂ))^(termValue j e) := by
  have hqv : naturalTerms.Holds (le one q) e := (holds_le _ _ e).2 (by change 1 ≤ termValue q e; omega)
  have rep := naturalTerms_sound
    (GaussianDominantPairAlgebra.radius_represents (Γ := [le one q]) (totientT q) q Prf.hyp0) e (by simpa using hqv)
  have mu : readGaussian (mean q) e = ((termValue q e).totient : ℂ) / (termValue q e : ℂ) := by
    rw [mean,StandardGaussian.readGaussian_represented_model _ _ _ e rep hq]
    have h := StandardGaussian.read_code (ZT.ofNat (totientT q)) (ZT.ofNat zero) e
    apply Complex.ext
    · simp only [GaussianDominantPairAlgebra.radiusNumerator,h.1,readInteger_nat,read_totientT q e hq,
        Complex.div_natCast_re,Complex.natCast_re]
    · simp only [GaussianDominantPairAlgebra.radiusNumerator,h.2,readInteger_nat,eval_zero,Nat.cast_zero,
        zero_div,Complex.div_natCast_im,Complex.natCast_im]
  have rd := read_weighted_numerator (ComplexLogarithmRemainder.oneCode : PTm n) p a j N e hN
  have oneRead : StandardGaussianDistance.readGaussianInteger (ComplexLogarithmRemainder.oneCode : PTm n) e = 1 := by
    have h := StandardGaussian.read_code (ZT.ofNat (one : PTm n)) (ZT.ofNat zero) e
    apply Complex.ext
    · have hR := h.1
      rw [readInteger_nat] at hR
      simpa only [StandardGaussianDistance.readGaussianInteger,ComplexLogarithmRemainder.oneCode,
        show termValue (one : PTm n) e = 1 from rfl,Nat.cast_one,Complex.one_re] using hR
    · have hI := h.2
      rw [readInteger_nat] at hI
      simpa only [StandardGaussianDistance.readGaussianInteger,ComplexLogarithmRemainder.oneCode,
        eval_zero,Nat.cast_zero,Complex.one_im] using hI
  rw [boundaryCoefficient,boundaryValue,read_qmul,read_qmul,mu,
    show readGaussian (radiusPoint N one) e = (termValue N e : ℂ) from read_naturalPoint N e,
    weight,rd,oneRead]
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleCorrection
