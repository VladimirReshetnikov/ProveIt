import IPRADerivations.Analysis.Gamma.EulerProducts.Approximants.GaussianGammaFiniteApproximantName

/-!
# The complex Dirichlet phase at an integer input

For positive `N` and `den`, the exponent is the named product of `log N`
and the coded constant `-i * (tpos - tneg) / den`. The original radius
exponential evaluator computes a finite Taylor sum at a scheduled sample
of this exponent. Its radius and precision come from the actual names,
and the ordered-sample error is at most `2^(-p)` at precision `p`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhase

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaFiniteApproximantName (logF logExponentF logExponentData log_exponent_regular log_sample_at)
open GaussianNameArithmetic (multiplyModulus)
open GaussianRationalHorner (ofGaussian qmul represents canonical)
open GaussianRationalMetric (qnegative distanceBounded)
open GaussianEuclideanDistanceName (pointCN)
open GaussianCoefficientNameBounds (unit)

variable {n : Nat} {Γ : List (Fm PTm n)}

/-- The Gaussian integer numerator of `i * (tpos - tneg) / den`. -/
def numerator (tpos tneg : PTm n) : PTm n :=
  ComplexLogarithmRemainder.code (ZT.ofNat zero) ⟨tpos, tneg⟩

def coefficient (tpos tneg den : PTm n) : PTm n := qnegative (ofGaussian (numerator tpos tneg) den)

def source (N den : PTm n) : Fm PTm n := le one N ⋏ le one den

abbrev exponentF : PR 2 := logExponentF

def exponentData (N tpos tneg den : PTm n) : PTm n :=
  logExponentData (numerator tpos tneg) den N

def radius (N tpos tneg den : PTm n) : PTm n :=
  GaussianNameBounds.U exponentF (exponentData N tpos tneg den)

abbrev nameF : PR 2 := GaussianRadiusExponentialName.nameF exponentF

def data (N tpos tneg den : PTm n) : PTm n :=
  GaussianRadiusExponentialName.data (radius N tpos tneg den) (exponentData N tpos tneg den)

def sample (p N tpos tneg den : PTm n) : PTm n := ap2 nameF p (data N tpos tneg den)

/-- The precision of the original logarithm sample used in a product observation. -/
def logClock (p N tpos tneg den : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus logF constantF N (coefficient tpos tneg den)) p

ipra_subst numerator [ZT.subst, ZT.ofNat]
ipra_subst coefficient
ipra_subst source
ipra_subst exponentData [logExponentData]
ipra_subst radius
ipra_subst data
ipra_subst sample
ipra_subst logClock

theorem coefficient_represents (tpos tneg den : PTm n) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] represents (coefficient tpos tneg den) (ComplexLogarithmRemainder.neg (numerator tpos tneg)) den :=
  GaussianRationalMetric.qnegative_represents _ _ _ (GaussianRationalHorner.ofGaussian_represents _ _ hden)

theorem exponent_regular (N tpos tneg den : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] pointCN exponentF (exponentData N tpos tneg den) :=
  log_exponent_regular (numerator tpos tneg) den N hN

theorem exponent_input (N tpos tneg den : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] GaussianRadiusExponentialName.input exponentF
      (radius N tpos tneg den) (exponentData N tpos tneg den) :=
  GaussianGammaFiniteApproximantName.exponential_input _ _ (exponent_regular N tpos tneg den hN)

/-- Decode the exact harmonic mesh observation used by the original logarithm program. -/
def logSample (p N : PTm n) : PTm n :=
  RationalGaussianEmbedding.embed (GammaMeshRobinLogBridge.harmonicLog N (GammaEulerConstantName.mesh p))

ipra_subst logSample

theorem exponent_at (p N tpos tneg den : PTm n) : Γ ⊢[PRAAx]
    ap2 exponentF p (exponentData N tpos tneg den) ≐
      GaussianFastValueCut.recode (qmul (logSample (logClock p N tpos tneg den) N)
        (coefficient tpos tneg den)) :=
  (GaussianNameArithmetic.multiply_at logF constantF _ _ p).eqTrans
    (GaussianNameArithmetic.recode_congr
      (GaussianRationalSyntheticDivision.qmul_congr (log_sample_at _ _) (constant_at _ _)))

theorem sample_finite (p N tpos tneg den : PTm n) : Γ ⊢[PRAAx] sample p N tpos tneg den ≐
    GaussianRationalPolynomialExponential.scalarSum
      (GaussianFastValueCut.recode (qmul (logSample
        (logClock (GaussianRadiusExponentialName.inputPrecision (radius N tpos tneg den) p) N tpos tneg den) N)
        (coefficient tpos tneg den)))
      (GaussianRadiusExponentialName.index (radius N tpos tneg den) p) := by
  refine (GaussianRadiusExponentialName.sample_at exponentF (radius N tpos tneg den) p
    (exponentData N tpos tneg den)).eqTrans ?_
  unfold GaussianRadiusExponentialName.value GaussianRadiusExponentialName.query
  ipra_congr (GaussianRationalPolynomialExponential.scalarSum (var 0) (var 1) : PTm 2) with
    [exponent_at _ N tpos tneg den, .eqRefl _]

theorem sample_canonical (p N tpos tneg den : PTm n) : Γ ⊢[PRAAx] canonical (sample p N tpos tneg den) :=
  GaussianRadiusExponentialName.sample_canonical exponentF _ p _

theorem name_regular (N tpos tneg den : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] pointCN nameF (data N tpos tneg den) :=
  GaussianRadiusExponentialName.name_regular _ _ _ (exponent_input N tpos tneg den hN)

/-- Every later observation lies within `1 / 2^p` of the precision-`p` observation. -/
theorem later_error (p q N tpos tneg den : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hpq : Γ ⊢[PRAAx] le p q) : Γ ⊢[PRAAx]
    distanceBounded (sample q N tpos tneg den) (sample p N tpos tneg den) one (unit p) :=
  GaussianRationalDistanceOrder.distance_congr
    (GaussianRadiusExponentialName.sample_at exponentF _ q _).eqSymm
    (GaussianRadiusExponentialName.sample_at exponentF _ p _).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRadiusExponentialName.later_comparison _ _ _ _ _ (exponent_input N tpos tneg den hN) hpq)

/-- The actual primitive recursive phase observations form a regular Gaussian name in iPRA. -/
theorem regular_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (source (var 0) (var 3) ⟶ pointCN nameF (data (var 0) (var 1) (var 2) (var 3))) :=
  closeUniv 4 (.impI (name_regular _ _ _ _ Prf.hyp0.andE₁))

/-- The uniform ordered error of the actual sampler is a closed iPRA theorem. -/
theorem later_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    ((source (var 2) (var 5) ⋏ le (var 0) (var 1)) ⟶
      distanceBounded (sample (var 1) (var 2) (var 3) (var 4) (var 5))
        (sample (var 0) (var 2) (var 3) (var 4) (var 5)) one (unit (var 0))) :=
  closeUniv 6 (.impI (later_error _ _ _ _ _ _ Prf.hyp0.andE₁.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexPhase
