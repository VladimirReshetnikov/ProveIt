import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerLine
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeFactor

/-! Multiplication of the literal retained Dirichlet observations, including nonunit arguments. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerWeightedProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_left)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelPrimeFactor (primeSample sampleCost rowClock one_product_row)
open ChangedLevelPrimePrefix (source_sample_zero)
open GeneratedExponentTables (count)
open RetainedPrimePowerCoefficients (base indicator)
open RetainedPrimePowerEulerLine (term)
open StandardGaussianFiniteFolds (naturalPoint)
open ComplexPhase (logSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem dirichlet_nonunit (q ordinal c K p N a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hN : Γ ⊢[PRAAx] neg (gcd N q ≐ one)) :
    Γ ⊢[PRAAx] primeSample q ordinal c K p N a b tpos tneg den ≐ qzero :=
  (qmul_congr (source_sample_zero q ordinal c N hq hi hN) (.eqRefl _)).eqTrans (qmul_zero_left _)

/-- If a positive argument is a nonunit modulo (q), the generated
character vanishes at it and every product containing it. Thus the
original product budget holds on every positive pair. -/
theorem dirichlet_product (q ordinal c K p d M a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hd : Γ ⊢[PRAAx] le one d) (hM : Γ ⊢[PRAAx] le one M)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] le (rowClock p d M a b tpos tneg den) K) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (primeSample q ordinal c K p d a b tpos tneg den) (primeSample q ordinal c K p M a b tpos tneg den))
      (primeSample q ordinal c K p (d*M) a b tpos tneg den) sampleCost (unit p) := by
  refine .orE (eq_or_ne (gcd d q) one) ?_ ?_
  · exact one_product_row q ordinal c K p d M a b tpos tneg den
      hq.wk hi.wk hd.wk hM.wk Prf.hyp0 hb.wk hden.wk hc.wk hK.wk
  · let Δ := neg (gcd d q ≐ one) :: Γ
    have off : Δ ⊢[PRAAx] neg (gcd d q ≐ one) := Prf.hyp0
    have offProduct : Δ ⊢[PRAAx] neg (gcd (d*M) q ≐ one) := by
      refine .impI ?_
      have cop : (gcd (d*M) q ≐ one) :: Δ ⊢[PRAAx] gcd q d ≐ one :=
        cop_left (Common.pos_of_one_le hd.wk.wk) (gcd_comm_one hq.wk.wk Prf.hyp0)
      exact .impE off.wk (gcd_comm_one (Common.pos_of_one_le hd.wk.wk) cop)
    have dZero := dirichlet_nonunit q ordinal c K p d a b tpos tneg den hq.wk hi.wk off
    have productZero := dirichlet_nonunit q ordinal c K p (d*M) a b tpos tneg den hq.wk hi.wk offProduct
    have both := (qmul_congr dZero (.eqRefl (primeSample q ordinal c K p M a b tpos tneg den))).eqTrans (qmul_zero_left _)
    have den := unit_positive (Γ := Δ) p
    exact distance_congr both.eqSymm productZero.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same den (zero_le _) (distance_refl_zero qzero (unit p) den))

/-- The exact harmonic logarithm at the prime base, with the original
prime-power indicator. -/
def logWeight (l N : PTm n) : PTm n :=
  qmul (naturalPoint (indicator N)) (logSample l (base N))

ipra_subst logWeight [NonprincipalExponentCoefficient.subst_naturalPoint,
  RetainedPrimePowerCoefficients.subst_indicator,RetainedPrimePowerCoefficients.subst_base,
  ComplexPhase.subst_logSample]

/-- The same sampled Euler term with the sampled logarithm separated
from the retained Dirichlet factor. -/
theorem term_as_weighted_dirichlet (q ordinal c l K p tpos tneg den N : PTm n) :
    Γ ⊢[PRAAx] term q ordinal c l K p tpos tneg den N ≐
      qmul (logWeight l N) (primeSample q ordinal c K p N two one tpos tneg den) := by
  let I := naturalPoint (indicator N)
  let A := ChangedLevelCharacterSamples.sample q ordinal c N
  let L := logSample l (base N)
  let W := ComplexQuarticVariation.weightedPhase K p two one tpos tneg den N
  change Γ ⊢[PRAAx] qmul (qmul I (qmul A L)) W ≐ qmul (qmul I L) (qmul A W)
  have commute := qmul_congr (Γ := Γ) (qmul_congr (.eqRefl I) (qmul_commutative A L)) (.eqRefl W)
  exact commute.eqTrans
    ((qmul_congr (qmul_associative I L A).eqSymm (.eqRefl W)).eqTrans
      (qmul_associative (qmul I L) A W))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerWeightedProduct
