import IPRADerivations.AnalyticNumberTheory.GRH.TerminalRowGramHadamardReal
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianNamedRepeatedExponential
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianSignedNameExponentialOrder
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedRealOrderTransport

/-!
# The original weighted Gram bound at a named exponential cap

The finite norm certificate is read at the actual sample clock of the
repeated exponential. Hadamard gives an exact rational bound at that clock.
The existing repeated-exponential identity then gives the bound at the
original exponent multiplied by the original number of columns.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramExponentialCap

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalRowGramHadamard (weighted_gram_hadamard)
open TerminalRowGramHadamardSchedule (columnCaps subst_columnCaps)
open TerminalRowGramPivotOrder (determinantValue)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianRadiusExponentialName (input)
open GaussianBoundedIntegerExponentialStages (expF expData subst_expData majorant)
open GaussianNamedRepeatedExponential (repeatedData subst_repeatedData repeated_exponential)
open GaussianNamedRepeatedProduct (repeatF)
open GaussianNamedFiniteProductName (nameF name_at clock)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNamedRealOrderTransport (transport)
open GaussianNameEquivalence (cross_symm)
open RationalGaussianEmbedding (embed axis axis_roundtrip)
open GaussianTranslatedNonconstant (recode_eq)
open RationalScalarPowerGaussianEmbedding (power_embedding power_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianCoefficientNameBounds (unit)
open RationalValueBounds (upper upper_of_order)
open RationalArgmin (rationalLE)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The data of the exponential of one copy of the original logarithmic cap. -/
def singleData (N R y : PTm n) : PTm n := expData (succ N) one R y

/-- The actual exponential of the original logarithmic cap multiplied by the column count. -/
def volumeData (N R y : PTm n) : PTm n := expData (succ N) N R y

/-- The rational real component at an original unit-exponential observation. -/
def capAt (f : PR 2) (p N R y : PTm n) : PTm n := fstT (ap2 (expF f) p (singleData N R y))

ipra_subst singleData [subst_expData, PTm.subst_succ, PTm.subst_zero]
ipra_subst volumeData [subst_expData, PTm.subst_succ]
ipra_subst capAt [subst_fstT, subst_ap2, subst_singleData]

/-- Every original column is bounded at each literal cap observation. -/
def sampleCaps (f : PR 2) (w : PTm 2) (A b N x R y : PTm n) : Fm PTm n := .all
  (columnCaps w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x)
    (capAt f (var 0) (Syn.shift N) (Syn.shift R) (Syn.shift y)))

ipra_subst sampleCaps [subst_columnCaps, subst_capAt, Syn.subst_shift, Syn.shift_subst]

private theorem sample_caps_at (f : PR 2) (w : PTm 2) (A b N x R y p : PTm n)
    (h : Γ ⊢[PRAAx] sampleCaps f w A b N x R y) :
    Γ ⊢[PRAAx] columnCaps w A b N x (capAt f p N R y) := by
  ipra_simpa_inst [sampleCaps, subst_columnCaps, subst_capAt] using h.allE p

private theorem real_power_code (a j : PTm n)
    (h : Γ ⊢[PRAAx] GaussianRationalHorner.canonical a ⋏ axis a) :
    Γ ⊢[PRAAx] fstT (GaussianRationalReciprocal.power a j) ≐
      RationalScalarPowerGaussianEmbedding.power (fstT a) j := by
  let c := RationalScalarPowerGaussianEmbedding.power (fstT a) j
  have embedded := (recode_eq a h.andE₁).eqSymm.eqTrans (axis_roundtrip a h.andE₂)
  have same : Γ ⊢[PRAAx] GaussianRationalReciprocal.power a j ≐
      GaussianRationalReciprocal.power (embed (fstT a)) j := by
    ipra_congr (GaussianRationalReciprocal.power (var 0) (var 1) : PTm 2)
      with [embedded, .eqRefl j] using [GaussianRationalReciprocal.subst_power]
  have pow : Γ ⊢[PRAAx] GaussianRationalReciprocal.power a j ≐ embed c :=
    same.eqTrans (power_embedding (fstT a) j).eqSymm
  exact ((congrFst pow).eqTrans (fst_pair _ _)).eqTrans
    (RationalNormalForm.normalize_fixed_point _ (power_canonical (fstT a) j))

private theorem repeated_power_real (f : PR 2) (p N R y : PTm n)
    (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N R y)) :
    let j := clock N (majorant (succ N) R) one p
    Γ ⊢[PRAAx] fstT (ap2 (nameF (repeatF (expF f))) p (repeatedData N (succ N) R y)) ≐
      RationalScalarPowerGaussianEmbedding.power (capAt f j N R y) N := by
  intro j
  have h := (name_at (Γ := Γ) (repeatF (expF f)) p N (majorant (succ N) R) one (singleData N R y)).eqTrans
    (GaussianNamedRepeatedProduct.sample_power (expF f) j N (singleData N R y))
  exact (congrFst h).eqTrans
    (real_power_code _ N (real_sample_at (expF f) (singleData N R y) j hr))

private theorem repeated_volume_order (f : PR 2) (w : PTm 2) (A b N x R y : PTm n)
    (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N R y))
    (hc : Γ ⊢[PRAAx] sampleCaps f w A b N x R y) :
    Γ ⊢[PRAAx] realOrder constantF (nameF (repeatF (expF f))) (scalarDet (weightedGram w A b N x) N)
      (repeatedData N (succ N) R y) := by
  refine .allI (.allI ?_)
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let p : PTm (n + 2) := var 1
  let q : PTm (n + 2) := var 0
  let j := clock (sh N) (majorant (succ (sh N)) (sh R)) one q
  have hrs : Δ ⊢[PRAAx] realSamples (expF f) (singleData (sh N) (sh R) (sh y)) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianSignedNameExponentialOrder.subst_realSamples,
      subst_singleData] using hr.shift.shift
  have hcs : Δ ⊢[PRAAx] sampleCaps f w (sh A) (sh b) (sh N) (sh x) (sh R) (sh y) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_sampleCaps] using hc.shift.shift
  have bound := weighted_gram_hadamard w (sh A) (sh b) (sh N) (sh x) (capAt f j (sh N) (sh R) (sh y))
    (sample_caps_at f w (sh A) (sh b) (sh N) (sh x) (sh R) (sh y) j hcs)
  have left := congrFst (constant_at (Γ := Δ) p (scalarDet (weightedGram w (sh A) (sh b) (sh N) (sh x)) (sh N)))
  have right := repeated_power_real f q (sh N) (sh R) (sh y) hrs
  have e := RationalValueBounds.upper_congr left.eqSymm right.eqSymm (.eqRefl (unit p + unit q))
    (.eqRefl (unit p*unit q)) (upper_of_order _ _ _ _ bound)
  simpa only [Δ, sh, p, q, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, subst_scalarDet,
    subst_weightedGram, subst_repeatedData, PTm.subst_succ] using e

/-- The original determinant is bounded by the named exponential of the scaled logarithmic cap. -/
theorem weighted_gram_exponential_cap (f : PR 2) (w : PTm 2) (A b N x R y : PTm n)
    (hf : Γ ⊢[PRAAx] input f R y)
    (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N R y))
    (hc : Γ ⊢[PRAAx] sampleCaps f w A b N x R y) :
    Γ ⊢[PRAAx] realOrder constantF (expF f) (scalarDet (weightedGram w A b N x) N) (volumeData N R y) := by
  let D := scalarDet (weightedGram w A b N x) N
  have h := repeated_exponential f N (succ N) R y hf (Common.one_le_succ _) (le_succ_self _)
  have same := GaussianSignedNameExponentialOrder.constant_equal_cross (Γ := Γ) D D (.eqRefl _)
  exact transport constantF constantF (nameF (repeatF (expF f))) (expF f)
    D D (repeatedData N (succ N) R y) (volumeData N R y) same (cross_symm _ _ _ _ h)
    (repeated_volume_order f w A b N x R y hr hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramExponentialCap
