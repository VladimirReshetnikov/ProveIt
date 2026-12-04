import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalWeightedGramNamedCovolume

/-!
# The weighted Gram covolume from exact sample caps

Exact finite column caps imply the named column inequalities, so the
same covolume theorem covers both forms of the original cap.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramExponentialCap

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRowGramHadamardSchedule (columnCaps subst_columnCaps column_caps_at)
open GaussianScalarDeterminant (scalarDet)
open GaussianRadiusExponentialName (input)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianGammaCanonicalExponent (constantF)
open GaussianCoefficientNameBounds (unit)
open RationalGaussianEmbedding (embed subst_embed)
open TerminalWeightedGramNamedCovolume (namedColumnCaps diagonal_constant_at weighted_gram_named_covolume)

export TerminalWeightedGramNamedCovolume (singleData volumeData capAt subst_singleData subst_volumeData subst_capAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every original column is bounded at each literal cap observation. -/
def sampleCaps (f : PR 2) (w : PTm 2) (A b N x R y : PTm n) : Fm PTm n := .all
  (columnCaps w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x)
    (capAt f (var 0) (Syn.shift N) (Syn.shift R) (Syn.shift y)))

ipra_subst sampleCaps [subst_columnCaps, subst_capAt, Syn.subst_shift, Syn.shift_subst]

private theorem sample_caps_at (f : PR 2) (w : PTm 2) (A b N x R y p : PTm n)
    (h : Γ ⊢[PRAAx] sampleCaps f w A b N x R y) :
    Γ ⊢[PRAAx] columnCaps w A b N x (capAt f p N R y) := by
  ipra_simpa_inst [sampleCaps, subst_columnCaps, subst_capAt] using h.allE p

private theorem named_caps_of_sample_caps (f : PR 2) (w : PTm 2) (A b N x R y : PTm n)
    (h : Γ ⊢[PRAAx] sampleCaps f w A b N x R y) : Γ ⊢[PRAAx] namedColumnCaps f w A b N x R y := by
  refine .allI (.impI (.allI (.allI ?_)))
  let Δ₁ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let Δ := (Δ₁.map Fm.shift).map Fm.shift
  let sh (v : PTm n) := Syn.shift (Syn.shift (Syn.shift v))
  let i : PTm (n+3) := var ((0 : Fin (n+1)).succ.succ)
  let p₁ : PTm (n+3) := var 1
  let q₁ : PTm (n+3) := var 0
  have caps : Δ ⊢[PRAAx] sampleCaps f w (sh A) (sh b) (sh N) (sh x) (sh R) (sh y) := by
    have atColumn : Δ₁ ⊢[PRAAx] sampleCaps f w (Syn.shift A) (Syn.shift b) (Syn.shift N)
        (Syn.shift x) (Syn.shift R) (Syn.shift y) := by
      simpa only [Δ₁, Fm.shift, Syn.shift, subst_sampleCaps] using h.shift.wk (ψ := lt (var 0) (Syn.shift N))
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_sampleCaps] using atColumn.shift.shift
  have hi : Δ ⊢[PRAAx] lt i (sh N) := by
    simpa only [Δ, Δ₁, sh, i, Fm.shift, Syn.shift, subst_lt, Syn.subst_var] using
      (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt (var 0) (Syn.shift N)).shift.shift
  have col := column_caps_at w (sh A) (sh b) (sh N) (sh x) (capAt f q₁ (sh N) (sh R) (sh y)) i
    (sample_caps_at f w (sh A) (sh b) (sh N) (sh x) (sh R) (sh y) q₁ caps) hi
  have eq := diagonal_constant_at (Γ := Δ) w p₁ (sh A) (sh b) (sh x) i
  have up := RationalValueBounds.upper_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (RationalValueBounds.upper_of_order _ _ (unit p₁+unit q₁) (unit p₁*unit q₁) col)
  simpa only [Δ, Δ₁, sh, i, p₁, q₁, Syn.shift, subst_diagonalValue, subst_embed,
    subst_singleData, Syn.subst_var, TerminalWeightedGramNamedCovolume.capAt] using up

/-- The original determinant is bounded by the named exponential of the scaled logarithmic cap. -/
theorem weighted_gram_exponential_cap (f : PR 2) (w : PTm 2) (A b N x R y : PTm n)
    (hf : Γ ⊢[PRAAx] input f R y)
    (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N R y))
    (hc : Γ ⊢[PRAAx] sampleCaps f w A b N x R y) :
    Γ ⊢[PRAAx] realOrder constantF (expF f) (scalarDet (weightedGram w A b N x) N) (volumeData N R y) :=
  weighted_gram_named_covolume f w A b N x R y hf hr (named_caps_of_sample_caps f w A b N x R y hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramExponentialCap
