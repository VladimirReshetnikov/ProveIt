import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortCovolume
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamardReal
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderEnvelope

/-!
# Cofinal upper covolume bounds on the actual weighted Gram tables

The finite weighted rows are read at each precision from the original column
observers. A paid column bound is used at that same precision on that same
table. The resulting one-sided budget is uniform in the precision and gives
the real order of the original determinant name and the scaled exponential.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramCofinalCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalWeightedGramNamedCovolume (singleData volumeData subst_singleData subst_volumeData volumeBudget subst_volumeBudget
  raisedCapWith finite_covolume_of_column_caps)
open TerminalRowWeightedGram (weightedGram)
open TerminalSourceShortNorm (stackedRows sourceNormCaps column_caps_of_source_short_norm)
open TerminalSourceShortCovolume (real_unit_exponential)
open TerminalRowGramHadamardSchedule (columnCaps)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical)
open GaussianRadiusExponentialName (input)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianNamedRealOrderEnvelope (envelope order_from_envelope)
open GaussianEuclideanDistanceName (pointCN)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original Gram determinant may be read from a different bounded row table at every
precision. Its name is still real and has the sharp named exponential upper covolume bound. -/
theorem cofinal_covolume (f det : PR 2) (w : PTm 2) (b N x R y d allowance : PTm n) (A : PTm (n+1))
    (hb : Γ ⊢[PRAAx] le one b) (hf : Γ ⊢[PRAAx] input f R y)
    (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N R y))
    (hd : Γ ⊢[PRAAx] pointCN det d)
    (read : Γ.map Fm.shift ⊢[PRAAx] ap2 det (var 0) (Syn.shift d) ≐
      scalarDet (weightedGram w A (Syn.shift b) (Syn.shift N) (Syn.shift x)) (Syn.shift N))
    (caps : Γ.map Fm.shift ⊢[PRAAx] columnCaps w A (Syn.shift b) (Syn.shift N) (Syn.shift x)
      (raisedCapWith f (var 0) (Syn.shift N) (Syn.shift R) (Syn.shift y) (Syn.shift allowance))) :
    Γ ⊢[PRAAx] realSamples det d ⋏ realOrder det (expF f) d (volumeData N R y) := by
  let Δ := Γ.map Fm.shift
  let sh (v : PTm n) := Syn.shift v
  let W := weightedGram w A (sh b) (sh N) (sh x)
  have stage := GaussianBoundedIntegerExponentialSample.stage_input f (succ N) N R y hf (le_succ_self N)
  have regular := GaussianRadiusExponentialName.name_regular _ _ _ stage
  refine .andI (.allI ?_) (order_from_envelope det (expF f) d (volumeData N R y) (volumeBudget N R allowance) hd regular (.allI ?_))
  · have isReal := (weighted_gram_real_nonnegative w A (sh b) (sh N) (sh x) (Order.shift_one_le hb)).andE₁
    have axis := RationalGaussianEmbedding.axis_congr (read.eqTrans isReal).eqSymm (RationalGaussianEmbedding.embed_axis _)
    exact .andI (GaussianRationalHorner.canonical_congr read (scalar_det_canonical W (sh N))) axis
  · have input' : Δ ⊢[PRAAx] input f (sh R) (sh y) := by simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianRadiusExponentialName.subst_input] using hf.shift
    have real' : Δ ⊢[PRAAx] realSamples (expF f) (singleData (sh N) (sh R) (sh y)) := by
      simpa [Δ, sh, Fm.shift, Syn.shift, subst_singleData] using hr.shift
    have finite := finite_covolume_of_column_caps f w (var 0) A (sh b) (sh N) (sh x) (sh R) (sh y) (sh allowance) input' real' caps
    simpa only [envelope, Δ, sh, Syn.shift, subst_volumeBudget, subst_volumeData, volumeData, GaussianBoundedIntegerExponentialStages.point,
      GaussianBoundedIntegerExponentialStages.subst_expData, PTm.subst_succ] using
      RationalValueBounds.upper_congr (congrFst read).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) finite

/-- Cofinal readback for the original class metric. The filling and Weyl-coordinate tables
may now vary with the precision, while the original class and column counts stay fixed. -/
theorem source_cofinal_covolume (f det : PR 2) (b c N k R y d allowance : PTm n) (F X : PTm (n+1))
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hf : Γ ⊢[PRAAx] input f R y) (hr : Γ ⊢[PRAAx] realSamples f y)
    (hd : Γ ⊢[PRAAx] pointCN det d)
    (read : Γ.map Fm.shift ⊢[PRAAx] ap2 det (var 0) (Syn.shift d) ≐ scalarDet
      (weightedGram (one : PTm 2) (stackedRows F X (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k))
        (Syn.shift (b*c)) (Syn.shift k) zero) (Syn.shift k))
    (caps : Γ.map Fm.shift ⊢[PRAAx] sourceNormCaps F X (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k)
      (raisedCapWith f (var 0) (Syn.shift k) (Syn.shift R) (Syn.shift y) (Syn.shift allowance))) :
    Γ ⊢[PRAAx] realSamples det d ⋏ realOrder det (expF f) d (volumeData k R y) := by
  apply cofinal_covolume f det (one : PTm 2) (b*c) k zero R y d allowance
    (stackedRows F X (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k))
    (GaussianRationalHorner.positive_product _ _ hb hc) hf (real_unit_exponential f k R y hr) hd
  · simpa only [Syn.shift, PTm.subst_zero] using read
  · simpa only [Syn.shift, PTm.subst_mul, PTm.subst_zero] using column_caps_of_source_short_norm F X
      (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) _ (Order.shift_one_le hb) caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramCofinalCovolume
