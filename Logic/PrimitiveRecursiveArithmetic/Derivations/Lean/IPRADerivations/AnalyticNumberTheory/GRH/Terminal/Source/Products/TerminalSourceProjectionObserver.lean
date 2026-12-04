import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectionExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortObserver

/-!
# Projected source bounds in the determinant observer

The chain calculation gives a bound in the ordinary exponential name.
The determinant observer uses the unit stage of the integer-power program.
These two names represent the same value at independent precisions.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectionObserver

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceProjectedCoordinates (projectedCoordinates)
open TerminalSourceShortNorm (sourceShortNorm sourceNormCaps)
open TerminalSourceShortObserver (source_caps_from_named_observations)
open TerminalWeightedGramNamedCovolume (singleData raisedCapWith)
open GaussianRadiusExponentialName (nameF data input subst_data subst_input)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (cross_refl cross_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The charged bound for each original projected column supplies the determinant
observer's rational cap at the exact source norm observation. -/
theorem source_caps_from_projected_order (norm f : PR 2) (p F P c b N k q R y : PTm n)
    (normData : PTm (n+1)) (hf : Γ ⊢[PRAAx] input f R y)
    (read : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift k) ⟶
      fstT (ap2 norm (Syn.shift p) normData) ≐
        sourceShortNorm (Syn.shift F) (Syn.shift (projectedCoordinates P c N k q))
          (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (var 0))
    (regular : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift k) ⟶ pointCN norm normData)
    (cap : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift k) ⟶
      realOrder norm (nameF f) normData (data (Syn.shift R) (Syn.shift y))) :
    Γ ⊢[PRAAx] sourceNormCaps F (projectedCoordinates P c N k q) c b N k (raisedCapWith f p k R y two) := by
  apply source_caps_from_named_observations norm f p F (projectedCoordinates P c N k q) c b N k R y normData read
  refine .impI ?_
  let Δ := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
  have input' : Δ ⊢[PRAAx] input f (Syn.shift R) (Syn.shift y) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_input] using hf.shift.wk
  have equivalent := GaussianBoundedIntegerExponentialSample.one_cross f (succ (Syn.shift k))
    (Syn.shift R) (Syn.shift y) input' (Common.one_le_succ _)
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (cross_refl _ _ (regular.wk.impE Prf.hyp0)) (cross_symm _ _ _ _ equivalent) (cap.wk.impE Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectionObserver
