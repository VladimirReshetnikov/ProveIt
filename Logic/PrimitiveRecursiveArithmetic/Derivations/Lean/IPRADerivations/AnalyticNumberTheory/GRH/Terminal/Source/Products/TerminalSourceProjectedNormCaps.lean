import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortNormObserver
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectionObserver

/-!
# Finite caps for the projected norm at the determinant clock

The packet observed at the determinant's precision gives the exact column
norm to which the original exponential cap is applied. The norm name and
its readback and regularity proofs are supplied by the same packet observer.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectedNormCaps

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceShortNorm (sourceNormCaps)
open TerminalSourceShortNormObserver (nameF sourceData source_norm_observations projected_source_real_sample_at)
open TerminalSourceProjectedCoordinates (projectedCoordinates)
open TerminalSourceProjectedCoordinateVariation (projectionObserverF projectionObserverData projectionPacketBounds
  projectionPacketDistances projection_observer_inputs)
open TerminalSourceShortObserver (tables sourceClock stacked_observations)
open TerminalRowGramVariation (entriesBounded)
open TerminalSourceProjectionObserver (source_caps_from_projected_order)
open TerminalWeightedGramNamedCovolume (raisedCapWith)
open GaussianCoefficientNameBounds (unit)
open GaussianRadiusExponentialName (input data)
open GaussianNamedPositiveExponentialOrder (realOrder)

/-- A named upper bound for the computed norm gives a finite cap on the
original projected sample at the determinant's observation clock. -/
theorem source_caps_at_projected_observation {n : ℕ} {Γ : List (Fm PTm n)}
    (a f : PR 2) (p F c b N k q S R A B z radius y : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (hi : Γ ⊢[PRAAx] input f radius y)
    (bound : Γ.map Fm.shift ⊢[PRAAx] projectionPacketBounds (ap2 a (var 0) (Syn.shift z))
      (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift q) (Syn.shift R))
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] projectionPacketDistances
      (ap2 a (var 1) (Syn.shift (Syn.shift z))) (ap2 a (var 0) (Syn.shift (Syn.shift z)))
      (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift q))
      (Syn.shift (Syn.shift A)*(unit (var 1)+unit (var 0))) (Syn.shift (Syn.shift B)*(unit (var 1)+unit (var 0)))
      (unit (var 1)*unit (var 0))) :
    let a' := projectionObserverF a
    let z' := projectionObserverData c N k q z
    let r := q*(R*q)
    let v := q*(A*q+R*B)
    let P := ap2 a (p+sourceClock b c N k S r v) z
    let norm := nameF (tables a')
    let sh (x : PTm n) := Syn.shift x
    let d := sourceData (sh F) (sh c) (sh b) (sh N) (sh k) (sh S) (sh r) (sh v) (sh z') (var 0)
    (Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh k) ⟶ realOrder norm (GaussianRadiusExponentialName.nameF f)
      d (data (sh radius) (sh y))) →
    (Γ ⊢[PRAAx] sourceNormCaps F (projectedCoordinates P c N k q) c b N k
      (raisedCapWith f p k radius y two)) := by
  intro a' z' r v P norm sh d cap
  have observations := projection_observer_inputs a c N k q R A B z bound error
  have rows := stacked_observations a' F c b N k S r v z' hb hf observations.1 observations.2
  have observed := source_norm_observations a' p F c b N k S r v z' hb rows.andE₁ rows.andE₂
  refine source_caps_from_projected_order norm f p F P c b N k q radius y d hi (.impI ?_) observed.2 cap
  let Δ := lt (var 0) (sh k) :: Γ.map Fm.shift
  have j : Δ ⊢[PRAAx] lt (var 0) (sh k) := Prf.hyp0
  simpa only [Δ, d, norm, P, z', a', r, v, sh, Syn.shift, subst_ap2, PTm.subst_add, PTm.subst_mul,
    TerminalSourceShortObserver.subst_sourceClock, TerminalSourceProjectedCoordinateVariation.subst_projectionObserverData,
    TerminalSourceProjectedCoordinates.subst_projectedCoordinates] using
    projected_source_real_sample_at a (sh p) (sh F) (sh c) (sh b) (sh N) (sh k) (sh q)
      (sh S) (sh R) (sh A) (sh B) (sh z) (var 0) (Order.shift_one_le hb).wk j

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectedNormCaps
