import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctanBranchRegularity
import IPRADerivations.Analysis.Trigonometry.Arctangent.PartialSums.GaussianArctangentPartialQuadrature

/-!
# The native arctangent name agrees with the literal Machin branch

At the reciprocal endpoint (1/b), the original quadrature sample is
the sum of its original increments over exactly the grid used in the
Machin comparison. The original name's regularity transports this cofinal
readback to cross-equivalence at arbitrary original precisions.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanNativeNameBridge

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterArctanQuadratureClock (meshStage meshSize mesh_positive branchF)
open CharacterArctanBranchRegularity (gridReadback cross_from_grid_readback)
open CharacterArctanFiniteComparison (gridSum)
open GaussianNameEquivalence (crossEquivalent)


variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exact observation of the native sampler on the cofinal reciprocal grid. -/
theorem sample_grid_at (b p : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ap2 GaussianArctangentPartialQuadrature.nameF (meshStage p) (GaussianArctangentPartialQuadrature.data one b) ≐ gridSum b (meshSize p) := by
  let N := meshSize p
  let M := b*N
  have hN := mesh_positive (Γ := Γ) p
  have hs : Γ ⊢[PRAAx] ap2 GaussianArctangentPartialQuadrature.nameF (meshStage p) (GaussianArctangentPartialQuadrature.data one b) ≐
      GaussianArctangentExponentialPrefix.prefixValue (one*N) M (GaussianArctangentPartialQuadrature.clearing M) :=
    GaussianArctangentPartialQuadrature.sample_at (meshStage p) one b
  have hp := GaussianArctangentPartialQuadrature.prefix_as_sum (one*N) M (GaussianArctangentPartialQuadrature.clearing M)
    (GaussianArctangentPartialQuadrature.observation_source b N hb hN) (mul_le_mul_right N hb)
  have hl : Γ ⊢[PRAAx] one*N ≐ N := by ipra_ring
  have hr : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum GaussianArctangentPartialQuadrature.rowBody (one*N) M ≐ gridSum b N :=
    GaussianRationalFiniteSum.sum_index_congr GaussianArctangentPartialQuadrature.rowBody hl (.eqRefl M)
  exact hs.eqTrans (hp.eqTrans hr)

theorem native_grid_readback (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] gridReadback GaussianArctangentPartialQuadrature.nameF (GaussianArctangentPartialQuadrature.data one b) b := by
  refine .allI ?_
  have hb' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift b) := by
    simpa [Fm.shift, Syn.shift] using hb.shift
  simpa only [Syn.shift, GaussianArctangentPartialQuadrature.subst_data, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using sample_grid_at (Syn.shift b) (var 0) hb'

/-- The exact original reciprocal arctangent name is the Machin branch. -/
theorem native_cross (b : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] crossEquivalent GaussianArctangentPartialQuadrature.nameF branchF (GaussianArctangentPartialQuadrature.data one b) b := by
  have hb' : Γ ⊢[PRAAx] le one b := le_trans (le_of_eq_add (d := num 4) (by ipra_ring)) hb
  exact cross_from_grid_readback GaussianArctangentPartialQuadrature.nameF (GaussianArctangentPartialQuadrature.data one b) b
    (GaussianArctangentPartialQuadrature.name_regular one b hb' hb') hb (native_grid_readback b hb')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanNativeNameBridge
