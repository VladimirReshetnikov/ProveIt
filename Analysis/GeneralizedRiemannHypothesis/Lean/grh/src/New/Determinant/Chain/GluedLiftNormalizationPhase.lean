import New.Determinant.Chain.LiftNormalizationPhase

/-!
# Homogeneous normalization through the original glued upper lift

The same jet and vacuum scale factors also pass through the tensor
gluing and the double-lift recursion defining the actual composite lift.
-/

noncomputable section

namespace New

open Finset TensorProduct

open scoped BigOperators TensorProduct

namespace TensorChain

variable {S : ℕ → Type} {M : ℕ → Type*}
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)]
    (b : ∀ j, S j →ₗ[ℂ] M j →ₗ[ℂ] M (j+1)) (u : ℕ → ℂ)

private theorem lift_scaled_maps (x : M 0) (m : ℕ) :
    lift (fun j => u j • b j) x m = (∏ j ∈ range m, u j) • lift b x m := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero, one_smul]
    rfl
  | succ m ih =>
    refine TensorProduct.ext' (M := S m) (N := TensorChain S m) fun y z => ?_
    change (u m • b m) y (lift (fun j => u j • b j) x m z) =
      (∏ j ∈ range (m+1), u j) • b m y (lift b x m z)
    rw [ih]
    simp only [LinearMap.smul_apply, map_smul, smul_smul, Finset.prod_range_succ]

private theorem liftInPairs_scaled_maps (j : ℕ) :
    liftInPairs (fun i => u i • b i) j = (u (2*j) * u (2*j+1)) • liftInPairs b j := by
  apply TensorProduct.ext'
  intro s t
  apply LinearMap.ext
  intro x
  rw [LinearMap.smul_apply, LinearMap.smul_apply, liftInPairs_tmul, liftInPairs_tmul]
  simp only [LinearMap.smul_apply, map_smul, smul_smul, mul_comm]

end TensorChain

private theorem prod_pairs (u : ℕ → ℂ) (r : ℕ) :
    (∏ j ∈ range r, u (2*j) * u (2*j+1)) = ∏ j ∈ range (2*r), u j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, ih, mul_assoc]

namespace Data

variable {P : Parameters} (D : Data P)

private def vacuumPhase (v : ℂ) (j : ℕ) :=
  v ^ Fintype.card (D.X (j+1) × D.X j)

private def jetPhase (u : ℂ) (j : ℕ) :=
  u ^ boxes D.columnCount (Fintype.card (D.X (j+1)))

/-- The actual gluing operation with the phase changed in each vacuum
factor, keeping the same source support and weights. -/
def phaseGluedTensor (v : ℂ) (Ψ : D.Translations →₀ ℂ) : D.ChainTensor :=
  Ψ.sum fun x c =>
    c • TensorChain.pure (D.gluedDoubleLiftDatum
      (fun j => D.vacuumPhase v j • D.translateDatum x j)) (D.ϱ+1)

/-- The source gluing is linear on each pair, so vacuum phases factor
out of the exact glued tensor. -/
theorem phaseGluedTensor_eq (v : ℂ) (Ψ : D.Translations →₀ ℂ) :
    D.phaseGluedTensor v Ψ =
      (∏ j ∈ range D.m, D.vacuumPhase v j) • D.gluedTensor Ψ := by
  have hm : D.m = 2*(D.ϱ+1) := by
    rw [D.m_eq_two_mul_varrho_add_two]
    omega
  rw [hm, ← prod_pairs]
  simp only [phaseGluedTensor, gluedTensor, Finsupp.sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold gluedVacuum
  rw [TensorChain.pure_smul (D.gluedDoubleLiftDatum (D.translateDatum x))
    (fun i => D.vacuumPhase v (2*i) * D.vacuumPhase v (2*i+1)) (D.ϱ+1)]
  · exact smul_comm _ _ _
  · intro j _
    unfold gluedDoubleLiftDatum
    rw [TensorProduct.smul_tmul_smul, map_smul]

/-- The original paired tensor lift with its jet scale phase. -/
def phaseChainOfTensor (ϑ : D.TameChar) (φ : D.FormX 0) (u : ℂ) :
    D.ChainTensor →ₗ[ℂ] D.FormX (2*D.ϱ+2) :=
  TensorChain.lift
    (TensorChain.liftInPairs fun j => ((D.liftKernel ϑ j).scaleJets (D.jetPhase u j)).lift)
    φ (D.ϱ+1)

set_option maxHeartbeats 800000 in
/-- The same jet phase is the product of the per-edge Schur degrees
even when the chain is evaluated on the glued tensor. -/
theorem phaseChainOfTensor_eq (ϑ : D.TameChar) (φ : D.FormX 0) (u : ℂ) :
    D.phaseChainOfTensor ϑ φ u =
      (∏ j ∈ range D.m, D.jetPhase u j) • D.chainOfTensor ϑ φ := by
  let b := fun j => (D.liftKernel ϑ j).lift
  have hi (j : ℕ) : ((D.liftKernel ϑ j).scaleJets (D.jetPhase u j)).lift = D.jetPhase u j • b j := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact Kernel.scaleJets_lift _ _ _ _
  have hp : (TensorChain.liftInPairs fun j => ((D.liftKernel ϑ j).scaleJets (D.jetPhase u j)).lift) =
      fun i => (D.jetPhase u (2*i) * D.jetPhase u (2*i+1)) • TensorChain.liftInPairs b i := by
    rw [show (fun j => ((D.liftKernel ϑ j).scaleJets (D.jetPhase u j)).lift) =
      (fun j => D.jetPhase u j • b j) from funext hi]
    exact funext (TensorChain.liftInPairs_scaled_maps b (D.jetPhase u))
  unfold phaseChainOfTensor chainOfTensor
  have hm : 2*(D.ϱ+1) = D.m := by rw [D.m_eq_two_mul_varrho_add_two]; omega
  rw [hp, TensorChain.lift_scaled_maps, prod_pairs]
  exact congrArg (fun a : ℂ => a • TensorChain.lift (TensorChain.liftInPairs b) φ (D.ϱ+1))
    (congrArg (fun n => ∏ j ∈ range n, D.jetPhase u j) hm)

/-- Rescaling the two normalizations in the actual glued and restricted
upper lift has the same common scalar as the finite weak-chain expansion. -/
theorem compositeLift_scaled_phases (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ)
    (φ : D.SourceForm) (u v : ℂ) :
    restrictToYOfEq D.m_eq_two_mul_varrho_add_two
      (D.phaseChainOfTensor ϑ φ u (D.phaseGluedTensor v Ψ)) =
        D.upperChainPhase u v • D.compositeLift ϑ Ψ φ := by
  unfold compositeLift upperChainPhase
  simp only [D.phaseChainOfTensor_eq, D.phaseGluedTensor_eq, LinearMap.smul_apply,
    map_smul, smul_smul, ← Finset.prod_mul_distrib, jetPhase, vacuumPhase]
  exact congrArg (fun a : ℂ => a • D.compositeLift ϑ Ψ φ)
    (Finset.prod_congr rfl fun j _ => mul_comm _ _)

end Data

end New

end
