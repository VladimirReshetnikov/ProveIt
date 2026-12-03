import New.Reduction.IntegralTargetForms

/-!
# Point coordinates for the local gauge of the target lattice

The local coefficients are the Weyl matrix of the actual adelic inverse,
under the weight-place embeddings occurring in the gauge. The unit bound
is imposed on each coordinate for every allowed twist.
-/

noncomputable section

set_option maxHeartbeats 240000

namespace New.Data

open LevelPlaces.LevelForm Space NormedField Matrix
open scoped BigOperators Matrix

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} {D : Data P}

/-- The local coordinates of a value vector moved by the actual adelic inverse. -/
def targetGaugeCoordinates (ι : PrimePadicIso) (g : Gf D.E (D.Y D.m))
    (u : WeylIndex (D.Y D.m) D.columnsY → ℂ) : WeylIndex (D.Y D.m) D.columnsY → ℂ_[ι.prime] :=
  weylRep D.columnsY (D.lastEntry D.m) (fun τ ↦
    GeneralLinearGroup.map (adeleExtension (weightEmbedding ι.place.ιₚ τ)) g⁻¹.val) *ᵥ
    (ι.place.ιₚ ∘ u)

/-- The local unit gauge is the collection of the unit bounds on the exact
adelic inverse matrix applied to the embedded value vector. -/
theorem target_gauge_le_one_iff (ι : PrimePadicIso) (g : Gf D.E (D.Y D.m))
    (u : WeylIndex (D.Y D.m) D.columnsY → ℂ) :
    letI := ι.place
    weylGauge D.columnsY (D.lastEntry D.m) g u ≤ 1 ↔
      ∀ i, ‖targetGaugeCoordinates ι g u i‖ ≤ 1 := by
  let := ι.place
  exact pi_norm_le_iff_of_nonneg zero_le_one

/-- The target lattice's allowed twists impose the actual inverse-action
coordinate conditions on the corresponding lifted point values. -/
theorem mem_integralVectors_targetLattice_gauge_coordinates {ι : PrimePadicIso} {y : D.targetForms} :
    y ∈ D.targetLattice.integralVectors ι ↔
      ∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ →
        ∀ (g : Gf D.E (D.Y D.m)) i, ‖targetGaugeCoordinates ι g (D.Θ ϑ y g) i‖ ≤ 1 := by
  rw [mem_integralVectors_targetLattice]
  let := ι.place
  change (∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ →
    ∀ g, weylGauge D.columnsY (D.lastEntry D.m) g (D.Θ ϑ y g) ≤ 1) ↔ _
  simp only [target_gauge_le_one_iff ι]

end New.Data

end
