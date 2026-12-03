import New.Reduction.ThetaTargetGauge

/-!
# Class representatives for the target local gauge

The right-level character has unit norm at each p-adic place. Together with
the rational left-equivariance and right-integral invariance of the gauge,
this reduces the fixed-twist local condition to its actual class list.
-/

noncomputable section

namespace New.Data

open NormedField Space Matrix DoubleCoset LevelPlaces.LevelForm

set_option maxHeartbeats 800000

variable {P : Parameters} {D : Data P}

/-- For a fixed twist, the gauge at any point equals the gauge at the
original chosen representative of its class. -/
theorem theta_gauge_eq_class_rep (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
    (y : D.targetForms) (g : Gf D.E (D.Y D.m)) :
    letI := ι.place
    let K := levelOf (D.levelPlaces ϑ.toTameChar).placeAt (lastResidueLevel ϑ.toTameChar)
    let c : StdClasses K := DoubleCoset.mk stdRatPoints K g
    weylGauge D.columnsY (D.lastEntry D.m) g (D.Θ ϑ y g) =
      weylGauge D.columnsY (D.lastEntry D.m) c.out (D.Θ ϑ y c.out) := by
  let := ι.place
  let H := lastResidueLevel ϑ.toTameChar
  let w := (D.levelPlaces ϑ.toTameChar).placeAt
  let K := levelOf w H
  let c : StdClasses K := DoubleCoset.mk stdRatPoints K g
  let z := c.out
  let φ := D.Θ ϑ y
  change weylGauge D.columnsY (D.lastEntry D.m) g (φ g) =
    weylGauge D.columnsY (D.lastEntry D.m) z (φ z)
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, hg⟩ := rel_iff.1 (c.eq_mk_iff_out.1 (rfl : c = DoubleCoset.mk stdRatPoints K g))
  have h_right : φ (z * k) = (lastLevelChar ϑ.toTameChar (levelOf.reduction w H ⟨k, hk⟩)) • φ z := by
    have h := mem_levelSpace.1 φ.prop ⟨k, hk⟩
    exact congrArg (fun f => f.val z) h
  have h_left : φ (stdEmbFin γ * (z * k)) =
      (stdSpace D.E (D.Y D.m)).weightRep D.columnsY (D.lastEntry D.m) γ (φ (z*k)) :=
    φ.val.prop.2 γ (z*k)
  have h_unit : ‖ι.place.ιₚ (lastLevelChar ϑ.toTameChar (levelOf.reduction w H ⟨k, hk⟩))‖ = 1 :=
    (ι.place.ιₚ.isOfFinOrder ((lastLevelChar ϑ.toTameChar).isOfFinOrder
      (isOfFinOrder_of_finite (levelOf.reduction w H ⟨k, hk⟩)))).norm_eq_one
  have h_integral : k ∈ integralAbove (D.Y D.m) ι.prime :=
    stdLevel_le_localLevel (mem_levelOf.mp hk).1
  rw [hg, mul_assoc, h_left, weylGauge_embFin, h_right,
    weylGauge_mul_of_mem_integralAbove _ h_integral, weylGauge_smul, h_unit, one_mul]

/-- At every allowed twist, use the coordinatewise gauge test at the
finite chosen representatives. -/
theorem mem_integralVectors_targetLattice_class_gauge_coordinates {ι : PrimePadicIso} {y : D.targetForms} :
    y ∈ D.targetLattice.integralVectors ι ↔
      ∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ →
        ∀ (c : StdClasses (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (lastResidueLevel ϑ.toTameChar))) i,
          ‖targetGaugeCoordinates ι c.out (D.Θ ϑ y c.out) i‖ ≤ 1 := by
  rw [mem_integralVectors_targetLattice_gauge_coordinates]
  refine ⟨fun h ϑ hϑ c i => h ϑ hϑ c.out i, ?_⟩
  intro h ϑ hϑ g
  let := ι.place
  rw [← target_gauge_le_one_iff ι, theta_gauge_eq_class_rep ι ϑ y g, target_gauge_le_one_iff ι]
  exact h ϑ hϑ _

end New.Data

end
