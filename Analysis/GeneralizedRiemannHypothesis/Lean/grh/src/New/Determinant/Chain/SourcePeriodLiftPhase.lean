import New.Determinant.Chain.ChowlaSelbergPhase
import New.Determinant.Chain.GluedLiftNormalizationPhase

/-!
# The original composite lift with a comparison Chowla–Selberg unit

Replacing the unit inside the actual period formula produces the same
homogeneous factor in the original theta kernels and paired lift.
-/

noncomputable section

namespace New.Data

open Finset

open scoped BigOperators

variable {P : Parameters} (D : Data P)

/-- The original theta kernel, replacing only the unit in the literal
source period scale. The lift characters and groups are unchanged. -/
def liftKernelWithPeriodUnit (ϑ : D.TameChar) (c : ℂ) (j : ℕ) :
    Kernel (D.X j) (D.X (j + 1)) D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
      (D.levelX j) (D.homX j).finitePart := by
  obtain weight :
      (D.chainChar ϑ j.succ).HasWeight (-D.liftWeight j.succ ·)
        (D.liftTamePart (ϑ.pow j.succ) j.succ) := D.hasWeight_liftChar
  exact thetaKernel (D.isLiftWeight_columnCount j)
    (star ↑D.piMBar * ((P.vacuumRoot D.towerExp / c) * P.areaScale / P.cmPeriod))
    (by
      convert weight.hasWeight_rankTwist (n := D.X j)
      grind [lastEntry, card_X])
    weight.hasWeight_rankTwist (D.levelX j)

/-- The exact change in the original kernel at each edge. -/
theorem liftKernelWithPeriodUnit_eq (ϑ : D.TameChar) (c : ℂ) (j : ℕ) :
    D.liftKernelWithPeriodUnit ϑ c j =
      (D.liftKernel ϑ j).scaleJets
        ((P.chowlaSelbergUnit / c) ^ boxes D.columnCount (Fintype.card (D.X (j+1)))) := by
  unfold liftKernelWithPeriodUnit liftKernel
  rw [P.jetScale_replace_chowlaSelbergUnit, mul_left_comm _ (P.chowlaSelbergUnit / c)]
  exact thetaKernel_mul_scale _ _ _ _ _

/-- Substituting the comparison unit into the actual glued composite
lift factors out one scalar, independent of the source form and weights. -/
theorem compositeLiftWithPeriodUnit_eq (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ)
    (φ : D.SourceForm) (c : ℂ) :
    restrictToYOfEq D.m_eq_two_mul_varrho_add_two
      (TensorChain.lift (TensorChain.liftInPairs (fun j => (D.liftKernelWithPeriodUnit ϑ c j).lift))
        φ.val (D.ϱ+1) (D.gluedTensor Ψ)) =
      D.upperChainPhase (P.chowlaSelbergUnit / c) 1 • D.compositeLift ϑ Ψ φ := by
  simp only [D.liftKernelWithPeriodUnit_eq]
  change restrictToYOfEq D.m_eq_two_mul_varrho_add_two
    (D.phaseChainOfTensor ϑ φ.val (P.chowlaSelbergUnit / c) (D.gluedTensor Ψ)) = _
  rw [D.phaseChainOfTensor_eq, LinearMap.smul_apply, map_smul]
  simp only [upperChainPhase, one_pow, mul_one]
  rfl

end New.Data

end
