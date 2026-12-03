import New.UpperBound.Divisibility.MarkedHeckeTransferFiniteStages

/-!
# The restricted lift chain with the live Hecke-transfer losses

The finite-row stage operators are chosen only on the live stages and
are extended by the identity. Their chain has the original scaled
Hecke power on its source and the sum of the live-stage losses.
-/

noncomputable section

namespace New.Data

open NumberField Finset Real Gf Kernel
open scoped Classical

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- The original restricted chain on the original scaled Hecke power
has the stage-specific loss supplied by the finite transfer rows. -/
theorem IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow_finite_transfer
    (H : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsMarked Λ)
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 ((p : ℝ) ^ ∑ j ∈ range D.m,
        (#Λ * ↑((j + 1) * (D.f * D.ceilLogLifts p * D.t)) + liftLoss Λ j))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by
  let Y : Module.End embValRing D.SourceForm := (Λ.attach.toList.map hΛ.scaledHeckeOperator).prod
  let r (j : ℕ) : ℝ := #Λ * ↑((j + 1) * (D.f * D.ceilLogLifts p * D.t)) + liftLoss Λ j
  have hStage (j : Fin D.m) :=
    H.exists_lift_eq_chain_scaledHeckeOperator_of_finite_transfer hQ hΛ j.val j.isLt
      Λ.attach.nodup_toList
  choose S hS using hStage
  let T (j : ℕ) : Module.End ℂ (D.homX j).finitePart :=
    if hj : j < D.m then S ⟨j, hj⟩ else 1
  have hTransfer (j : ℕ) (hj : j < D.m) (x : D.Translations) (hx : x ∈ Ψ.support)
      (y : D.SourceForm) :
      (D.liftKernel ϑ j).lift (T j (D.translateDatum x j))
          (chain (D.liftKernel ϑ) (D.translateDatum x) j y.val) =
        chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) (Y y) := by
    simpa only [T, dite_eq_left hj, Y] using (hS ⟨j, hj⟩ x hx).2.1 y
  have hChain (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) (hj : j ≤ D.m) :
      chain (D.liftKernel ϑ) (fun e ↦ T e (D.translateDatum x e)) j v =
        chain (D.liftKernel ϑ) (D.translateDatum x) j ((Y ^ j) v) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < D.m := Nat.lt_of_succ_le hj
      rw [pow_succ', Module.End.mul_apply, ← hTransfer j hj' x hx, ← ih hj'.le]
      simp [chain, compUpTo]
  have hFinal (x : D.Translations) (hx : x ∈ Ψ.support) :=
    hChain x hx D.m le_rfl
  have hComb : restrictedChain ϑ Ψ ((Y ^ D.m) v) =
      D.restrictToY (chainCombination ϑ Ψ (fun x j ↦ T j (D.translateDatum x j)) D.m v) := by
    simp +contextual [restrictedChain, Finsupp.sum, hFinal]
  have hComm (j : ℕ) (x : D.Translations) (hx : x ∈ Ψ.support) (a : D.levelX j)
      (b : Gf D.E (D.X (j + 1))) (hb : b ∈ D.levelX (j + 1)) :
      (D.liftKernel ϑ j).ω (a, b) (T j (D.translateDatum x j)) =
        T j ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j)) := by
    by_cases hj : j < D.m
    · simpa only [T, dite_eq_left hj] using
        (hS ⟨j, hj⟩ x hx).1 a b (D.isLevel_levelX.le hb)
    · simp [T, hj]
  have hRaise (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) (hj : j < D.m) :
      T j (D.translateDatum x j) ∈ (D.liftKernel ϑ j).raises 1 1 ((p : ℝ)^r j) := by
    have h := (hS ⟨j, hj⟩ x hx).2.2 1 (by simp)
    simpa [r, T, hj, ← Nat.cast_sum, sum_attach, -List.map_subtype, Prod.mk_one_one] using h
  obtain ⟨_, hp_N, _⟩ := hΛ.not_dvd_M_mul_N
  have hvGauge : GaugeLe 1 1 v.val := hv.2
  change GaugeLe 1 ((p : ℝ)^∑ j ∈ range D.m, r j) (restrictedChain ϑ Ψ ((Y ^ D.m) v))
  rw [hComb]
  exact GaugeLe.restrictToY D hp_N (H.gaugeLe_chain hQ T hComm 1 hRaise hvGauge)

end New.Data
