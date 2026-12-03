import New.UpperBound.Kernels.ProjectiveLiftMarkedNeighbors

/-!
# Transfer of projective marked-neighbor estimates through the lift chain

The original transfer operators act linearly on the projective data.
The same stage anchor works for every partial list of transferred
primes. Restoring the original stage data gives the original restricted
chain bound with exactly the source scaled Hecke operators.
-/

noncomputable section

open NumberField

namespace New.Data

open Finset Real Gf Parameters Kernel Space

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} {Λ : Finset (FinPlace D.E)}

open scoped Classical in
/-- The original Hecke-transfer operators give the denominator-weighted
bounds on the actual projective data. One marked anchor per stage
works for every partial list of transferred primes. -/
theorem IsWeakChainDatum.exists_projective_lift_eq_chain_scaledHeckeOperator
    (H : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsMarked Λ) :
    ∃ (b : ℕ → ℕ) (u₀ : ∀ j, D.X (j + 1) × D.X j → 𝔸f D.E),
      (∀ j, p.Coprime (b j) ∧ b j • u₀ j ∈ stdLattice D.E (D.X (j + 1) × D.X j) ∧
        (D.homX j).vacElem (finVec (u₀ j)) ≠ 0) ∧
      ∀ (j : ℕ) {L : List Λ}, L.Nodup →
        ∃ t : Module.End ℂ (D.homX j).finitePart, ∀ x ∈ Ψ.support,
          let newDatum := t (D.translateDatum x j)
          let k := D.liftKernel ϑ j
          let C (e : ℕ) := chain (D.liftKernel ϑ) (D.translateDatum x) e
          (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
            k.ω (a, b) newDatum = t (k.ω (a, b) (D.translateDatum x j))) ∧
          (∀ y : D.SourceForm,
            k.lift newDatum (C j y.val) = C (j + 1) ((L.map hΛ.scaledHeckeOperator).prod y)) ∧
          ∀ (d : ℤ) (g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val)), j < D.m →
            (∀ l : Λ,
              if l ∈ L then
                g l = 1
              else
                ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) →
            k.ω (1, ofSplitPlaces hΛ.star_notMem g) (t (D.projectiveTranslateDatum x j (u₀ j) d)) ∈
              k.raises (p := p) 1 1
                (‖(d : ℂ_[p])‖ * (p ^ ((L.map fun l : Λ ↦
                  (D.transferExponent p - heckeScalingExponent l.val : ℝ)).sum +
                    ∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j) : ℝ)) := by
  obtain ⟨b, u₀, hu₀, hNeighbors⟩ := H.exists_projectiveRaises_at_markedNeighbors hQ hΛ
  refine ⟨b, u₀, hu₀, fun j {L} hL ↦ ?_⟩
  let A : ℂ := intVacuum (D.homX j) (finVec (u₀ j))
  have hA : A ≠ 0 := intVacuum_anchor_ne_zero (D.homX j) (u₀ j) (hu₀ j).2.2
  obtain ⟨t, ht⟩ := H.exists_lift_eq_chain_scaledHeckeOperator_of_neighborRaises hQ hΛ j hL
    (C₀ := ‖ιₚ A‖) (norm_nonneg _) fun x hx g _ hg ↦ by
      have hRestore : A • D.projectiveTranslateDatum x j (u₀ j) 1 = D.translateDatum x j := by
        simpa [A, projectiveVacuumRestore] using
          D.restore_projectiveTranslateDatum x j (u₀ j) (hu₀ j).2.2 (d := 1) one_ne_zero
      rw [← hRestore, map_smul]
      refine (D.liftKernel ϑ j).smul_mem_raises (hNeighbors x hx j 1 hg) ?_
      simp
  refine ⟨t, fun x hx ↦ ?_⟩
  obtain ⟨hComm, hLift, hRaises⟩ := ht x hx
  refine ⟨hComm, hLift, fun d g hj hg ↦ ?_⟩
  rw [projectiveTranslateDatum, map_smul, map_smul]
  refine (D.liftKernel ϑ j).smul_mem_raises (hRaises g hj hg) ?_
  rw [map_div₀, map_intCast, norm_div, ← mul_assoc,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ((map_ne_zero ιₚ).mpr hA))]

/-- Restore the source lift chain from the transferred projective
data. The result is the original restricted chain on the original
scaled Hecke power, with its marked-place gauge. -/
theorem IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow_projective
    (H : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsMarked Λ)
    (d : ℕ → ℤ) (hd : ∀ j < D.m, d j ≠ 0)
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by
  classical
  obtain ⟨b, u₀, hu₀, hTransfer⟩ := H.exists_projective_lift_eq_chain_scaledHeckeOperator hQ hΛ
  refine H.gaugeLe_scaledHeckeOperator_pow_of_stageTransfer hQ hΛ hv fun j ↦ ?_
  obtain ⟨t, ht⟩ := hTransfer j Λ.attach.nodup_toList
  refine ⟨t, fun x hx ↦ ?_⟩
  obtain ⟨hComm, hLift, hRaises⟩ := ht x hx
  refine ⟨hComm, hLift, fun hj ↦ ?_⟩
  have hProj : t (D.projectiveTranslateDatum x j (u₀ j) (d j)) ∈
      (D.liftKernel ϑ j).raises (p := p) 1 1
        (‖(d j : ℂ_[p])‖ * (p ^ (#Λ * D.transferExponent p + liftLoss Λ j) : ℝ)) := by
    simpa [← Nat.cast_sum, sum_attach, -List.map_subtype, Prod.mk_one_one] using
      hRaises (d j) 1 hj (by simp)
  have hRestore :
      projectiveVacuumRestore (D.homX j) (u₀ j) (d j) •
        t (D.projectiveTranslateDatum x j (u₀ j) (d j)) = t (D.translateDatum x j) := by
    rw [← map_smul, D.restore_projectiveTranslateDatum x j (u₀ j) (hu₀ j).2.2 (hd j hj)]
  rw [← hRestore]
  refine (D.liftKernel ϑ j).smul_mem_raises hProj ?_
  rw [← mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (norm_projectiveVacuumRestore_mul_denominator_le_one (D.homX j) (u₀ j) (hd j hj))
    (Real.rpow_nonneg (by positivity) _)

end New.Data
