import New.Derivatives.Vacuum.RankOneVacuumFourierReadback

/-!
# The Fourier witness satisfies the original vacuum inequalities

At a specified theta-value cap the normalized Fourier witness reaches
the same local and archimedean estimates as the existence proof. To
reuse the exact source constant one must compare the theta-value cap
to that constant.
-/

noncomputable section

namespace New.Parameters

open NumberField Space Finset Real stdLattice

variable {P : Parameters} {s : ℕ} {Γ : Type} [Fintype Γ] {c : ℂ}

private theorem exists_rankOneVacuumSample_eq (P : Parameters) (s : ℕ)
    (x : Unit → 𝔸f (P.E s)) : ∃ ξ : P.E s,
      (stdSpace (P.E s) Unit).vacElem (finVec x) = P.rankOneVacuumSample s ξ := by
  let V := stdSpace (P.E s) Unit
  obtain ⟨γ, _, hγ⟩ : ∃ γ : Unit → P.E s, finiteImage γ - x ∈ stdLattice (P.E s) Unit ∧
      V.ϱ (finVec (finiteImage γ)) V.vacElem = V.ϱ (finVec x) V.vacElem :=
    exists_finiteImage_approx V.vacElem_mem_finitePart x
  have hV : V.vacElem (finVec (finiteImage γ)) = V.vacElem (finVec x) := by
    rw [← theta_rho, hγ, theta_rho]
  refine ⟨γ (), ?_⟩
  have eq : (fun _ : Unit => γ ()) = γ := funext fun i => by cases i; rfl
  exact hV.symm.trans (by simp only [rankOneVacuumSample, eq]; rfl)

/-- All finite adelic values of this same Fourier normalization obey
the global archimedean cap computed from the original theta-value cap. -/
theorem RankOneVacuumFourierWitness.norm_gal_le
    (W : P.RankOneVacuumFourierWitness s Γ c) (M : ℝ)
    (hM : ∀ (τ : Gal(ℂ/P.K)) (u : P.K),
      ‖τ (P.cmCurve.twistedTranslate 1 (u * P.cmPeriod) P.cmCurve.θ 0)‖ ≤ M)
    (σ : Gal(ℂ/P.K)) (x : Unit → 𝔸f (P.E s)) :
    ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
      rexp ((⌈M⌉₊ + 2 : ℕ) * P.q₁ s ^ 2) := by
  obtain ⟨ξ, hξ⟩ := exists_rankOneVacuumSample_eq P s x
  let N := P.q₁ s
  have hTerm (j : Γ) :
      ‖σ (P.rankOneVacuumFourierSummand s (W.gamma j) W.shift ξ)‖ ≤ rexp M ^ (N * N) := by
    unfold rankOneVacuumFourierSummand
    rw [map_mul, norm_mul, norm_map_selfDualAddChar, one_mul, map_prod, norm_prod]
    calc
      _ ≤ ∏ _k : Fin N, rexp M ^ N := by
        gcongr with k
        rw [map_pow, norm_pow]
        gcongr
        exact (hM σ _).trans (by linarith [add_one_le_exp M])
      _ = _ := by simp [pow_mul]
  rw [hξ, W.read_sample ξ, map_sum]
  calc
    _ ≤ ∑ _j : Γ, rexp M ^ (N * N) := norm_sum_le_of_le _ fun j _ => hTerm j
    _ = Fintype.card Γ * rexp M ^ (N * N) := by simp
    _ ≤ rexp N ^ (2*N) * rexp ⌈M⌉₊ ^ (N * N) := by
      have hCard : (Fintype.card Γ : ℝ) ≤ rexp N ^ (2*N) := by
        rw [W.card_gamma]
        simpa [Core.numInfPlaces, Fintype.card_prod, N] using P.sq_q₁_pow_card_infinitePlace_le s
      gcongr
      exact Nat.le_ceil M
    _ = _ := by
      simp only [← exp_nat_mul, ← exp_add, N, Parameters.q₁]
      push_cast
      congr 1
      ring

/-- The constructive witness has the exact original normalization
predicate whenever the theta cap fits within the fixed source cap. -/
theorem RankOneVacuumFourierWitness.isVacuumScale_of_theta_bound
    (W : P.RankOneVacuumFourierWitness s Γ c) (M : ℝ)
    (hM : ∀ (τ : Gal(ℂ/P.K)) (u : P.K),
      ‖τ (P.cmCurve.twistedTranslate 1 (u * P.cmPeriod) P.cmCurve.θ 0)‖ ≤ M)
    (hC : ⌈M⌉₊ + 2 ≤ P.vacuumBoundConst) : P.IsVacuumScale s c := by
  refine ⟨W.nonzero, W.norm_le_one, fun σ x => (W.norm_gal_le M hM σ x).trans ?_⟩
  gcongr

/-- A single archimedean constant works throughout the tower with the
Fourier witnesses selected for their finite arithmetic readback. This
retains the witness alongside the same kind of signed source bounds. -/
theorem exists_rankOneVacuumFourierNormalization (P : Parameters) :
    ∃ C : ℕ, ∀ s : ℕ, ∃ (Γ : Type) (inst : Fintype Γ) (c : ℂ),
      ∃ _W : @RankOneVacuumFourierWitness P s Γ inst c,
        ∀ (σ : Gal(ℂ/P.K)) (x : Unit → 𝔸f (P.E s)),
          ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ rexp (C * P.q₁ s ^ 2) := by
  obtain ⟨M, hM⟩ := P.exists_norm_gal_torsion_value_le
  refine ⟨⌈M⌉₊ + 2, fun s => ?_⟩
  obtain ⟨Γ, inst, c, ⟨W⟩⟩ := P.exists_rankOneVacuumFourierWitness s
  exact ⟨Γ, inst, c, W, W.norm_gal_le M hM⟩

end New.Parameters

end
