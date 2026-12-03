import New.UpperBound.Divisibility.ChainValuation

/-!
# Restoring the magnitude of a projectively normalized vacuum lift

A projective numerator is the integral vacuum divided by a nonzero
marked sample and multiplied by an integer denominator. The original
source datum is restored by the ratio of that sample to the denominator.
At a finite place the numerator gauge must be tested with the norm
of the same denominator. With this weighting the original chain's
gauge bound is recovered at all primes.
-/

noncomputable section

namespace New.Parameters

open Space NumberField Module Real

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} (V : Space (P.E s) n ε)

/-- The scalar restoring the original magnitude from a projective
numerator with the indicated anchor and denominator. -/
def projectiveVacuumRestore (u : n → 𝔸f (P.E s)) (d : ℤ) : ℂ :=
  intVacuum V (finVec u) / (d : ℂ)

/-- The required inverse exists at every source sample with nonzero
raw vacuum value. -/
theorem intVacuum_anchor_ne_zero (u : n → 𝔸f (P.E s))
    (hu : V.vacElem (finVec u) ≠ 0) :
    intVacuum V (finVec u) ≠ 0 := by
  simp only [intVacuum, V.smul_apply]
  exact mul_ne_zero (pow_ne_zero _ (P.vacuumScale_ne_zero s)) hu

/-- The restoration norm times the numerator's denominator norm is
at most one at every finite place of the original source. -/
theorem norm_projectiveVacuumRestore_mul_denominator_le_one [V.IsStd]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (u : n → 𝔸f (P.E s))
    {d : ℤ} (hd : d ≠ 0) :
    ‖ιₚ (projectiveVacuumRestore V u d)‖ * ‖(d : ℂ_[p])‖ ≤ 1 := by
  have hdC : (d : ℂ_[p]) ≠ 0 := by exact_mod_cast hd
  rw [projectiveVacuumRestore, map_div₀, map_intCast, norm_div,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hdC)]
  exact norm_intVacuum_le_one

/-- The cost of restoring an unweighted numerator is at most the
prime power dividing its integer denominator. -/
theorem norm_projectiveVacuumRestore_le_primePower [V.IsStd]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (u : n → 𝔸f (P.E s))
    {d : ℤ} (hd : d ≠ 0) :
    ‖ιₚ (projectiveVacuumRestore V u d)‖ ≤ (p : ℝ) ^ padicValNat p d.natAbs := by
  have hdAbs : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hNorm : ‖(d : ℂ_[p])‖ = ‖(d.natAbs : ℂ_[p])‖ := by
    cases d with
    | ofNat n => simp
    | negSucc n =>
      change ‖((Int.negSucc n : ℤ) : ℂ_[p])‖ = ‖((n + 1 : ℕ) : ℂ_[p])‖
      rw [Int.cast_negSucc, norm_neg]
  have h := norm_projectiveVacuumRestore_mul_denominator_le_one V u hd
  rw [hNorm, norm_natCast_eq_inv_pow_padicValNat hdAbs, inv_pow] at h
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpPow := pow_pos hp (padicValNat p d.natAbs)
  simpa only [one_div, inv_inv] using (le_div_iff₀ (inv_pos.mpr hpPow)).2 h

/-- All complex conjugates of the same restoration scalar have the
original archimedean cap divided by the denominator's absolute value. -/
theorem norm_projectiveVacuumRestore_le [V.IsStd] (u : n → 𝔸f (P.E s))
    (d : ℤ) (σ : ℂ ≃+* ℂ) :
    ‖σ (projectiveVacuumRestore V u d)‖ ≤
      Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ Fintype.card n / d.natAbs := by
  rw [projectiveVacuumRestore, map_div₀, map_intCast, norm_div, Complex.norm_intCast,
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact div_le_div_of_nonneg_right (norm_ringEquiv_intVacuum_le σ) (by positivity)

end New.Parameters

namespace New.Data

open Space NumberField Parameters Real

variable {P : Parameters} (D : Data P)

/-- The numerator-scaled version of the literal translated lift datum. -/
def projectiveTranslateDatum (x : D.Translations) (j : ℕ)
    (u : D.X (j + 1) × D.X j → 𝔸f D.E) (d : ℤ) : (D.homX j).finitePart :=
  ((d : ℂ) / intVacuum (D.homX j) (finVec u)) • D.translateDatum x j

/-- Restoring the magnitude gives the actual original translated datum. -/
theorem restore_projectiveTranslateDatum (x : D.Translations) (j : ℕ)
    (u : D.X (j + 1) × D.X j → 𝔸f D.E) (hu : (D.homX j).vacElem (finVec u) ≠ 0)
    {d : ℤ} (hd : d ≠ 0) :
    projectiveVacuumRestore (D.homX j) u d • D.projectiveTranslateDatum x j u d =
      D.translateDatum x j := by
  have hAnchor := intVacuum_anchor_ne_zero (D.homX j) u hu
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [projectiveTranslateDatum, projectiveVacuumRestore, smul_smul]
  have hScale :
      intVacuum (D.homX j) (finVec u) / (d : ℂ) *
        ((d : ℂ) / intVacuum (D.homX j) (finVec u)) = 1 := by field_simp
  rw [hScale, one_smul]

variable {D} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Testing the projective numerator with the denominator norm restores
the unchanged gauge bound of the original individual lift. -/
theorem translateDatum_mem_raises_of_projective {ϑ : D.Twist}
    (x : D.Translations) (j : ℕ)
    (u : D.X (j + 1) × D.X j → 𝔸f D.E) (hu : (D.homX j).vacElem (finVec u) ≠ 0)
    {d : ℤ} (hd : d ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hProj : D.projectiveTranslateDatum x j u d ∈
      (D.liftKernel ϑ j).raises (p := p) 1 1 (‖(d : ℂ_[p])‖ * B)) :
    D.translateDatum x j ∈ (D.liftKernel ϑ j).raises (p := p) 1 1 B := by
  rw [← D.restore_projectiveTranslateDatum x j u hu hd]
  apply (D.liftKernel ϑ j).smul_mem_raises hProj
  rw [← mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (norm_projectiveVacuumRestore_mul_denominator_le_one (D.homX j) u hd) hB

/-- The original signed chain gauge follows from the corresponding
denominator-weighted tests on its projective numerator data. The local
stage bounds and the original restricted chain remain the same. -/
theorem IsWeakChainDatum.gaugeLe_restrictedChain_of_projectiveRaises
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hN : p ≠ D.N) {r : ℕ → ℝ}
    (u : ∀ j, D.X (j + 1) × D.X j → 𝔸f D.E) (d : ℕ → ℤ)
    (hu : ∀ j < D.m, (D.homX j).vacElem (finVec (u j)) ≠ 0)
    (hd : ∀ j < D.m, d j ≠ 0)
    (hProj : ∀ x ∈ Ψ.support, ∀ j < D.m,
      D.projectiveTranslateDatum x j (u j) (d j) ∈
        (D.liftKernel ϑ j).raises (p := p) 1 1 (‖(d j : ℂ_[p])‖ * (p : ℝ) ^ r j))
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ Finset.range D.m, r j) (restrictedChain ϑ Ψ v) :=
  GaugeLe.restrictToY D hN (hΨ.gaugeLe_chain hQ (t := 1) (by simp) (d := 1)
    (fun x hx j hj => translateDatum_mem_raises_of_projective x j (u j) (hu j hj) (hd j hj)
      (Real.rpow_nonneg (by positivity) _) (hProj x hx j hj)) hv.2)

end New.Data
