import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorHarmonicLogTransfer

/-!
# One inflated product margin for both report cutoffs

The regularized product at the inflated modulus pays a separate margin
for each divisor character. The change of level and the pole removal
use the same Euler factors, including at the regularized value at one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.InflatedReportBoxMargin

open scoped BigOperators
open Complex DirichletCharacter
open WiderBoxMargin (InWiderBox majorant majorant_pos)
open WiderBoxGridPrecision (principal_norm_le nonprincipal_norm_le)
open OneSidedReportScale (reportJ reportH reportL)
open WiderBoxReportEndpoint (ReportWiderBoxesZeroFree)

variable {q Q : ℕ} [NeZero q] [NeZero Q]

/-- The factor used by the report, with the principal pole removed. -/
noncomputable def regularizedFactor (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ := by
  classical
  exact if χ = 1 then LFunctionTrivChar₁ q z else χ.LFunction z

/-- The common product of the regularized factors at a positive modulus. -/
noncomputable def regularizedProduct (Q : ℕ) [NeZero Q] (z : ℂ) : ℂ := by
  classical
  exact ∏ χ : DirichletCharacter ℂ Q, regularizedFactor χ z

/-- The Euler correction over the distinct prime factors of the inflated modulus. -/
noncomputable def levelFactors (Q : ℕ) (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∏ p ∈ Q.primeFactors, (1 - χ (p : ZMod q) * (p : ℂ)^(-z))

/-- The same change of level applies through the removable principal value. -/
theorem regularizedFactor_changeLevel (hqQ : q ∣ Q) (χ : DirichletCharacter ℂ q)
    (z : ℂ) :
    regularizedFactor (changeLevel hqQ χ) z = regularizedFactor χ z * levelFactors Q χ z := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    rw [changeLevel_one]
    simp only [regularizedFactor]
    have hc : Continuous (fun s : ℂ => LFunctionTrivChar₁ q s *
        levelFactors Q (1 : DirichletCharacter ℂ q) s) := by
      refine (differentiable_LFunctionTrivChar₁ q).continuous.mul ?_
      unfold levelFactors
      refine continuous_finsetProd _ fun p hp => ?_
      haveI : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
      fun_prop
    have he : Set.EqOn (LFunctionTrivChar₁ Q)
        (fun s : ℂ => LFunctionTrivChar₁ q s * levelFactors Q (1 : DirichletCharacter ℂ q) s)
        ({1}ᶜ : Set ℂ) := by
      intro s hs
      have hs' : s ≠ 1 := hs
      simp only [LFunctionTrivChar₁, Function.update_of_ne hs']
      have hQ : LFunctionTrivChar Q s =
          LFunction (changeLevel hqQ (1 : DirichletCharacter ℂ q)) s := by rw [changeLevel_one]
      rw [hQ, LFunction_changeLevel hqQ _ (.inr hs')]
      unfold levelFactors LFunctionTrivChar
      ring
    exact congrFun ((differentiable_LFunctionTrivChar₁ Q).continuous.ext_on
      (dense_compl_singleton 1) hc he) z
  · have hu : changeLevel hqQ χ ≠ 1 := hχ ∘ (changeLevel_eq_one_iff hqQ).mp
    simpa only [regularizedFactor, if_neg hχ, if_neg hu, levelFactors] using
      (LFunction_changeLevel hqQ χ (s := z) (.inl hχ))

omit [NeZero q] in
private theorem norm_levelFactors_le (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) : ‖levelFactors Q χ z‖ ≤ (Q : ℝ) := by
  unfold levelFactors
  rw [norm_prod]
  have hrad : (∏ p ∈ Q.primeFactors, p) ≤ Q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) (Nat.prod_primeFactors_dvd Q)
  have hfac : (∏ p ∈ Q.primeFactors, ‖1 - χ (p : ZMod q) * (p : ℂ)^(-z)‖) ≤
      ∏ p ∈ Q.primeFactors, (p : ℝ) := by
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp₁ : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp₁
    have hpow : ‖(p : ℂ)^(-z)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp₀, Complex.neg_re]
      exact (Real.rpow_lt_one_of_one_lt_of_neg hp₁ (neg_lt_zero.2 hz)).le
    have hχ := χ.norm_le_one (p : ZMod q)
    have hmul : ‖χ (p : ZMod q) * (p : ℂ)^(-z)‖ ≤ 1 := by
      rw [norm_mul]
      simpa only [mul_one] using mul_le_mul hχ hpow (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖χ (p : ZMod q) * (p : ℂ)^(-z)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith only [hmul]
      _ ≤ _ := hp₂
  have hradR : ((∏ p ∈ Q.primeFactors,p : ℕ) : ℝ) ≤ Q := by exact_mod_cast hrad
  exact hfac.trans (by simpa only [Nat.cast_prod] using hradR)

private theorem norm_regularizedFactor_le (χ : DirichletCharacter ℂ q) {L H : ℕ} {z : ℂ}
    (hz : InWiderBox L H z) :
    ‖regularizedFactor χ z‖ ≤ (majorant q H : ℝ) := by
  classical
  by_cases h : χ = 1
  · simpa only [regularizedFactor, if_pos h] using principal_norm_le q L H hz
  · simpa only [regularizedFactor, if_neg h] using nonprincipal_norm_le χ h hz

private theorem product_le_factor_mul_majorant (χ : DirichletCharacter ℂ Q) {L H : ℕ} {z : ℂ}
    (hz : InWiderBox L H z) :
    ‖regularizedProduct Q z‖ ≤ ‖regularizedFactor χ z‖*(majorant Q H : ℝ)^(Q.totient-1) := by
  classical
  have hMem : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ Q)) := Finset.mem_univ χ
  unfold regularizedProduct
  rw [norm_prod, ← Finset.mul_prod_erase _ (fun ψ => ‖regularizedFactor ψ z‖) hMem]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ Q)).erase χ, (majorant Q H : ℝ) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun ψ _ => norm_regularizedFactor_le ψ hz)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hMem, Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q]

/-- A lower margin for the inflated product pays for the other factors and
the Euler product of the changed level. This holds at the pole-removed
principal value as well. -/
theorem factor_margin_of_inflated_product (hqQ : q ∣ Q) (χ : DirichletCharacter ℂ q)
    {L H : ℕ} {z : ℂ} {μ : ℝ} (hz : InWiderBox L H z)
    (hμ : μ ≤ ‖regularizedProduct Q z‖) :
    μ/((Q : ℝ)*(majorant Q H : ℝ)^(Q.totient-1)) ≤ ‖regularizedFactor χ z‖ := by
  let B := (majorant Q H : ℝ)^(Q.totient-1)
  have hM : (0 : ℝ) < majorant Q H := by exact_mod_cast majorant_pos Q H
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hB : 0 < B := pow_pos hM _
  have hδ : 0 ≤ WiderBoxMargin.offset L := by unfold WiderBoxMargin.offset; positivity
  have hzRe : 0 < z.re := by linarith only [hz.1,hδ]
  apply (div_le_iff₀ (mul_pos hQ hB)).2
  calc
    μ ≤ ‖regularizedProduct Q z‖ := hμ
    _ ≤ ‖regularizedFactor (changeLevel hqQ χ) z‖*B :=
      product_le_factor_mul_majorant (changeLevel hqQ χ) hz
    _ = ‖regularizedFactor χ z‖*‖levelFactors Q χ z‖*B := by
      rw [regularizedFactor_changeLevel, norm_mul]
    _ ≤ ‖regularizedFactor χ z‖*(Q : ℝ)*B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_levelFactors_le Q χ hzRe) (norm_nonneg _)) hB.le
    _ = _ := by ring

private theorem reportJ_mono {q Q y Y : ℕ} (hq : q ≤ Q) (hy : y ≤ Y) :
    reportJ q y ≤ reportJ Q Y := by
  have hH : reportH y ≤ reportH Y := by
    unfold reportH
    exact Nat.ceil_mono (Real.sqrt_le_sqrt (by exact_mod_cast hy))
  unfold reportJ
  gcongr

/-- The one enlarged box at any multiple of the degree covers every divisor
character at both cutoffs. Its single positive regularized product margin
therefore supplies the wider-box zero exclusions used by the Jensen grid. -/
theorem widerBoxesZeroFree_of_common_product (m n Q : ℕ) [NeZero Q] (hmQ : m ∣ Q)
    {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ z : ℂ, InWiderBox (reportL n) (reportJ Q (2*n)+8) z →
      μ ≤ ‖regularizedProduct Q z‖) : ReportWiderBoxesZeroFree m n := by
  classical
  intro q hq y hy
  letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
  have hqQ : q ∣ Q := (Nat.dvd_of_mem_divisors hq).trans hmQ
  have hq' := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) hqQ
  have hy' : y ≤ 2*n := by rcases hy with rfl | rfl <;> omega
  have hJ := reportJ_mono hq' hy'
  have hJR : ((reportJ q y+8 : ℕ) : ℝ) ≤ ((reportJ Q (2*n)+8 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_le_add_right hJ 8)
  have nz (χ : DirichletCharacter ℂ q) (z : ℂ)
      (hz : InWiderBox (reportL n) (reportJ q y+8) z) : regularizedFactor χ z ≠ 0 := by
    have big : InWiderBox (reportL n) (reportJ Q (2*n)+8) z :=
      ⟨hz.1, hz.2.1, hz.2.2.trans (by linarith only [hJR])⟩
    have margin := factor_margin_of_inflated_product hqQ χ big (h z big)
    have hp : 0 < μ/((Q : ℝ)*(majorant Q (reportJ Q (2*n)+8) : ℝ)^(Q.totient-1)) := by
      have hM : (0 : ℝ) < majorant Q (reportJ Q (2*n)+8) := by exact_mod_cast majorant_pos _ _
      have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      exact div_pos hμ (mul_pos hQ (pow_pos hM _))
    exact norm_pos_iff.mp (hp.trans_le margin)
  refine ⟨fun z hz => ?_, fun χ hχ z hz => ?_⟩
  · simpa only [regularizedFactor, if_pos rfl, ite_true] using nz (1 : DirichletCharacter ℂ q) z hz
  · simpa only [regularizedFactor, if_neg hχ] using nz χ z hz

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open ComparatorHarmonicLogTransfer (reportSmallDivisorHarmonicSyntax
  prove_small_divisor_harmonic_at_numerals)
open WiderBoxReportEndpoint (hasCharacterBounds_at_counted_precision)

/-- The report's single margin at the inflated modulus supplies the closed
bounded harmonic check at the prescribed numerals. -/
theorem prove_small_divisor_harmonic_of_inflated_margin (d t : ℕ)
    {μ : ℝ} (hμ : 0 < μ)
    (h : let Q := 18480*(d+1)
      letI : NeZero Q := ⟨by omega⟩
      ∀ z : ℂ, InWiderBox (reportL (t+100)) (reportJ Q (2*(t+100))+8) z →
        μ ≤ ‖regularizedProduct Q z‖) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (formula reportSmallDivisorHarmonicSyntax).subst (fun i => num (![t,d] i)) := by
  let Q := 18480*(d+1)
  letI : NeZero Q := ⟨by dsimp only [Q]; omega⟩
  have hQ : d+1 ∣ Q := ⟨18480, by dsimp only [Q]; omega⟩
  let n := t+100
  have hw := widerBoxesZeroFree_of_common_product (d+1) n Q hQ hμ h
  apply prove_small_divisor_harmonic_at_numerals
  intro q hq hsmall hqm
  have inherited : ReportWiderBoxesZeroFree q n := by
    intro r hr y hy
    have rm : r ∣ d+1 := (Nat.dvd_of_mem_divisors hr).trans hqm
    exact hw r (Nat.mem_divisors.mpr ⟨rm, by omega⟩) y hy
  exact hasCharacterBounds_at_counted_precision q n hq (hsmall.trans (Nat.sqrt_le_self n))
    (by omega) inherited q (Nat.mem_divisors.mpr ⟨dvd_rfl,hq.ne'⟩)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.InflatedReportBoxMargin
