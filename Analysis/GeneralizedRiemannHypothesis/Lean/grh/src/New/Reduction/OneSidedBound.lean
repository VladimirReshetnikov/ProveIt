import New.Reduction.Data.Existence
import New.Reduction.MainInequality
import New.Reduction.Zeros.Criterion
import New.Reduction.Zeros.PrimeCutoff
import Statements

/-!
# The one-sided bound, and the theorem in half-plane form

The main inequality for admissible data bounds the prime remainder at the integer `x` in terms
of a signed combination of two remainders at a larger cutoff. Fix the places before choosing that
cutoff and use Laplace moments to make the combination small. The one-sided criterion then
gives the nonvanishing of Dirichlet L-functions in `re s > 1/2`.

Notions from other files:
* `Parameters`: a multiple `q₀ = P.q₀` of `18480` and a prime `d = P.d ≡ q₀ / 2 - 1` modulo `q₀`.
* `primeRemainder d q x`: the remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`.
  Here `λ(n) = Λ(n) (1 - chiK d n)` for `n ≡ 1` modulo `q` and `0` otherwise, with `chiK d` the
  Legendre symbol modulo `d`; for odd `d` prime to `q`, `c_q` is the constant with `R_q(x) → 0`.
* `Data P`: admissible data, among them the scales `x`, `x₁`, `b`, `a = x b`, the number of lifts
  `m` and two finite sets of places of a number field, `Φ_a = D.aPlaces` and `Φ_b = D.bPlaces`.
-/

open DirichletCharacter Filter Finset Real ZMod NumberField

namespace New

lemma Data.HasFields.fixed_ratio {P : Parameters} {D : Data P} {x m r s b N : ℕ} {W : ℝ}
    {T : Finset (P.Φ s)} {g : Fin 2 → ℕ} {α : 𝓞 P.K} {β : 𝓞 (P.E s)}
    (h : D.HasFields x W m r s b T g α N β) :
    (#D.aPlaces : ℝ) / #D.bPlaces = (towerDeg s : ℝ) / #T := by
  obtain rfl := h.towerExp_eq
  have hT : D.bPlaces = T := eq_of_heq h.bPlaces_heq
  rw [D.card_aPlaces, hT]

/-- Before the far-cutoff terms are estimated in absolute value, they enter
with their signs and with the fixed ratio of the two place counts. -/
lemma Data.signed_primeRemainder_bound {P : Parameters} (D : Data P) {C : ℝ}
    (h_main : D.m * D.totalRemainder ≤ C * (D.f * D.a * D.logB ^ 4)) :
    primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁ +
      (#D.aPlaces : ℝ) / #D.bPlaces * primeRemainder P.d 1 D.x₁ ≤
      C * P.q₀.totient * ((#D.aPlaces : ℝ) / #D.bPlaces) * D.logB ^ 4 / D.m := by
  have hm : (0 : ℝ) < D.m := Data.HasLogBound.pos D
  have ha : (0 : ℝ) < D.a := Data.HasLogBound.pos D
  have hap : (0 : ℝ) < #D.aPlaces := by rw [D.card_aPlaces]; exact Data.HasLogBound.pos D
  have hl : 0 < D.logB := Data.HasLogBound.pos D
  have hb : (0 : ℝ) < #D.bPlaces := (mul_pos_iff_of_pos_right hl).1
    (hap.trans_le (by simpa only [D.card_aPlaces] using D.towerDeg_le_card_bPlaces_mul))
  apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos hm ha) hb)).mp
  calc _ = D.m * D.totalRemainder := by rw [D.totalRemainder_eq]; field
       _ ≤ _ := h_main
       _ = _ := by rw [D.f_eq_card_aPlaces_mul, Nat.cast_mul]; field

/-- Throughout the power window the same places supply the coefficient of the far remainder. -/
theorem eventually_exists_fixed_ratio (P : Parameters) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ c ≤ ((x : ℝ) ^ (ε / 12)) ^ 6 ∧
      ∀ W ∈ Set.Icc ((x : ℝ) ^ (ε / 12)) ((x : ℝ) ^ (ε / 6)), ∃ D : Data P,
        D.natX = x ∧ D.natX₁ = ⌊exp W⌋₊ ∧ (#D.aPlaces : ℝ) / #D.bPlaces = c ∧
        D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) := by
  obtain ⟨n, hA⟩ := P.exists_eventually_isLargeScale (ε := ε / 2) (by positivity) (by linarith)
  rw [show ε / 2 / 6 = ε / 12 by ring] at hA
  obtain ⟨_, hB⟩ := P.exists_eventually_isLargeScale hε hε_lt
  have hFour : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  obtain ⟨W₀, hPrime⟩ := eventually_atTop.1 (exists_prime_modEq_one_log_mem _ (n + 7) hFour)
  have hLarge : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 12)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hA, hB, hLarge.eventually_ge_atTop W₀] with x hA hB hx
  obtain ⟨m, r, s, T, hc, hData⟩ := hA.exists_fixed_places_for_cutoffs
  have hdeg : 0 < (towerDeg s : ℝ) := by
    rw [towerDeg_eq]
    unfold l₀
    positivity
  have hT : 0 < (#T : ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), zero_mul] at hc
    exact hdeg.not_ge hc
  refine ⟨(towerDeg s : ℝ) / #T, div_pos hdeg hT, (div_le_iff₀ hT).2 (by simpa [mul_comm] using hc), ?_⟩
  intro W hW
  have hscale := hA.of_le hW.1 (show 100 * (6 * log W + 1) ≤ log x from
    (by have := log_le_log (one_pos.trans_le (hA.one_le.trans hW.1)) hW.2; linarith [hB.log_W_le]))
  obtain ⟨b, g, α, N, β, hadm⟩ := hData W hW.1 hscale (hPrime W (hx.trans hW.1))
  obtain ⟨D, hFields, _, hlog⟩ := hadm.exists_hasFields hscale
  exact ⟨D, hFields.natX_eq, hFields.natX₁_eq, hFields.fixed_ratio, hlog⟩

/-- Replacing the real far cutoff by its floor in both signed remainders
costs at most a constant times its reciprocal. -/
lemma signed_far_floor_le {d q : ℕ} [Fact d.Prime] [NeZero q] {c z : ℝ} (hc : 0 ≤ c) (hz : 2 ≤ z) :
    primeRemainder d q ⌊z⌋₊ - c * primeRemainder d 1 ⌊z⌋₊ ≤
      primeRemainder d q z - c * primeRemainder d 1 z + 2 * (1 + 12*c) / z := by
  have hfloor : z - 1 ≤ (⌊z⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one z]
  have hf : 0 < (⌊z⌋₊ : ℝ) := by linarith
  have hratio : (z - ⌊z⌋₊) / (⌊z⌋₊ : ℝ) ≤ 2 / z := by
    rw [div_le_div_iff₀ hf (by linarith)]
    calc _ ≤ 1 * z := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
         _ ≤ _ := by linarith
  have hl := (primeRemainder_sub_bounds (d := d) (q := q) hf (Nat.floor_le (by linarith))).1
  have hu := (primeRemainder_sub_bounds (d := d) (q := 1) hf (Nat.floor_le (by linarith))).2
  have h₂ := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))) hc
  calc _ ≤ primeRemainder d q z - c * primeRemainder d 1 z + (2 / z + c * (12 * (2 / z))) := by
         linarith
       _ = _ := by ring

private lemma eventually_floor_cost_le (B : ℕ) : ∀ᶠ A : ℝ in atTop,
    ∀ c ≤ A ^ 6, ∀ W ≥ A, 2 * (1 + 12*c) / exp W ≤ 1 / A ^ B := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    ((isLittleO_pow_exp_atTop (n := 6+B)).const_mul_left (26 : ℝ)).eventuallyLE]
    with A hA hExp c hc W hW
  have hBound : 26 * A ^ (6+B) ≤ exp W :=
    ((le_norm_self _).trans (hExp.trans_eq (Real.norm_of_nonneg (exp_pos A).le))).trans (exp_le_exp.mpr hW)
  have hpos : 0 < A := one_pos.trans_le hA
  rw [div_le_div_iff₀ (exp_pos _) (pow_pos hpos _), one_mul]
  calc _ ≤ (26 * A ^ 6) * A ^ B := mul_le_mul_of_nonneg_right
        (by linarith [one_le_pow₀ (n := 6) hA]) (pow_nonneg hpos.le _)
       _ ≤ _ := by simpa only [pow_add, mul_assoc] using hBound

/-- The one-sided prime remainder bound at all sufficiently large integers. -/
lemma eventually_primeRemainder_natCast_le (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) : ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (176 * P.q₀.totient + 2) * (x : ℝ) ^ (-1/2 + 5 * ε) := by
  let A (x : ℕ) := (x : ℝ) ^ (ε / 12)
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 12 / ε ≤ B := exists_nat_ge _
  have hd : P.d ≠ 2 := by linarith [P.sixty_four_lt_d]
  have hcop : P.q₀.Coprime P.d := (P.coprime_q₁_d 0).coprime_mul_right
  have hA : Tendsto A atTop atTop := (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_exists_fixed_ratio P hε hε_lt,
    hA.eventually (eventually_exists_primeRemainder_signed_window hd hcop B),
    hA.eventually (eventually_floor_cost_le B), eventually_ge_atTop 1]
    with x ⟨c, hc, hcb, hData⟩ hJet hFloor hx
  have hx₁ : (1 : ℝ) ≤ x := mod_cast hx
  have hxpos := one_pos.trans_le hx₁
  obtain ⟨W, hW, hR⟩ := hJet c hc.le hcb
  have hWindow : A x ^ 2 = (x : ℝ) ^ (ε / 6) := by
    dsimp [A]; rw [← rpow_mul_natCast hxpos.le]; congr 1; push_cast; ring
  obtain ⟨D, hxD, hx₁D, hRatio, hlog⟩ := hData W ⟨hW.1, hW.2.trans_eq hWindow⟩
  have hXD : D.x = x := by rw [← hxD, ← D.exp_logX]
  have hFar : D.x₁ = ⌊exp W⌋₊ := by rw [← hx₁D, ← D.exp_logX₁]
  have hroot : (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m := by
    rw [← hXD, Data.x, ← exp_mul, mul_one_div]
    exact D.m_mem.1
  have hWone : 1 ≤ W := (one_le_rpow hx₁ (by positivity)).trans hW.1
  have hlog' : D.logB ≤ 2 * (x : ℝ) ^ ε := calc
    _ ≤ (((x : ℝ) ^ (ε / 6)) ^ 6 + 1) := hlog.2.trans
      (add_le_add (pow_le_pow_left₀ (zero_le_one.trans hWone) (hW.2.trans_eq hWindow) 6) le_rfl)
    _ ≤ _ := by
      rw [← rpow_mul_natCast hxpos.le, show ε / 6 * (6 : ℕ) = ε by push_cast; ring]
      linarith [one_le_rpow hx₁ hε.le]
  have hEst := D.signed_primeRemainder_bound (star_inequality D)
  rw [hRatio, hXD, hFar] at hEst
  have hRound := signed_far_floor_le (d := P.d) (q := P.q₀) hc.le
    (show 2 ≤ exp W by linarith [add_one_le_exp W])
  have hFloor := hFloor c hcb W hW.1
  have hInv : 1 / A x ^ B ≤ (x : ℝ) ^ (-1/2 + 5 * ε) := by
    dsimp [A]; rw [← rpow_mul_natCast hxpos.le, one_div, ← rpow_neg hxpos.le]
    exact rpow_le_rpow_of_exponent_le hx₁ (by linarith [(div_le_iff₀ hε).1 hB])
  have hcx : c ≤ (x : ℝ) ^ ε := hcb.trans (by
    rw [← rpow_mul_natCast hxpos.le]
    apply rpow_le_rpow_of_exponent_le hx₁
    push_cast; linarith)
  have hPower : (x : ℝ) ^ ε * ((x : ℝ) ^ ε) ^ 4 / (x : ℝ) ^ (1/2 : ℝ) =
      (x : ℝ) ^ (-1/2 + 5 * ε) := by
    rw [← pow_succ', ← rpow_mul_natCast hxpos.le, ← rpow_sub hxpos]
    congr 1
    push_cast
    ring
  have hCost : 11 * P.q₀.totient * c * D.logB ^ 4 / D.m ≤
      176 * P.q₀.totient * (x : ℝ) ^ (-1/2 + 5 * ε) := calc
    _ ≤ 11 * P.q₀.totient * (x : ℝ) ^ ε * (2 * (x : ℝ) ^ ε) ^ 4 / (x : ℝ) ^ (1 / 2 : ℝ) := by
      have : 0 < D.logB := Data.HasLogBound.pos D
      gcongr
    _ = _ := by rw [← hPower]; ring
  linarith

/-- If `q₀ > 0` is even and `d ≡ q₀ / 2 - 1` modulo `q₀`, then `q₀` divides `2 (d + 1)` but not
`d + 1`. This is the form of the congruence in `Parameters`. -/
lemma dvd_two_mul_succ_and_not_dvd_succ {q₀ d : ℕ} (hq₀_pos : 0 < q₀) (hq₀_even : 2 ∣ q₀)
    (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1 := by
  obtain ⟨q, rfl⟩ := hq₀_even
  have h_half : 2 * q / 2 - 1 + 1 = q := by omega
  have hd_succ : ((d + 1 : ℕ) : ZMod (2 * q)) = q := by
    rw [natCast_eq_natCast_iff]
    simpa only [h_half] using hd.add_right 1
  constructor
  · rw [← natCast_eq_zero_iff, Nat.cast_mul, hd_succ, ← Nat.cast_mul, natCast_self]
  · rw [← natCast_eq_zero_iff, hd_succ, natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- **One-sided bound.** Let `q₀ > 0` be a multiple of `18480`, let `d ≡ q₀ / 2 - 1` modulo `q₀` be
a prime, and let `ε > 0`. Then `R = primeRemainder d q₀` satisfies `R(y) ≤ y ^ (-1/2 + ε)` for all
large real `y`. -/
theorem eventually_primeRemainder_le_rpow {q₀ : ℕ} [NeZero q₀] (hq₀ : 18480 ∣ q₀) {d : ℕ}
    [hd_prime : Fact d.Prime] (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ y ≤ y ^ (-1 / 2 + ε) := by
  let P : Parameters :=
    { q₀ := q₀
      d := d
      dvd_q₀ := hq₀
      d_prime := hd_prime.out
      q₀_dvd_and_not_dvd := dvd_two_mul_succ_and_not_dvd_succ (NeZero.pos q₀) (by omega) hd }
  -- It suffices to prove the bound with `6 δ` in place of `ε`, for `0 < δ < 1/100`.
  obtain ⟨δ, hδ, hδ_lt, hδε⟩ : ∃ δ > (0 : ℝ), δ < 1 / 100 ∧ 6 * δ ≤ ε := by
    refine ⟨min (1 / 200) (ε / 6), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1 / 200) (ε / 6)]
    · linarith [min_le_right (1 / 200) (ε / 6)]
  set C : ℝ := 176 * q₀.totient + 2
  set t : ℝ := -1 / 2 + 5 * δ with ht
  have ht_ge : -1 ≤ t := by linarith
  have ht_le : t ≤ 0 := by linarith
  have h_ceil : ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ ⌈y⌉₊ ≤ C * (⌈y⌉₊ : ℝ) ^ t :=
    tendsto_nat_ceil_atTop.eventually (eventually_primeRemainder_natCast_le P hδ hδ_lt)
  filter_upwards [h_ceil, (tendsto_rpow_atTop hδ).eventually_ge_atTop (C + 1),
    eventually_ge_atTop 1] with y hy_ceil hy_large hy_one
  have hy_pos := one_pos.trans_le hy_one
  have h_le := Nat.le_ceil y
  calc primeRemainder d q₀ y
      ≤ primeRemainder d q₀ ⌈y⌉₊ + (⌈y⌉₊ - y) / y := by
        linarith only [(primeRemainder_sub_bounds (d := d) (q := q₀) hy_pos h_le).1]
    _ ≤ C * y ^ t + 1 / y := by
        grw [hy_ceil, rpow_le_rpow_of_nonpos hy_pos h_le ht_le]
        gcongr
        linarith [Nat.ceil_lt_add_one hy_pos.le]
    _ ≤ (C + 1) * y ^ t := by
        simpa only [add_mul, one_mul, rpow_neg_one, one_div] using
          add_le_add_right (rpow_le_rpow_of_exponent_le hy_one ht_ge) (C * y ^ t)
    _ ≤ y ^ δ * y ^ t := by gcongr
    _ = y ^ (δ + t) := (rpow_add hy_pos δ t).symm
    _ ≤ y ^ (-1 / 2 + ε) := rpow_le_rpow_of_exponent_le hy_one (by linarith)

/-- **Main theorem**, in half-plane form: no Dirichlet `L`-function vanishes in `re s > 1/2`
(with `s ≠ 1` for a principal character). -/
theorem grh : DirichletLNonvanishingRightOfHalf := by
  -- Apply the one-sided criterion to the character modulo `q₀ = 18480 q` induced by `χ`, with
  -- `d₀ = q₀ / 2 - 1 = 9240 q - 1` and an exponent `β` between `1 / 2` and `re ρ`.
  intro q _ χ ρ hρ h_pole
  -- The case `ρ = 1` is Dirichlet's theorem.
  obtain rfl | hρ_ne := eq_or_ne ρ 1
  · exact χ.LFunction_ne_zero_of_one_le_re h_pole le_rfl
  obtain ⟨β, hβ, hβρ⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < ρ.re := exists_between hρ
  have hq_pos : 0 < q := NeZero.pos q
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℕ, d₀ + 1 = 9240 * q := ⟨9240 * q - 1, by omega⟩
  -- `d₀` is odd and `q₀ = 2 (d₀ + 1)`.
  have hd₀_cop : d₀.Coprime (18480 * q) := by
    have h_two : d₀.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    have h_eq : 18480 * q = 2 * (d₀ + 1) := by omega
    rw [h_eq]
    exact h_two.mul_right (by simp)
  -- The one-sided bound is the hypothesis of the criterion.
  have h_bound (d : Nat.Primes) (hd : (d : ℕ) ≡ d₀ [MOD 18480 * q]) :
      ∀ᶠ x : ℝ in atTop, primeRemainder d (18480 * q) x ≤ x ^ (β - 1) := by
    have hd₀_eq : d₀ = 18480 * q / 2 - 1 := by omega
    have h_exp : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
    rw [hd₀_eq] at hd
    rw [h_exp]
    exact eventually_primeRemainder_le_rpow (dvd_mul_right 18480 q) hd (sub_pos.2 hβ)
  have h_induced : (χ.changeLevel (dvd_mul_left q 18480)).LFunction ρ ≠ 0 :=
    LFunction_ne_zero_of_primeRemainder_le (by omega) (by omega) hd₀_cop hβ h_bound _ hρ_ne hβρ
  -- Inducing multiplies `L(s, χ)` by finitely many factors `1 - χ(p) p ^ (-s)`.
  rw [LFunction_changeLevel _ χ h_pole] at h_induced
  exact left_ne_zero_of_mul h_induced

end New
