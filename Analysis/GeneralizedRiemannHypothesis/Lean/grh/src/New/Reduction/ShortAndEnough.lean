import New.Reduction.IntegralTargetForms
import New.Spanning.SecondMoment.SpanningTheorem
import New.UpperBound.Divisibility.LocalDivisibility
import New.UpperBound.Seesaw.SeesawIdentity
import New.UpperBound.Size.ArchimedeanSize

/-!
# Theorem A (short forms) and Theorem B (enough forms)

The source is the space `ramifiedSourceForms` of ramified source forms. It lies in the space
`SourceForm` of all source forms, whose dimension is written `D_X`. The target is the space
`targetForms`, whose dimension `D.targetDim` is written `d_T`. We define the translates `s 𝔭` of the
map `𝔭` from the source to the target and prove Theorems A and B: the source is spanned by integral
forms `φ` whose images `s 𝔭 φ` have short lifts `Θ₁ s 𝔭 φ`, these images have small index, and the
images of few translates span almost all of the target.

Notions from other files:
* `D.poincare` is the Poincaré map `𝒫` from source forms to the forms on `Y₀`, without the factor
  `poincareScale`, which the number `c_ss` (`D.seesawConst`, entering as its inverse in
  `D.scaledInclusion`) absorbs. `D.chosenGL` is the finite group `Ḡ` acting on the forms on `Y₀`,
  with the central projection `e₀` to the good part.
* `D.Θ ϑ` is the chain of lifts `Θ_ϑ` of target forms for the twist `ϑ`.
* `IndexLe y δ D.gainExponent` says the family `y` becomes integral at each `ι ∣ l` after rescaling
  by `l ^ (-D.gainExponent l)` and using a matrix of loss `δ_l`, with `∑ δ_l log l ≤ δ`.
* `D.gain l` is the divisibility asked of the chain at `l`; `D.errorUnit` is `f a log³ b`, with
  `D.logB` standing for `log b`.
-/

noncomputable section

namespace New.Data

open Submodule Module Real Finset Filter LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

/-! ### The errors in the divisibility of the composite lift -/

/-- Fix a prime `l` and an `l`-adic place of `ℂ`, with valuation ring `𝒪 = embValRing`. Let
`gain_l = D.gain l` be the divisibility asked of the chain of lifts at `l`, and
`err_l = D.allowedLoss l` the error allowed in it. There are `j ≤ err_l · dim_ℂ D.SourceForm / 2`
and an `𝒪`-module `S` of source forms with two properties.
* Every finite family of integral ramified source forms is carried into `S` by a square matrix over
  `𝒪` whose determinant divides `l ^ j` (`ColengthDvd`).
* For `φ ∈ S`, the form `B_ϑ φ = compositeLift ϑ Ψ φ` has valuation at least `gain_l - err_l`: the
  `l`-adic gauge at `g` of its value at each finite adelic point `g` is at most
  `l ^ (err_l - gain_l)`.

Here `ϑ` runs over the twists whose level `ϑ.normQ` is prime to `l`, and `Ψ` over their chain data
(`IsChainDatum`), which are finitely supported coefficient functions on `D.Translations`, the tuples
of translations that define a chain of lifts. -/
lemma exists_colengthDvd_gaugeLe_ramified (l : ℕ) [Fact l.Prime] [PadicPlace l] :
    ∃ (j : ℕ) (S : Submodule embValRing D.SourceForm),
      j ≤ D.allowedLoss l / 2 * finrank ℂ D.SourceForm ∧
      ColengthDvd (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing) S
        (l ^ j) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → l.Coprime ϑ.normQ →
        ∀ φ ∈ S, GaugeLe 1 (l ^ (D.allowedLoss l - D.gain l)) (compositeLift ϑ Ψ φ) := by
  obtain ⟨j, S, hj, h_index, h_gauge⟩ := exists_colengthDvd_gaugeLe_compositeLift (D := D) (p := l)
  let M := D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing
  refine ⟨j, M ⊓ S, hj, h_index.comap .id inf_le_left (fun φ hφ hS ↦ ⟨hφ, hS⟩), ?_⟩
  rintro ϑ Ψ hΨ hQ φ ⟨⟨-, h_ram⟩, hφ⟩
  exact h_gauge ϑ Ψ hΨ hQ φ hφ h_ram

/-! ### The map from source forms to target forms -/

/-- The integer `g_l = ⌊gain_l - err_l⌋`. For a prime `l` it vanishes unless `l` is non-split and
below `x₁` or `l = N`. -/
def gainExponent (l : ℕ) : ℤ := ⌊D.gain l - D.allowedLoss l⌋

/-- The gain exponents are supported on a finite set of primes. -/
lemma prime_of_mem_smallNonsplitPrimes_union {l : ℕ} (hl : l ∈ D.smallNonsplitPrimes ∪ {D.N}) :
    l.Prime := by
  rcases mem_union.1 hl with h_nonsplit | hN
  · obtain ⟨-, h_prime, -⟩ := mem_filter.1 h_nonsplit
    exact h_prime
  · rw [mem_singleton.1 hN]
    exact D.N_prime

/-- The sum of `log l` over the non-split primes `l` below `x₁` and `l = N` is at most the
weight `b = D.b`, which is `exp D.logB`. It bounds the loss from rounding the exponents `g_l` down
to integers. -/
lemma sum_log_smallNonsplitPrimes_union_le : ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l ≤ D.b := by
  have h_term : ∀ l ∈ D.smallNonsplitPrimes, log l ≤ D.x₁ := by
    intro l hl
    have h_lt : l < ⌈D.x₁⌉₊ := mem_range.1 (mem_of_mem_filter l hl)
    exact (log_le_self l.cast_nonneg).trans (Nat.lt_ceil.1 h_lt).le
  have h_card : #D.smallNonsplitPrimes ≤ ⌈D.x₁⌉₊ := (card_filter_le _ _).trans_eq (card_range _)
  calc ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l
      ≤ ∑ l ∈ D.smallNonsplitPrimes, log l + log D.N := by
        rw [← sum_singleton (fun l : ℕ ↦ log l) D.N, ← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun l _ ↦ log_natCast_nonneg l)
    _ ≤ ⌈D.x₁⌉₊ * D.x₁ + log D.N := by grw [sum_le_card_nsmul _ _ _ h_term, nsmul_eq_mul, h_card]
    _ ≤ D.b := D.le_of_hasLogBound

/-- A lower bound for the sum of the rounded gains, weighted by the logarithms of the primes. -/
def gainBudget : ℝ :=
  (∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l) - D.errorUnit - D.b

lemma eventually_gainBudget_le : ∀ᶠ M : ℕ in atTop,
    D.gainBudget ≤ ∑ l ∈ range M with l.Prime, (D.gainExponent l : ℝ) * log l := by
  let R := D.smallNonsplitPrimes ∪ {D.N}
  have h_gain : ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l = ∑ l ∈ R, D.gain l * log l := by
    refine sum_subset subset_union_left fun l hl hl_notMem ↦ ?_
    rw [mem_singleton.1 ((mem_union.1 hl).resolve_left hl_notMem),
      D.gain_eq_zero (.inr D.le_of_hasLogBound), zero_mul]
  obtain ⟨N, hN⟩ := R.exists_nat_subset_range
  filter_upwards [eventually_ge_atTop N] with M hM
  have hR : R ⊆ (range M).filter Nat.Prime := fun l hl ↦
    mem_filter.2 ⟨mem_range.2 ((mem_range.1 (hN hl)).trans_le hM),
      D.prime_of_mem_smallNonsplitPrimes_union hl⟩
  calc D.gainBudget
      ≤ (∑ l ∈ R, D.gain l * log l) - (∑ l ∈ R, D.allowedLoss l * log l) -
          ∑ l ∈ R, log l := by
        unfold gainBudget
        rw [h_gain]
        linarith [D.sum_allowedLoss_mul_log_le R, D.sum_log_smallNonsplitPrimes_union_le]
    _ = ∑ l ∈ R, (D.gain l - D.allowedLoss l - 1) * log l := by
        simp only [sub_mul, one_mul, sum_sub_distrib]
    _ ≤ ∑ l ∈ R, (D.gainExponent l : ℝ) * log l := by
        refine sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg l)
        exact (Int.sub_one_lt_floor _).le
    _ = _ := sum_subset hR fun l hl h_notMem ↦ by
        obtain ⟨h_notSmall, h_neN⟩ := notMem_union.1 (show l ∉ D.smallNonsplitPrimes ∪ {D.N} from h_notMem)
        have : Fact l.Prime := ⟨(mem_filter.1 hl).2⟩
        have h_cases := chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_notSmall
        simp [gainExponent, D.gain_eq_zero h_cases,
          D.allowedLoss_eq_zero_of_split_or_large (notMem_singleton.1 h_neN) h_cases]

/-- A non-zero constant `c_ss` for which the seesaw identity `New.Data.seesaw_identity` holds with
the linear form `D.besselForm` and the archimedean point `D.besselPoint`. -/
def seesawConst : ℂˣ := (D.seesaw_identity D.besselForm D.besselPoint).choose

/-- The inclusion of the ramified source forms, times the number `c_ss⁻¹` of the seesaw
identity. -/
def scaledInclusion : D.ramifiedSourceForms →ₗ[ℂ] D.SourceForm :=
  (D.seesawConst⁻¹ : ℂˣ).val • D.ramifiedSourceForms.subtype

/-- The map `φ ↦ y = #Ḡ · e₀ s z`, with `z = c_ss⁻¹ 𝒫 φ`, from the source to the target. Here
`𝒫` is the Poincaré map, `Ḡ` the finite group `D.chosenGL` and `e₀` the projection to the good
part. -/
abbrev projectedPoincare (s : D.chosenGL) : D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  D.goodPoincare s ∘ₗ D.scaledInclusion

/-- The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a
prime `l` and an `l`-adic place of `ℂ` (`PrimePadicIso`). -/
def integralRamified : Set D.ramifiedSourceForms :=
  {φ : D.ramifiedSourceForms |
    ∀ ι : PrimePadicIso, letI := ι.place; (φ : D.SourceForm) ∈ D.integralSourceForms}

/-- The seesaw identity for `z = c_ss⁻¹ 𝒫 φ = D.poincare (D.scaledInclusion φ)`. Each twist `ϑ` has
a chain datum `Ψ` (the data of the upper chain of lifts `B_ϑ = compositeLift ϑ Ψ`) with
`ι_ϑ z = B_ϑ φ` for all ramified `φ`. Here `ι_ϑ = D.lowerChain ϑ.toTameChar` is the lower chain of
lifts, from forms on `Y₀` to forms on `Y_m`, taken for the tame character `ϑ.toTameChar` underlying
the twist. -/
lemma exists_lowerChain_poincare_eq (ϑ : D.Twist) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ := by
  obtain ⟨Ψ, hΨ, h_eq⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare φ) =
        (D.seesawConst : ℂ) • compositeLift ϑ.toTameChar Ψ φ :=
    (D.seesaw_identity D.besselForm D.besselPoint).choose_spec ϑ
  exact ⟨Ψ, hΨ, fun φ ↦ by simp [scaledInclusion, h_eq]⟩

/-! ### Theorem A -/

/-- **Theorem A (a).** The source is spanned by the forms `φ` that are integral at every prime `l`
and `l`-adic place of `ℂ` and satisfy
`‖Θ₁ s 𝔭 φ‖_σ² ≤ exp (main - m rem + f a log⁴ b + 2 gain)` for all `s` in the finite group
`D.chosenGL` and all automorphisms `σ` of `ℂ`. Here
`s 𝔭 = D.projectedPoincare s` maps the source to the target, `Θ₁ = D.Θ 1` is the chain of `m = D.m`
lifts for the trivial twist, and `‖·‖_σ²` is the squared norm of the conjugate form. In the bound:
* `main = D.mainAmount` is `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, summed over all infinite places
  `τ`, where `k = D.k` is the rank of the source, `κ` the weight, `s_∞ = D.jetSize` the size of a
  derivative of given order and `s_fin = D.primeSum` the prime sum for its divisibility;
* `rem = D.totalRemainder` is `∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`, with the
  main part `s_main = D.mainPrimeSum`;
* `f = D.f` is the number of infinite places, `a = D.a` is the long order `x b`, and
  `log b = D.logB` is the logarithm of the weight `b`;
* `gain = D.gainBudget` is the lower bound for the sum of the rounded gains, weighted by the
  logarithms of the primes. -/
theorem span_short_integralRamified_eq_top :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4 + 2 * D.gainBudget)} = ⊤ := by
  -- The short forms span the source, so it suffices to bound the lifts for a short form `φ`.
  refine eq_top_mono (span_mono ?_) D.span_isShort_ramifiedSourceForms_eq_top
  rintro φ ⟨h_integral, h_size⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ ?_⟩
  · -- A short form is integral at every `ι`.
    let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, h_integral ι.1⟩
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ,
      IsChainDatum (1 : D.MFoldTwist).toTwist Ψ ∧ ∀ φ : D.ramifiedSourceForms,
        D.lowerChain .one (D.poincare (D.scaledInclusion φ)) = compositeLift .one Ψ φ :=
    D.exists_lowerChain_poincare_eq 1
  set β : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit with β_def
  -- The values of `ι₁ z = B₁ φ`, for `z = c_ss⁻¹ 𝒫 φ`, are bounded by the sizes of `φ` and the
  -- chain.
  have h_chain (g : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (D.lowerChain .one (D.poincare (D.scaledInclusion φ))).val g) ≤
        exp (D.errorUnit + β) := by
    rw [h_seesaw φ]
    exact weylNormSq_compositeLift_le hΨ (h_size σ) g
  -- The passage from `z` to the target form `y = #Ḡ · e₀ s z` adds `x ^ 99`.
  have h_target :
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤ exp (D.x ^ 99 + (D.errorUnit + β)) :=
    normSqAt_goodProjTranslate_le h_chain
  have h_error : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b ≤ D.f * D.a * D.logB ^ 4 :=
    D.le_of_hasLogBound
  exact h_target.trans (exp_le_exp.2 (by unfold gainBudget; rw [β_def]; linarith))

/-- The ramified source forms `D.ramifiedSourceForms` have at least half the dimension over `ℂ` of
all source forms `D.SourceForm`: `finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms`. -/
lemma finrank_sourceForm_le_two_mul :
    finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
  have h_small : D.f / (D.N - 1 : ℝ) ≤ 2⁻¹ := D.f_div_N_sub_one_le.trans D.le_of_hasLogBound
  have h_half : (1 - 2⁻¹ : ℝ) * finrank ℂ D.SourceForm ≤ finrank ℂ D.ramifiedSourceForms := by
    grw [← h_small, D.le_finrank_ramifiedSourceForms]
  rify
  linarith

/-- Let `l = ι.1` be the prime below `ι`, let `gain_l = D.gain l` be the divisibility asked of the
chain of lifts at `l` and `err_l = D.allowedLoss l` the error allowed in it. Suppose that
`B_ϑ φ = compositeLift ϑ Ψ φ` has valuation at least `gain_l - err_l` at `ι`, for every twist `ϑ`
whose level `ϑ.normQ` is prime to `l` and every chain datum `Ψ` of `ϑ`. Then the target form
`y = D.projectedPoincare s φ`, rescaled by `l ^ (-D.gainExponent l)`, has integral lifts at `ι`
for every `m`-fold twist of level prime to `l`. -/
lemma projectedPoincare_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.ramifiedSourceForms}
    (hφ : ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.1 ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.1 : ℕ) : ℝ) ^ (D.allowedLoss ι.1 - D.gain ι.1)) (compositeLift ϑ Ψ φ)) :
    D.projectedPoincare s φ ∈ D.targetLattice.scaledIntegralVectors ι (D.gainExponent ι.1) := by
  let : PadicPlace ι.1 := ι.place
  refine D.targetLattice.mem_scaledIntegralVectors.2 (mem_integralVectors_targetLattice.2 ?_)
  intro ϑ hϑ
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ.toTwist Ψ ∧
      ∀ φ : D.ramifiedSourceForms, D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ :=
    D.exists_lowerChain_poincare_eq ϑ
  -- As `g_l ≤ gain_l - err_l`, the form `B_ϑ φ` is `l ^ g_l` times an integral form.
  have h_gauge : GaugeLe 1 1
      (((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1) • compositeLift ϑ.toTameChar Ψ φ) :=
    (hφ ϑ Ψ hΨ hϑ).zpow_neg_smul ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
  have h_lift_mem :
      (((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1)) •
        D.lowerChainAtLevel ϑ (D.poincare (D.scaledInclusion φ)) ∈ integralForms ι.place := fun g ↦ by
    show weylGauge D.columnsY (D.lastEntry D.m) g
      ((((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1)) •
        (D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ))).val g) ≤ 1
    rw [h_seesaw φ]
    simpa using h_gauge g
  rw [map_smul]
  exact goodProjTranslate_mem_integralForms ι.place h_lift_mem s

/-- Fix `s` in the finite group `D.chosenGL`. A finite family `y` of target forms
`s 𝔭 φ = D.projectedPoincare s φ`, with each `φ` a ramified source form integral at every `ι`, has
logarithmic index at most `δ = dim src · D.errorUnit` in `D.targetLattice`. Here `src` is the
space `D.ramifiedSourceForms`, and `D.errorUnit` is the unit of loss `D.f * D.a * D.logB ^ 3`. -/
lemma indexLe_of_mem_image_projectedPoincare (s : D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, y i ∈ D.projectedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.ramifiedSourceForms * D.errorUnit) D.gainExponent := by
  -- The colength costs half the gauge loss per source dimension, and the source has
  -- at most twice the dimension of its ramified subspace.
  refine TwistedLattice.indexLe_of_colengthDvd
    (e := fun l ↦ finrank ℂ D.ramifiedSourceForms * D.allowedLoss l)
    (fun l ↦ mul_nonneg (by positivity) (D.allowedLoss_nonneg l)) (fun U _ ↦ ?_) fun ι ↦ ?_
  · simp only [mul_assoc _ (D.allowedLoss _), ← mul_sum]
    gcongr
    exact D.sum_allowedLoss_mul_log_le U
  let : PadicPlace ι.1 := ι.place
  -- On `S` the chain has valuation at least `gain_l - err_l`, for all twists prime to `l`.
  obtain ⟨j, S, hj, h_index, h_gauge⟩ := D.exists_colengthDvd_gaugeLe_ramified ι.1
  let A : D.ramifiedSourceForms →ₗ[ι.integers] D.targetForms :=
    (D.projectedPoincare s).restrictScalars _
  let M : Submodule ι.integers D.ramifiedSourceForms :=
    D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars _)
  have h_source : ColengthDvd M
      ((D.targetLattice.scaledIntegralVectors ι (D.gainExponent ι.1)).comap A) (ι.1 ^ j) :=
    h_index.comap _ (fun φ hφ ↦ ⟨hφ, φ.prop⟩) fun φ _ hφ ↦
      D.projectedPoincare_mem_integralVectors s fun ϑ Ψ hΨ hϑ ↦ h_gauge ϑ Ψ hΨ hϑ φ hφ
  have h_subset : D.integralRamified ⊆ M := fun φ hφ ↦ hφ ι
  have h_cost : (D.allowedLoss ι.1 / 2) * finrank ℂ D.SourceForm ≤
      finrank ℂ D.ramifiedSourceForms * D.allowedLoss ι.1 := by
    have h_dim : (finrank ℂ D.SourceForm : ℝ) ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
      exact_mod_cast D.finrank_sourceForm_le_two_mul
    linarith only [mul_le_mul_of_nonneg_right h_dim (D.allowedLoss_nonneg ι.1)]
  exact ⟨j, M.map A, hj.trans h_cost, fun i ↦ Set.image_mono h_subset (hy i),
    h_source.map A le_sup_left (map_comap_le A _)⟩

/-- **Theorem A (b).** A finite family `y` of target forms `s 𝔭 φ = D.projectedPoincare s φ`, with
`s` in a set `t` of translates and `φ` in the source `src = D.ramifiedSourceForms` integral at every
`ι`, has logarithmic index at most `δ = #t · dim src · f a log³ b` in the target lattice. -/
theorem indexLe_projectedPoincare (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.projectedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.ramifiedSourceForms * D.errorUnit) D.gainExponent := by
  -- Sort the family by translates; indices add over a union of families.
  rw [mul_assoc]
  exact TwistedLattice.indexLe_card_mul t
    (fun s _ n z ↦ D.indexLe_of_mem_image_projectedPoincare s) hy

/-! ### Theorem B -/

lemma targetDim_pos : 0 < D.targetDim := D.finrank_targetForms_ne_zero.pos

/-- **Theorem B.** A family of translates of the ramified source spans enough of the target
to pay for completing a basis. Each missing dimension costs `2 x₁² b² + b`. The family costs
at most `3 log b` source dimensions per target dimension. -/
theorem enough_forms :
    0 < D.targetDim ∧ ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 3 * D.targetDim * D.logB ∧
      ((1 : ℝ) - (2 * D.x₁ ^ 2 * D.b + 1)⁻¹) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := by
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  have : Nontrivial D.ramifiedSourceForms := Module.nontrivial_of_finrank_pos (R := ℂ) <| by
    have hV : 0 < finrank ℂ D.SourceForm := finrank_pos
    have hU := D.finrank_sourceForm_le_two_mul
    omega
  let ε : ℝ := (8 * D.b ^ 2)⁻¹
  let K : ℝ := 2 * D.x₁ ^ 2 * D.b + 1
  have h_loss : D.f / (D.N - 1 : ℝ) ≤ ε := D.f_div_N_sub_one_le.trans D.le_of_hasLogBound
  have h_scale : (1 + 3 / 2 * ε) * finrank ℂ D.SourceForm ≤
      (1 + 3 / 2 * (16 * K)⁻¹) * finrank ℂ D.ramifiedSourceForms := by
    have h_small : 3 / 2 * ε + (1 + 3 / 2 * (16 * K)⁻¹) * ε ≤ 3 / 2 * (16 * K)⁻¹ :=
      D.le_of_hasLogBound
    have h_coeff : 1 + 3 / 2 * ε ≤ (1 + 3 / 2 * (16 * K)⁻¹) * (1 - ε) := by linarith
    grw [h_coeff, mul_assoc, ← h_loss, D.le_finrank_ramifiedSourceForms]
  have hKpos : 0 < K := HasLogBound.pos D
  have h_eq : 16 * (16 * K)⁻¹ = K⁻¹ := by field
  obtain ⟨t, h_count, h_span⟩ := (D.isSpread_goodPoincare.domRestrict D.ramifiedSourceForms
    h_scale).exists_few_le_finrank_iSup_range D.targetDim_pos (by positivity) D.lt_of_hasLogBound
  simp only [h_eq, inv_inv] at h_count h_span
  refine ⟨D.targetDim_pos, t, ?_, ?_⟩
  · have h_log : log K ≤ 6 / 5 * D.logB - 1 :=
      (log_le_iff_le_exp hKpos).2 D.le_of_hasLogBound
    have h_coeff : 5 / 2 * (1 + log K) ≤ 3 * D.logB := by linarith
    grw [h_count, h_coeff, mul_right_comm]
  · have h_ranges (s : D.chosenGL) : ((D.goodPoincare s).domRestrict D.ramifiedSourceForms).range =
        (D.projectedPoincare s).range := by
      simp [LinearMap.range_domRestrict, projectedPoincare, scaledInclusion,
        LinearMap.range_smul, LinearMap.range_comp]
    rwa [iSup_congr fun s ↦ iSup_congr fun _ ↦ h_ranges s] at h_span

end New.Data

end
