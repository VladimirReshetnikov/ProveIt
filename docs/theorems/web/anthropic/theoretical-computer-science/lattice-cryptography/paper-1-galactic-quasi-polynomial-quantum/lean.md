# A5.1. Galactic quasi-polynomial quantum algorithms for integral and module lattices: Lean

[Web catalog](../../../../README.md) › [Anthropic](../../../README.md) › [Theoretical computer science](../../README.md) › [A5](../README.md) › [A5.1](README.md)

Natural-language statements: [`statements.md`](statements.md). Definitions used in the formal statements: [`lean-notation.md`](../lean-notation.md).

## A5.1.1. `QL.P01.Theorem_1_1`

**Statement URL:** [PaperDefs/P01/PartOne.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartOne.lean#L44).

**Lean proof:** [`QL.P01.theorem_1_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L40).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_1_1 : Prop := ∃ P C, ∀ m ≥ 1, ∀ G : Square m, (∃ B : Square m, IsUnit B ∧ G = Bᵀ * B) → ∀ κ,
  let T := runningTime C m κ
  LasVegasCounted P κ G T T fun U : Square m => IsUnit U ∧ Uᵀ * G * U = 1
```

## A5.1.2. `QL.P01.Theorem_1_4a`

**Statement URL:** [PaperDefs/P01/PartOne.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartOne.lean#L49).

**Lean proof:** [`QL.P01.theorem_1_4a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L46).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_1_4a : Prop := ∃ P C, ∀ m ≥ 1, ∀ G : Square m, IsGramMatrix G → ∀ κ,
  let T := runningTime C m κ
  LasVegasCounted P κ G T T (IsShortDualSet G)
```

## A5.1.3. `QL.P01.Theorem_1_4b`

**Statement URL:** [PaperDefs/P01/PartOne.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartOne.lean#L55).

**Lean proof:** [`QL.P01.theorem_1_4b`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L52).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_1_4b : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (ε : ℚ) (t : Fin m → ℚ),
  IsGramMatrix G → IsShortDualSet G X → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    let T := runningTime C m κ
    Returns P κ (G, X, ε, t) T T fun probability : Set (Option (Fin m → ℤ)) → ℝ =>
      probability {o | ∀ v ∈ o, squaredDistance G t v < 1 / 4} = 1 ∧
        ∀ v, squaredDistance G t v < 1 / 4 → (∀ v', squaredDistance G t v' < 1 / 4 → v' = v) ∧
          1 - ε ≤ probability {some v}
```

## A5.1.4. `QL.P01.Theorem_1_4c`

**Statement URL:** [PaperDefs/P01/PartOne.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartOne.lean#L64).

**Lean proof:** [`QL.P01.theorem_1_4c`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L60).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_1_4c : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (ε : ℚ) (Sigma : Square m ℚ) (c : Fin m → ℚ),
  IsGramMatrix G → IsShortDualSet G X → 0 < ε → ε ≤ 1 / 2 → IsWideEnough G Sigma ε → ∀ κ,
    let T := runningTime C m κ
    Returns P κ (G, X, ε, Sigma, c) T T (Samples (gaussian G Sigma c) ε)
```

## A5.1.5. `QL.P01.Theorem_1_4d`

**Statement URL:** [PaperDefs/P01/PartOne.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartOne.lean#L70).

**Lean proof:** [`QL.P01.theorem_1_4d`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L67).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_1_4d : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (ε : ℚ),
  IsGramMatrix G → IsShortDualSet G X → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    let T := runningTime C m κ
    Returns P κ (G, X, ε) T T (OneSided (AreUnimodularSummands G) (AreAllUnimodularSummands G) ε)
```

## A5.1.6. `QL.P01.Corollary_1_5`

**Statement URL:** [PaperDefs/P01/PartOne.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartOne.lean#L77).

**Lean proof:** [`QL.P01.corollary_1_5`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L111).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_1_5 : Prop := ∃ A₀ A₁ C, IsSampler A₀ A₁ (runningTime C) C IsWideEnough ∧
  ∀ m ≥ 1, ∀ G : Square m, IsGramMatrix G → ∀ κ, CircuitQubitsAtMost A₀ κ G (runningTime C m κ)
```

## A5.1.7. `QL.P01.Remark_1_6b`

**Statement URL:** [PaperDefs/P01/PartOne.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartOne.lean#L85).

**Lean proof:** [`QL.P01.remark_1_6b`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/ScalarWidth.lean#L23).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Remark_1_6b : Prop := ∀ m ≥ 1, ∀ (G : Square m) (widthSquared : ℚ) (a w : ℝ), IsGramMatrix G → 0 < widthSquared →
  0 < w → (IsWide G (widthSquared • 1) a w ↔ (√m + √a) / w ≤ √widthSquared)
```

## A5.1.8. `QL.P01.Theorem_A`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L383).

**Lean proof:** [`QL.P01.theorem_A`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Named/Papers01Filtration.lean#L16).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_A : Prop := ∃ find verify C₀, MeetsTheoremA find verify C₀
```

## A5.1.9. `QL.P01.GaussianOraclesExist`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L386).

**Lean proof:** [`QL.P01.gaussianOraclesExist`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Sampling.lean#L172).

**Complete formal statement** (namespace `QL.P01`):

```lean
def GaussianOraclesExist : Prop := ∀ c ≥ 5, ∃ K, IsGaussianOracle c K
```

## A5.1.10. `QL.P01.Corollary_9_9`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L390).

**Lean proof:** [`QL.P01.corollary_9_9`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Named/Papers01Filtration.lean#L18).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_9_9 : Prop :=
  ∃ P verify C, IsSoundVerifier verify C ∧ ∀ (Λ : ModuleLattice) κ,
    SolvesWithZeroError P κ Λ.data (steps C Λ.n Λ.k κ) fun (Y, string) =>
      IsWrittenFiltration Λ Y ∧ IsCertificateFor verify C Λ Y string
```

## A5.1.11. `QL.P01.Corollary_24_8`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L397).

**Lean proof:** [`QL.P01.corollary_24_8`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Named/Papers01Filtration.lean#L49).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_24_8 : Prop :=
  ∃ find verify C, MeetsTheoremA find verify C ∧
    ∀ (Λ : ModuleLattice) Y, IsFiltrationOf Λ Y → ∃ string, IsCertificateFor verify C Λ Y string
```

## A5.1.12. `QL.P01.Corollary_24_9`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L403).

**Lean proof:** [`QL.P01.corollary_24_9`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Filtration.lean#L84).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_24_9 : Prop := ∀ k₀,
  let semistable := Promise.language (fun Λ : ModuleLattice => bitsOf Λ.data) fun Λ =>
    Λ.k ≤ k₀ ∧ Semistable (spannedLattice Λ.b)
  let below := Promise.language (fun ((Λ, j, L) : ModuleLattice × ℕ × ℚ) => bitsOf (Λ.data, j, L)) fun (Λ, j, L) =>
    Λ.k ≤ k₀ ∧ 1 ≤ j ∧ j ≤ Λ.r ∧ 0 < L ∧ successiveNormalizedDet (spannedLattice Λ.b) j ≤ √L
  (semistable.InNP ∧ semistable.InCoNP) ∧ below.InNP ∧ below.InCoNP
```

## A5.1.13. `QL.P01.Theorem_Ba`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L414).

**Lean proof:** [`QL.P01.theorem_Ba`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Named/Papers01Filtration.lean#L38).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_Ba : Prop :=
  ∃ P C, ∀ γ : ℚ, 1 < γ → let J := leastListIndex γ
    IsLeast {J | 1 ≤ J ∧ decodingRatio J < γ} J ∧ (γ ≤ 2 → J < 1 + 3 / (2 * (γ - 1 : ℝ)) * log (exp 1 / (γ - 1))) ∧
    ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) κ,
      SolvesWithZeroError P κ (Λ.data, t, γ) (steps C Λ.n (decodingRank Λ.k γ) κ)
        fun ((radiusSq, list) : ℚ × List (Fin Λ.r → ℤ)) =>
          minNormalizedDet (spannedLattice Λ.b) / γ ≤ √radiusSq ∧ ListsNear Λ t √radiusSq list ∧
            list.length ≤ (1 + 2 / decodingRatio J) ^ (J - 1) ∧ (2 < γ → list.length ≤ 1)
```

## A5.1.14. `QL.P01.Theorem_Bb`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L433).

**Lean proof:** [`QL.P01.theorem_Bb`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Modules.lean#L42).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_Bb : Prop := ∃ P C, MeetsTheoremBb P C
```

## A5.1.15. `QL.P01.Theorem_Bc`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L436).

**Lean proof:** [`QL.P01.theorem_Bc`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Modules.lean#L45).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_Bc : Prop :=
  ∃ P C, ∀ (Λ : ModuleLattice) (target : Fin Λ.r → ℚ) κ,
    SolvesWithZeroError P κ (Λ.data, target) (steps C Λ.n (Λ.k + 1) κ) fun ((answer, boundSq) : (Fin Λ.r → ℤ) × ℚ) =>
      let t := rationalPoint Λ.b target
      let y := latticePoint Λ.b answer
      let distance := Metric.infDist t (spannedLattice Λ.b)
      ∃ L ≥ (0 : ℝ), L ^ 2 = boundSq ∧ L ≤ distance ∧ distance ≤ ‖t - y‖ ∧
        ‖t - y‖ ≤ √(1 + 4 * approximationFactor Λ.r ^ 2) * L ∧
        ‖t - y‖ ≤ √(1 / 4 + approximationFactor Λ.r ^ 2) * successiveNormalizedDet (spannedLattice Λ.b) Λ.r ∧
        (distance ≤ 0.49 * successiveNormalizedDet (spannedLattice Λ.b) 1 → ∀ x ∈ spannedLattice Λ.b, x ≠ y →
          ‖t - y‖ < ‖t - x‖)
```

## A5.1.16. `QL.P01.Theorem_Bd`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L457).

**Lean proof:** [`QL.P01.theorem_Bd`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Modules.lean#L48).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_Bd : Prop := ∃ P C, MeetsTheoremBd P C
```

## A5.1.17. `QL.P01.Theorem_9_1`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L466).

**Lean proof:** [`QL.P01.theorem_9_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/ModuleLWE.lean#L249).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_9_1 : Prop := ∃ (P : Prog Empty Empty) (C : ℕ), ∀ a d m q : ℕ, 1 ≤ d → 1 ≤ m → q.Prime →
  let n := 2 ^ a
  let k := d + m
  let Outputs (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (u : Fin m → NegacyclicMod n q)
      (good : Solution d m n → Prop) : Prop :=
    ∀ κ, SolvesWithZeroError P κ (q, A, u) (2 ^ (C * (k ^ 2 * log n + k ^ 4) ^ 2) * (64 * κ) ^ C) good
  (∀ A u, Outputs A u fun _ => True) ∧
  ∀ σ ≥ (0 : ℝ), ∀ B ≥ (1 : ℝ), 2 * (10 * (log n + 2)) ^ k ≤ (q : ℝ) ^ ((d * m : ℝ) / k) →
    3 * σ * √(k * n) ≤ (q : ℝ) ^ ((m : ℝ) / k) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (p : Ω → Solution d m n),
      HasLaw A (uniformOn Set.univ) μ → HasIndependentCoefficients μ p →
      (∀ i, SecondMoment μ (fun ω => (p ω).coefficient i) σ) → (∀ i, ∀ᵐ ω ∂μ, |((p ω).coefficient i : ℝ)| ≤ B * σ) →
        μ.real {ω | ¬Outputs (A ω) (sample (A ω) (p ω)) (· = p ω)} ≤
          13 * (3 / 2) ^ k * log (2 * q) * exp (-n / (10 * B ^ 4))
```

## A5.1.18. `QL.P01.Theorem_C`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L491).

**Lean proof:** [`QL.P01.theorem_C`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/ModuleLWE.lean#L437).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_C : Prop :=
  ∃ (P : Prog Empty Empty) (C : ℕ) (radius : ℕ → ℕ → ℕ → ℚ → ℚ → ℚ → ℝ), ∀ x : Numbers, x.Valid →
    let ϱ := radius x.d x.m x.q x.ωsq x.γ₀ x.η
    x.IsRadius ϱ ∧ (∀ A u, x.Computes P C A u (Decodes x.ω A u ϱ (x.γ₀ * ϱ))) ∧
    ∀ σs σe B₀, x.HasSmallRatio σs σe B₀ → x.HasLargeModulus →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] A p,
      -- (a)
      (x.Sampled μ σs σe A p →
        μ.real {ω | ¬x.Computes P C (A ω) (sample (A ω) (p ω)) (x.IsShortList (p ω))} ≤ x.failure μ σs σe B₀ p) ∧
      -- (b)
      (∀ (A₁ : Ω → Matrix (Fin x.d) (Fin x.d) (NegacyclicMod x.n x.q)) (s₀ : Ω → Fin x.d → NegacyclicMod x.n x.q),
        let u₁ ω := A₁ ω *ᵥ s₀ ω + Negacyclic.reduceVector x.q (p ω).1
        let u ω := A ω *ᵥ s₀ ω + Negacyclic.reduceVector x.q (p ω).2
        let A' ω := -(A ω * (A₁ ω)⁻¹)
        x.Sampled μ σs σe A p → HasLaw A₁ (uniformOn Set.univ) μ → IndepFun A₁ (fun ω => (A ω, (p ω).coefficient)) μ →
        ∀ B, IsUnit B → (μ[|A₁ ⁻¹' {B}]).real
          {ω | ¬x.Computes P C (A' ω) (u ω + A' ω *ᵥ u₁ ω) (x.IsShortList (p ω))} ≤ x.failure μ σs σe B₀ p) ∧
      -- (c)
      ∀ χ : ZMod x.q → ℤ,
        let rounded ω : Solution x.d x.m x.n :=
          ((p ω).1, (p ω).2 + fun i => ofCoefficients fun t => χ ((sample (A ω) (p ω) i).coefficients t))
        x.SampledForRounding μ σs σe B₀ A p χ → μ.real
          {ω | ¬x.Computes P C (A ω) (sample (A ω) (rounded ω)) (x.IsShortList (rounded ω))} ≤ x.failureRounded μ B₀ p
```

## A5.1.19. `QL.P01.Theorem_C_invertible`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L517).

**Lean proof:** [`QL.P01.theorem_C_invertible`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/ModuleLWE.lean#L650).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_C_invertible : Prop := ∀ a d q : ℕ, 2 ≤ q →
  (∀ (A₁ : Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q)) s₀ s u₁, IsUnit A₁ → u₁ = A₁ *ᵥ s₀ + s →
    s₀ = A₁⁻¹ *ᵥ (u₁ - s)) ∧
  let p := (uniformOn Set.univ).real {A₁ : Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q) | IsUnit A₁}
  (q.Prime → q ≠ 2 → 1 / 2 ≤ p) ∧ 1 / (8 * √(log (2 * q))) ≤ p
```

## A5.1.20. `QL.P01.Theorem_Da`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L528).

**Lean proof:** [`QL.P01.theorem_Da`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Sis.lean#L34).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_Da : Prop :=
  ∃ (P : Prog Empty Empty) (C : ℕ), ∀ (a d k q : ℕ) (A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q)) (κ : ℕ),
    1 ≤ d → d < k → 2 ≤ q →
      SolvesWithZeroError P κ (q, A) (steps C (2 ^ a) k κ) fun y : Fin k → Negacyclic ℤ (2 ^ a) =>
        y ≠ 0 ∧ A *ᵥ Negacyclic.reduceVector q y = 0 ∧
          Negacyclic.vectorNorm y ≤ approximationFactor (k * 2 ^ a) * (q : ℝ) ^ ((d : ℝ) / k) ∧
          ∀ i j, |((y i).coefficients j : ℝ)| ≤ supremumFactor (k * 2 ^ a) * (q : ℝ) ^ ((d : ℝ) / k)
```

## A5.1.21. `QL.P01.Theorem_Db`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L550).

**Lean proof:** [`QL.P01.theorem_Db`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Named/Papers01Filtration.lean#L45).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_Db : Prop := ∃ P verify C, MeetsTheoremDb P verify C
```

## A5.1.22. `QL.P01.Theorem_D_NTRU`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L556).

**Lean proof:** [`QL.P01.theorem_D_NTRU`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Sis.lean#L271).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_D_NTRU : Prop :=
  (∀ P verify C, MeetsTheoremDb P verify C →
    ∀ (a q : ℕ) (h : NegacyclicMod (2 ^ a) q) (f g : Negacyclic ℤ (2 ^ a)), let L := ntruSubmodule h f g
    2 ≤ q → (f, g) ≠ 0 → Negacyclic.reduceCoefficients q g = Negacyclic.reduceCoefficients q f * h →
      normalizedDet L < √q → ∀ (Λ : ModuleLattice) (φ : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin Λ.r)) κ, Λ.k = 2 →
        linearImage φ (ntruLattice h) = spannedLattice Λ.b → (∀ x ∈ linearSpan (ntruLattice h), ‖φ x‖ = ‖x‖) →
          SolvesWithZeroError P κ Λ.data (steps C Λ.n 2 κ) fun ((chain, _) : List (List (Fin Λ.r → ℤ)) × List Bool) =>
            chain.map (sublattice Λ.b) = [⊥, linearImage φ L, spannedLattice Λ.b]) ∧
  ∃ (P : Prog Empty Empty) (C : ℕ), ∀ (a q : ℕ) (h : NegacyclicMod (2 ^ a) q) (f g : Negacyclic ℤ (2 ^ a)) (κ : ℕ),
    let L := ntruSubmodule h f g
    2 ≤ q → (f, g) ≠ 0 → Negacyclic.reduceCoefficients q g = Negacyclic.reduceCoefficients q f * h →
      normalizedDet L < √q → SolvesWithZeroError P κ (q, h) (steps C (2 ^ a) 2 κ)
        fun l : List (Negacyclic ℤ (2 ^ a) × Negacyclic ℤ (2 ^ a)) =>
          L = .span ℤ ((fun p => pairPoint p.1 p.2) '' {p | p ∈ l})
```

## A5.1.23. `QL.P01.Abstract_smallRanks`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L576).

**Lean proof:** [`QL.P01.abstract_smallRanks`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Abstract.lean#L61).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Abstract_smallRanks : Prop :=
  ∃ (P₀ P₁ P₂ : Prog Empty Empty) (K : ℝ), ∀ b, ∃ c, ∀ a ≥ 1, ∀ Λ : ModuleLattice, Λ.n = 2 ^ a → Λ.k ≤ a ^ b → ∀ κ,
    SolvesWithZeroError P₀ κ Λ.data (quasiPolynomial c a κ) (IsFiltrationOf Λ) ∧
    (SolvesWithZeroError P₁ κ Λ.data (quasiPolynomial c a κ) fun list => SpansFully Λ list ∧
      ∀ j : Fin list.length,
        ‖latticePoint Λ.b list[j]‖ ≤ K * (Λ.k * Λ.n) * successiveMinimum (spannedLattice Λ.b) (j + 1)) ∧
    ∀ t, SolvesWithZeroError P₂ κ (Λ.data, t) (quasiPolynomial c a κ) fun y : Fin Λ.r → ℤ =>
      ‖rationalPoint Λ.b t - latticePoint Λ.b y‖ ≤
        K * (Λ.k * Λ.n) * Metric.infDist (rationalPoint Λ.b t) (spannedLattice Λ.b)
```

## A5.1.24. `QL.P01.Abstract_allNoiseRates`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L588).

**Lean proof:** [`QL.P01.abstract_allNoiseRates`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Abstract.lean#L80).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Abstract_allNoiseRates : Prop :=
  ∃ P : Prog Empty Empty, ∀ b, ∃ c, ∀ f, GrowsFasterThanRootLog f → ∀ e e' : ℕ, ∀ᶠ a : ℕ in atTop,
    ∀ (Λ : ModuleLattice) (q κ : ℕ) (α ε : ℝ), Λ.n = 2 ^ a → Λ.k ≤ a ^ b → 0 < α → α < 1 → 2 * √Λ.k * f Λ.n < α * q →
      SamplesDetermineSecret (2 ^ a) q Λ.k α ((2 ^ a) ^ e) (1 / (2 ^ a : ℕ) ^ e') → 0 < ε → ε ≤ 1 / 2 →
        SolvesWithZeroError P κ Λ.data (quasiPolynomial c a κ) fun list => SpansFully Λ list ∧
          ∀ v ∈ list, ‖latticePoint Λ.b v‖ ≤ √(8 * Λ.r * Λ.k) * f Λ.n / α * smoothingParameter ε (spannedLattice Λ.b)
```

## A5.1.25. `QL.P01.Abstract_densestSubmodule`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L598).

**Lean proof:** [`QL.P01.abstract_densestSubmodule`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Abstract.lean#L106).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Abstract_densestSubmodule : Prop :=
  (∃ (P : Prog Empty Empty) (c : ℕ), ∀ a ≥ 1, ∀ Λ : ModuleLattice, Λ.n = 2 ^ a → Λ.k = 2 → ∀ L, IsRankOneSubmodule Λ L →
    (∀ L', IsRankOneSubmodule Λ L' → normalizedDet L ≤ normalizedDet L') →
      normalizedDet L < normalizedDet (spannedLattice Λ.b) → ∀ κ,
        SolvesWithZeroError P κ Λ.data (quasiPolynomial c a κ) fun chain : List (List (Fin Λ.r → ℤ)) =>
          chain.map (sublattice Λ.b) = [⊥, L, spannedLattice Λ.b]) ∧
  ∀ (a q : ℕ) (h : NegacyclicMod (2 ^ a) q) (f g : Negacyclic ℤ (2 ^ a)), let L := ntruSubmodule h f g
    2 ≤ q → (f, g) ≠ 0 → Negacyclic.reduceCoefficients q g = Negacyclic.reduceCoefficients q f * h →
    ‖pairPoint f g‖ < √q → pairPoint f g ∈ L ∧ normalizedDet L < √q ∧ normalizedDet (ntruLattice h) = √q ∧
      IsCanonicalList (ntruLattice h) [⊥, L, ntruLattice h]
```

## A5.1.26. `QL.P01.Abstract_moduleLWE`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L612).

**Lean proof:** [`QL.P01.abstract_moduleLWE`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Abstract.lean#L129).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Abstract_moduleLWE : Prop :=
  ∃ (P : Prog Empty Empty) (K : ℝ), ∀ b, ∃ c, ∀ᶠ a : ℕ in atTop, ∀ (d q : ℕ) (σ : ℝ), 1 ≤ d → d ≤ a ^ b → q.Prime →
    1 ≤ σ → K * d * σ ^ 2 * (2 ^ a : ℕ) ≤ q → q ≤ 2 ^ 2 ^ a →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Ω → Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q)) (p : Ω → Solution d d (2 ^ a)),
      HasLaw A (uniformOn Set.univ) μ → HasIndependentCoefficients μ p →
      (∀ i, ∀ᵐ ω ∂μ, |((p ω).coefficient i : ℝ)| ≤ σ) →
      μ.real {ω | ¬∀ κ, SolvesWithZeroError P κ (q, A ω, sample (A ω) (p ω)) (quasiPolynomial c a κ) (· = p ω)} ≤
        exp (-(2 ^ a : ℕ) / 20)
```

## A5.1.27. `QL.P01.Abstract_moduleSIS`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L624).

**Lean proof:** [`QL.P01.abstract_moduleSIS`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Abstract.lean#L153).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Abstract_moduleSIS : Prop :=
  ∃ (P : Prog Empty Empty) (K : ℝ), ∀ b, ∃ c, ∀ a ≥ 1,
    ∀ (d k q : ℕ) (A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q)),
    1 ≤ d → d < k → k ≤ a ^ b → 2 ≤ q → ∀ κ, SolvesWithZeroError P κ (q, A) (quasiPolynomial c a κ)
      fun y : Fin k → Negacyclic ℤ (2 ^ a) => y ≠ 0 ∧ A *ᵥ Negacyclic.reduceVector q y = 0 ∧
        Negacyclic.vectorNorm y ≤ K * √(k * (2 ^ a : ℕ)) * (√(k * (2 ^ a : ℕ)) * (q : ℝ) ^ ((d : ℝ) / k))
```

## A5.1.28. `QL.P01.Theorem_10_1`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L637).

**Lean proof:** [`QL.P01.theorem_10_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Filtration.lean#L30).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_10_1 : Prop :=
  (∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (X : Submodule ℤ F),
    IsDiscreteLattice X → ∃ Y s, IsStableChain X Y s ∧ (∀ Y' s', IsStableChain X Y' s' → s' = s ∧ ∀ i ≤ s, Y' i = Y i) ∧
      (∀ f : F →ₗ[ℝ] F, linearImage f X = X → (∀ x ∈ linearSpan X, ‖f x‖ = ‖x‖) → ∀ i ≤ s, linearImage f (Y i) = Y i) ∧
      IsCanonical X Y s) ∧
  ∀ (Λ : ModuleLattice) Y s, IsCanonical (spannedLattice Λ.b) Y s →
    s ≤ Λ.k ∧ ∀ i ≤ s, ∀ x, rationalPoint Λ.b x ∈ Y i ↔ rationalPoint Λ.b (Λ.Z *ᵥ x) ∈ Y i
```

## A5.1.29. `QL.P01.Corollary_11_4c`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L648).

**Lean proof:** [`QL.P01.corollary_11_4c`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Planted.lean#L54).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_11_4c : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (X : Submodule ℤ F),
    IsDiscreteLattice X → X ≠ ⊥ → let r := latticeRank X
      (∀ j ∈ Set.Icc 1 r, successiveNormalizedDet X j ≤ successiveMinimum X j) ∧
        successiveMinimum X 1 ≤ √r * successiveNormalizedDet X 1 ∧
        2 / 3 * successiveNormalizedDet X r ≤ smoothingParameter (1 / 2) X
```

## A5.1.30. `QL.P01.FiltrationOraclesExist`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L656).

**Lean proof:** [`QL.P01.exists_filtrationOracle`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Oracle.lean#L64).

**Complete formal statement** (namespace `QL.P01`):

```lean
def FiltrationOraclesExist : Prop := ∃ answer, IsFiltrationOracle answer
```

## A5.1.31. `QL.P01.Statement_listDecoding`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L663).

**Lean proof:** [`QL.P01.statement_listDecoding`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Oracle.lean#L361).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Statement_listDecoding : Prop :=
  ∃ P C, ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (radiusSq : ℚ) (J : ℕ), 0 < radiusSq → 1 ≤ J →
    let β := bitSize (Λ.data, t, radiusSq, J)
    WithFiltrationOracle P (Λ.data, t, radiusSq, J) (2 ^ (J + 1) ^ 2 * β ^ C) (AreDecodingQueries Λ.n Λ.k J (β ^ C))
      fun output : List (Fin Λ.r → ℤ) ⊕ List (Fin Λ.r → ℤ) =>
        (output.elim (ListsNear Λ t √radiusSq) fun W =>
          sublattice Λ.b W ≠ ⊥ ∧ normalizedDet (sublattice Λ.b W) ≤ decodingRatio J * √radiusSq) ∧
        (decodingRatio J * √radiusSq < minNormalizedDet (spannedLattice Λ.b) →
          ∃ list, output = .inl list ∧ (list.length : ℝ) ≤ (1 + 2 / decodingRatio J) ^ (J - 1))
```

## A5.1.32. `QL.P01.Corollary_12_2`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L677).

**Lean proof:** [`QL.P01.corollary_12_2`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Oracle.lean#L488).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_12_2 : Prop :=
  ∃ P C, ∀ (a d m q : ℕ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) (u : Fin m → NegacyclicMod (2 ^ a) q)
    (ωsq : ℚ) (J : ℕ) (radiusSq : ℚ), 1 ≤ d → 1 ≤ m → 2 ≤ q → 1 ≤ ωsq → 1 ≤ J → 0 < radiusSq →
    let β := bitSize (q, A, u, ωsq, J, radiusSq)
    WithFiltrationOracle P (q, A, u, ωsq, J, radiusSq) (2 ^ (J + 1) ^ 2 * β ^ C)
      (AreDecodingQueries (2 ^ a) (d + m) J (β ^ C)) (Decodes √ωsq A u √radiusSq (decodingRatio J * √radiusSq))
```

## A5.1.33. `QL.P01.Proposition_13_5a`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L688).

**Lean proof:** [`QL.P01.proposition_13_5a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Sis.lean#L322).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Proposition_13_5a : Prop :=
  ∃ P C, ∀ (Λ : ModuleLattice) κ (F α ε : ℝ), let γ := √(8 * Λ.r * Λ.k) * F / α
    0 < α → α ≤ F / √Λ.n → 9 ≤ Λ.r → 0 < ε → ε ≤ 1 / 2 →
      √8 * Λ.r ≤ γ ∧ 3 / 2 * approximationFactor Λ.r ≤ √8 * Λ.r ∧
        SolvesWithZeroError P κ Λ.data (steps C Λ.n (Λ.k + 1) κ) fun y : List (Fin Λ.r → ℤ) =>
          SpansFully Λ y ∧ ∀ v ∈ y, ‖latticePoint Λ.b v‖ ≤ γ * smoothingParameter ε (spannedLattice Λ.b)
```

## A5.1.34. `QL.P01.Proposition_13_5b`

**Statement URL:** [PaperDefs/P01/PartTwo.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean#L698).

**Lean proof:** [`QL.P01.proposition_13_5b`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Sis.lean#L333).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Proposition_13_5b : Prop :=
  ∀ f, GrowsFasterThanRootLog f → ∀ c e : ℕ, ∀ᶠ a : ℕ in atTop, ∀ (d q : ℕ) (α : ℝ),
    let n := 2 ^ a
    1 ≤ d → 0 < α → α < 1 → 2 * √d * f n < α * q → f n / √n < α →
      (∀ uniform : Measure (Torus n), IsProbabilityMeasure uniform → uniform.IsAddLeftInvariant →
        ∀ A, MeasurableSet A → |(elliptical fun _ => α).real A - uniform.real A| ≤ 1 / n ^ c) ∧
      ¬SamplesDetermineSecret n q d α (n ^ e) (1 / n ^ c)
```

## A5.1.35. `QL.P01.Theorem_14_1`

**Statement URL:** [PaperDefs/P01/PartThree.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartThree.lean#L169).

**Lean proof:** [`QL.P01.theorem_14_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Named/Papers01Approximation.lean#L15).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_14_1 : Prop := ∃ program, ∀ c, ∃ C : ℕ, ForCosineFields fun k E _ _ θ =>
  ∀ (δ : ℕ) (x : WrittenLattice (2 ^ k) δ) (U : HermitianLattice E (Fin δ)) (η : ℚ),
    2 ≤ δ → IsEncodingOf θ x U → 0 < η → η ≤ 1 →
    let β := bitSize (x, η)
    let m := rankBound C (2 ^ k) δ η
    WithSamplingOracle program c (x, η) (fun o => ∃ 𝒲, Approximates θ x U η C o 𝒲) m ((m * β) ^ C)
      (2 ^ (C * log (2 * 2 ^ k) ^ 2) * (m * β) ^ C)
```

## A5.1.36. `QL.P01.Theorem_25_1a`

**Statement URL:** [PaperDefs/P01/PartThree.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartThree.lean#L180).

**Lean proof:** [`QL.P01.theorem_25_1a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Duality.lean#L24).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_25_1a : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (δ : ℕ) (U : HermitianLattice E (Fin δ) ℂ) (ν : Fin δ → ℕ)
    (W : ℕ → U.SaturatedSubmodule), U.rank = δ → Antitone ν → ν ≠ 0 → IsChainFor ν W →
    ∃ L, IsWeylModule ν U L ∧
      weightedSum ν (fun g => U.metric.degree (W g).1) ≤ maxSlope L ∧
      maxSlope L ≤ (weightedSum ν (canonicalPolygon U) + log (dimensionProduct ν) / 2 : ℝ)
```

## A5.1.37. `QL.P01.Theorem_25_1b`

**Statement URL:** [PaperDefs/P01/PartThree.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartThree.lean#L189).

**Lean proof:** [`QL.P01.theorem_25_1b`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Duality.lean#L27).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_25_1b : Prop := ForCosineFields fun k E _ _ _ =>
  ∀ (δ : ℕ) (U : HermitianLattice E (Fin δ)) (ν : Fin δ → ℕ) (W : ℕ → U.SaturatedSubmodule), U.rank = δ → Antitone ν →
    ν ≠ 0 → IsChainFor ν W →
    ∃ (L : HermitianLattice _ _) (t : ℝ),
      IsWeylModule ν U L ∧ IsLeast {x | ∃ φ, L.IsIntegralForm φ ∧ x = log (L.formOperatorNorm φ)} t ∧
      (2 * weightedSum ν fun g => U.metric.degree (W g).1 : ℝ) ≤ 2 * maxSlope L ∧ 2 * maxSlope L ≤ t ∧
      t ≤ 2 * weightedSum ν (canonicalPolygon U) + log (4 * (2 ^ k) ^ 3 * L.rank ^ 3 * dimensionProduct ν)
```

## A5.1.38. `QL.P01.Corollary_15_14`

**Statement URL:** [PaperDefs/P01/PartThree.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartThree.lean#L200).

**Lean proof:** [`QL.P01.corollary_15_14`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Weyl.lean#L141).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_15_14 : Prop := ForCosineFields fun _ E _ _ _ =>
  ∀ (δ m : ℕ) (U : HermitianLattice E (Fin δ)) 𝒲 η φ, U.rank = δ → IsCertificate U 𝒲 η m φ →
    ∀ g ≤ δ, polygonOf U 𝒲 g ≤ canonicalPolygon U g ∧ canonicalPolygon U g ≤ polygonOf U 𝒲 g + η
```

## A5.1.39. `QL.P01.Remark_24_10a`

**Statement URL:** [PaperDefs/P01/PartThree.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartThree.lean#L210).

**Lean proof:** [`QL.P01.remark_24_10a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Named/Papers01Approximation.lean#L21).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Remark_24_10a : Prop := ∃ verify C₀ find, PolyTime verify C₀ ∧ ∀ c, ∃ C : ℕ, ForCosineFields fun k E _ _ θ =>
  ∀ (δ : ℕ) (x : WrittenLattice (2 ^ k) δ) (U : HermitianLattice E (Fin δ)), 1 ≤ δ → IsEncodingOf θ x U →
    (∀ Y (string : List Bool), ¬IsFiltrationOver θ x U Y → Maps verify C₀ (x, Y, string) false) ∧
    (∀ Y, IsFiltrationOver θ x U Y → ∃ string, IsShortCertificate verify C₀ δ (2 ^ k) x Y string) ∧
    let β := bitSize x
    let m := rankBound C (2 ^ k) δ 1
    WithSamplingOracle find c x
      (fun (Y, string) => IsFiltrationOver θ x U Y ∧ (∀ rows ∈ Y, AreHNFRows (δ * 2 ^ k) rows) ∧
        IsShortCertificate verify C₀ δ (2 ^ k) x Y string)
      m ((m * β) ^ C) (2 ^ (C * log (2 * 2 ^ k) ^ 2) * (m * β) ^ C)
```

## A5.1.40. `QL.P01.Corollary_25_17`

**Statement URL:** [PaperDefs/P01/PartThree.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartThree.lean#L224).

**Lean proof:** [`QL.P01.corollary_25_17`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Duality.lean#L32).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_25_17 : Prop := ForCosineFields fun k E _ _ _ =>
  ∀ (δ m : ℕ) (U : HermitianLattice E (Fin δ)) (η : ℝ), U.rank = δ → 2 ≤ δ → 0 < η → η ≤ 1 →
    1 ≤ m ∧ 3 * log (2 * 2 ^ k) + 5 / 4 * δ ^ 2 * log (m + δ) ≤ 2 * η * m ∨
      3 * δ ^ 2 * log (2 * δ * 2 ^ k / η) / η ≤ m → ∃ φ, IsCertificate U {W | IsTerm U W} η m φ
```

## A5.1.41. `QL.P01.Theorem_26_1a`

**Statement URL:** [PaperDefs/P01/PartFour.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFour.lean#L183).

**Lean proof:** [`QL.P01.theorem_26_1a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFour.lean#L31).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_26_1a : Prop := ∃ (P : Prog Empty Empty) (C : ℕ), ∀ m ≥ 1, ∀ (G X : Square m) (ε : ℚ) (t : Fin m → ℚ),
  IsGramMatrix G → IsShortDualSet G X → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, X, ε, t) (runningTime C m κ) (runningTime C m κ) (PointsWithin G t 1 ε)
```

## A5.1.42. `QL.P01.Theorem_26_1b`

**Statement URL:** [PaperDefs/P01/PartFour.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFour.lean#L195).

**Lean proof:** [`QL.P01.theorem_26_1b`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFour.lean#L79).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_26_1b : Prop :=
  (∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) ε Sigma (c : Fin m → ℚ), IsRadiusOneInput G X ε Sigma → ∀ κ,
    Returns P κ (G, X, ε, Sigma, c) (runningTime C m κ) (runningTime C m κ) (Samples (gaussian G Sigma c) ε)) ∧
  ∀ gates : GateSet, gates.Elementary → ∃ W C C', ∀ m ≥ 1, ∀ (G X : Square m) ε Sigma (c : Fin m → ℚ),
    IsRadiusOneInput G X ε Sigma → ∀ κ,
      WritesPreparation gates W C' κ (G, X, ε, Sigma, c) (runningTime C m κ) (fun y => gaussian G Sigma c {y}) ε
```

## A5.1.43. `QL.P01.ElementaryGatesExist`

**Statement URL:** [PaperDefs/P01/PartFour.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFour.lean#L203).

**Lean proof:** [`QL.P01.elementaryGatesExist`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFour.lean#L262).

**Complete formal statement** (namespace `QL.P01`):

```lean
def ElementaryGatesExist : Prop := ∃ gates : GateSet, gates.Elementary
```

## A5.1.44. `QL.P01.Theorem_26_3`

**Statement URL:** [PaperDefs/P01/PartFour.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFour.lean#L210).

**Lean proof:** [`QL.P01.theorem_26_3`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFour.lean#L229).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_26_3 : Prop :=
  ∃ C C', (∃ P, FindsForms C (runningTime C') P) ∧ ∃ P, FindsShortVectors C (runningTime C') P
```

## A5.1.45. `QL.P01.Abstract_ideals`

**Statement URL:** [PaperDefs/P01/PartFour.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFour.lean#L216).

**Lean proof:** [`QL.P01.abstract_ideals`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/IdealFactors.lean#L86).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Abstract_ideals : Prop := ∃ (P : Prog Empty Empty) (C : ℝ) (C' : ℕ), ∀ (K : Type) [Field K] [NumberField K] n k
  (F : GivenField K n k) (B : Square n ℚ) (I : FractionalIdealOf K), IsIdealBasis I (F.rows B) → ∀ κ,
    LasVegas P κ (F.input B) ((n : ℝ) ^ logb 2 n * runningTime C' n κ) (runningTime C' n κ) fun Y : Square n =>
      (LinearIndependent ℚ fun i => F.combination B (Y i)) ∧ ∀ i,
        canonicalNorm (F.combination B (Y i)) ≤ C * n ^ 2 * rootDiscr K * firstMinimum I
```

## A5.1.46. `QL.P01.Proposition_30_5`

**Statement URL:** [PaperDefs/P01/PartFour.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFour.lean#L226).

**Lean proof:** [`QL.P01.proposition_30_5`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFour.lean#L233).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Proposition_30_5 : Prop := ∃ C C' P, FindsShortVectorsInSubfields C (runningTime C') P
```

## A5.1.47. `QL.P01.Proposition_30_6`

**Statement URL:** [PaperDefs/P01/PartFour.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFour.lean#L231).

**Lean proof:** [`QL.P01.proposition_30_6`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFour.lean#L237).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Proposition_30_6 : Prop := ∃ C C' I₀ I₁, SamplesFromIdeals C (runningTime C') I₀ I₁
```

## A5.1.48. `QL.P01.Theorem_31_1`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L301).

**Lean proof:** [`QL.P01.theorem_31_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L39).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_31_1 : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G : Square m ℚ) (ε : ℚ), G.PosDef → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
  Returns P κ (G, ε) (sharperTime C m m κ) (sharperTime C 1 m κ) (BlocksOf G ε)
```

## A5.1.49. `QL.P01.Theorem_31_2a`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L306).

**Lean proof:** [`QL.P01.theorem_31_2a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L44).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_31_2a : Prop := ∃ P, ∃ C : ℕ, ∀ r ≥ 1, ∀ (G V' : Square r ℚ) (B V : Square r) (ε R₁sq R₂sq : ℚ),
  let N := generated (.range B)
  let k := max 1 (rankModTwo B)
  let R := max 1 √(R₁sq * R₂sq : ℚ)
  G.PosDef → B.det ≠ 0 → 0 < ε → ε ≤ 1 / 2 → IsFullRankSet G ℤ^r (rational V) R₁sq →
  IsFullRankSet G (G.toBilin'.dualSubmodule N) V' R₂sq → ∀ κ, Returns P κ (G, B, V, V', ε)
    (min ((r : ℝ) ^ 2 + 1) (C * (k * r + √(k * r) * logb 2 (4 * r * R))) ^ (logb 2 R + C) * (64 * κ : ℕ) ^ C)
    ((64 * κ : ℕ) ^ C) (SummandsIn G N ε)
```

## A5.1.50. `QL.P01.Theorem_31_2b`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L316).

**Lean proof:** [`QL.P01.theorem_31_2b`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L49).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_31_2b : Prop := ∃ P C, ∀ r ≥ 1, ∀ (G : Square r ℚ) (B : Square r) (ε : ℚ),
  G.PosDef → B.det ≠ 0 → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, B, ε) (sharperTime C (max 1 (rankModTwo B)) r κ) (sharperTime C 1 r κ)
      (SummandsIn G (generated (.range B)) ε)
```

## A5.1.51. `QL.P01.Theorem_31_4`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L323).

**Lean proof:** [`QL.P01.theorem_31_4`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L54).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_31_4 : Prop := ∃ P, ∃ C : ℕ, ∀ r ≥ 1, ∀ (G V' : Square r ℚ) (B V : Square r) (ε R₁sq R₂sq : ℚ)
  (Ω : List (List (Square r ℚ))) (generators : List (Square r ℚ)) (f : ℕ),
  let N := generated (.range B)
  let 𝔯 := operatorRing ℤ^r N (Ω.map List.toFinset)
  let 𝔮 := Submodule.span ℤ {X | X ∈ generators}
  let H := isometryGroup G ℤ^r (Ω.map List.toFinset) 𝔮
  let R := max 1 √(R₁sq * R₂sq : ℚ)
  let D := Module.finrank ℤ 𝔯
  let w := if f = 1 then D + 1 else D + ⌈C * logb 2 (4 * r * R) ^ 2⌉₊
  G.PosDef → B.det ≠ 0 → 0 < ε → ε ≤ 1 / 2 → IsFullRankSet G ℤ^r (rational V) R₁sq →
  IsFullRankSet G (G.toBilin'.dualSubmodule N) V' R₂sq → [] ∉ Ω →
  𝔮 ≤ 𝔯 → (2 : ℤ) • 𝔯 ≤ 𝔮 → 𝔮 * 𝔮 ≤ 𝔮 → 1 ≤ f → 𝔮 ^ f ≤ (2 : ℤ) • 𝔯 → IsFiniteTwoGroup H ∧ ∀ κ,
    Returns P κ (G, B, V, V', ε, Ω, generators) ((w : ℝ) ^ (logb 2 (R * f) + C) * (64 * κ : ℕ) ^ C)
      ((64 * κ : ℕ) ^ C) (GeneratorsOf H ε)
```

## A5.1.52. `QL.P01.Theorem_31_5`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L340).

**Lean proof:** [`QL.P01.theorem_31_5`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L59).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_31_5 : Prop := ∃ P C, ∀ u ≥ 1, ∀ (a m : ℕ) (G G' Z Z' : Square m) (ε : ℚ), m = u * 2 ^ a →
  IsGramMatrix G → IsGramMatrix G' → Z ^ 2 ^ a = -1 → Z' ^ 2 ^ a = -1 → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, G', Z, Z', ε)
      (sharperTime C 1 m κ +
        (2 ^ (u * (u + 1) / 2) : ℕ) * (u : ℝ) ^ (3 * logb 2 m) * (m : ℝ) ^ (5 / 2 * logb 2 m) * (64 * κ : ℕ) ^ C)
      (sharperTime C 1 m κ) <| OneSided (ε := ε)
      (TwoLists fun φ α => (∀ g ∈ φ, IsLinearIsometry G Z G' Z' g) ∧ ∀ g ∈ α, IsLinearIsometry G Z G Z g)
      (TwoLists (AreCosets (IsLinearIsometry G Z G' Z')))
```

## A5.1.53. `QL.P01.Abstract_moduleIsometries`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L352).

**Lean proof:** [`QL.P01.abstract_moduleIsometries`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Five.lean#L110).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Abstract_moduleIsometries : Prop := ∃ P, ∃ C d : ℕ, ∀ u ≥ 1, ∀ (a m : ℕ) (G G' Z Z' : Square m) (ε : ℚ),
  m = u * 2 ^ a → u ≤ logb 2 m → IsGramMatrix G → IsGramMatrix G' → Z ^ 2 ^ a = -1 → Z' ^ 2 ^ a = -1 →
  0 < ε → ε ≤ 1 / 2 → ∀ κ,
    let IsWanted := IsLinearIsometry G Z G' Z'
    Returns P κ (G, G', Z, Z', ε) ((m : ℝ) ^ (d * logb 2 m) * (64 * κ : ℕ) ^ C) (sharperTime C 1 m κ)
      (OneSided (∀ g ∈ ·, IsWanted g) (fun o : Option _ => o = none → ∀ g, ¬IsWanted g) ε)
```

## A5.1.54. `QL.P01.Corollary_39_8`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L363).

**Lean proof:** [`QL.P01.corollary_39_8`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L136).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_39_8 : Prop := ∃ P C, ∀ u ≥ 1, ∀ (n m : ℕ) (A : Type) [CommRing A] [IsReduced A] [Nontrivial A]
  (b : Module.Basis (Fin n) ℤ A) (bar : A ≃+* A) (G : Square m) (ρ : A →+* Square m) (ε : ℚ),
  let IsStandard (Φ : Matrix (Fin u × Fin n) (Fin m) ℤ) :=
    let φ (x : Fin m → ℤ) (i : Fin u) := ∑ k, (Φ *ᵥ x) (i, k) • b k
    φ.Bijective ∧ (∀ a x, φ (ρ a *ᵥ x) = a • φ x) ∧
      ∀ x y, ∑ i, Algebra.trace ℤ A (φ x i * bar (φ y i)) = x ⬝ᵥ G *ᵥ y
  m = u * n → (∀ (ψ : A →+* ℂ) x, ψ (bar x) = starRingEnd ℂ (ψ x)) → (∀ e : A, e * e = e → e = 0 ∨ e = 1) →
  IsGramMatrix G → (∀ a, (ρ a)ᵀ * G = G * ρ (bar a)) → (∃ Φ, IsStandard Φ) → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ
      (fun k => Algebra.leftMulMatrix b (b k), of fun l k => b.repr (bar (b k)) l, G, fun k => ρ (b k), ε)
      (sharperTime C u m κ) (sharperTime C 1 m κ) (OneSided (fun _ => True) IsStandard ε)
```

## A5.1.55. `QL.P01.Theorem_31_7a`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L377).

**Lean proof:** [`QL.P01.theorem_31_7a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L69).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_31_7a : Prop := ∃ P C, ∀ n ≥ 2, ∀ G : Square n, IsGramMatrix G →
  let X := ℤ^n
  IsFiniteTwoGroup (dualTwoStepGroup (rational G)) ∧
  (∀ h ∈ dualTwoStepGroup (rational G), IsIsometry (rational G) X (rational G) X h.1) ∧
  (∀ (G' : Square n ℚ) (φ : GL (Fin n) ℚ), IsIsometry (rational G) X G' X φ.1 →
    (fun h => φ * h * φ⁻¹) '' dualTwoStepGroup (rational G) = dualTwoStepGroup G') ∧
  ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 2 → ∀ κ, Returns P κ (G, ε) (sharperTime C n n κ) (sharperTime C 1 n κ)
    (GeneratorsOf (dualTwoStepGroup (rational G)) ε)
```

## A5.1.56. `QL.P01.Theorem_31_7b`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L387).

**Lean proof:** [`QL.P01.theorem_31_7b`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L74).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_31_7b : Prop := ∃ P C, ∀ n ≥ 2, ∀ (n' : ℕ) (G : Square n) (G' : Square n' ℚ) (ε : ℚ), IsGramMatrix G →
  G'.PosDef → 0 < ε → ε ≤ 1 / 2 → SpansMatrices (dualTwoStepGroup (rational G)) → ∀ κ,
    Returns P κ (G, G', ε) (sharperTime C n n κ) (sharperTime C 1 n κ) <| AllOf (ε := ε)
      fun g => ∃ h : n = n', IsIsometry (rational G) ℤ^n (G'.submatrix (.cast h) (.cast h)) ℤ^n g
```

## A5.1.57. `QL.P01.Theorem_31_7c`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L394).

**Lean proof:** [`QL.P01.theorem_31_7c`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Five.lean#L248).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_31_7c : Prop := ∀ n (G : Square n), IsScaledBarnesWall (rational G) → HasBinaryDiscriminant G →
  SpansMatrices (dualTwoStepGroup (rational G))
```

## A5.1.58. `QL.P01.BarnesWallLatticesExist`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L398).

**Lean proof:** [`QL.P01.barnesWallLatticesExist`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Five.lean#L244).

**Complete formal statement** (namespace `QL.P01`):

```lean
def BarnesWallLatticesExist : Prop :=
  ∀ j ≥ 1, ∃ G : Square (4 ^ j), IsScaledBarnesWall (rational G) ∧ HasBinaryDiscriminant G
```

## A5.1.59. `QL.P01.Abstract_barnesWall`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L403).

**Lean proof:** [`QL.P01.abstract_barnesWall`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L93).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Abstract_barnesWall : Prop := ∃ P C, ∀ n n' (G : Square n ℚ) (G' : Square n' ℚ) (ε : ℚ), IsScaledBarnesWall G →
  G'.PosDef → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, G', ε) (sharperTime C n n κ) (sharperTime C 1 n κ) <| AllOf (ε := ε)
      fun g => ∃ h : n = n', IsIsometry G ℤ^n (G'.submatrix (.cast h) (.cast h)) ℤ^n g
```

## A5.1.60. `QL.P01.Theorem_38_3a`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L409).

**Lean proof:** [`QL.P01.theorem_38_3a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L152).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_38_3a : Prop := ∃ P C, ∀ m ≥ 1, ∀ G : Square m, IsGramMatrix G → ∀ κ,
  LasVegas P κ G (sharperTime C 1 m κ) (sharperTime C 1 m κ) fun y : Square m × Square m =>
    IsShortDualSet G y.1 ∧ IsUnit y.2 ∧ IsDualFullRankSet G y.2 ((12 * m) ^ 2)
```

## A5.1.61. `QL.P01.Theorem_38_3b`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L418).

**Lean proof:** [`QL.P01.theorem_38_3b`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L159).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_38_3b : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (R₁sq ε τ : ℚ) (t : Fin m → ℚ),
  IsDualInput G X R₁sq ε → 0 ≤ τ → τ ≤ 1 / 2 → ∀ κ,
    Returns P κ (G, X, R₁sq, τ, ε, t) (radiusTime G C R₁sq τ κ) ((64 * κ) ^ C) (PointsWithin G t (1 - τ) ε)
```

## A5.1.62. `QL.P01.Theorem_38_3c`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L428).

**Lean proof:** [`QL.P01.theorem_38_3c`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L191).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_38_3c : Prop :=
  (∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) R₁sq ε τ Sigma (c : Fin m → ℚ), IsRadiusInput G X R₁sq ε τ Sigma → ∀ κ,
    Returns P κ (G, X, R₁sq, τ, ε, Sigma, c) (radiusTime G C R₁sq τ κ) (radiusTime G C R₁sq τ κ)
      (Samples (gaussian G Sigma c) ε)) ∧
  ∀ gates : GateSet, gates.Elementary → ∃ W C C', ∀ m ≥ 1, ∀ (G X : Square m) R₁sq ε τ Sigma (c : Fin m → ℚ),
    IsRadiusInput G X R₁sq ε τ Sigma → ∀ κ,
      WritesPreparation gates W C' κ (G, X, R₁sq, τ, ε, Sigma, c) (radiusTime G C R₁sq τ κ)
        (fun y => gaussian G Sigma c {y}) ε
```

## A5.1.63. `QL.P01.Theorem_38_3d`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L439).

**Lean proof:** [`QL.P01.theorem_38_3d`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L202).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_38_3d : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G X : Square m) (R₁sq ε : ℚ), IsDualInput G X R₁sq ε → ∀ κ,
  let k := rankModTwo G + 1
  let steps := if R₁sq = (12 * m) ^ 2 then sharperTime C k m κ else ((k * m : ℕ) : ℝ) ^ logb 2 R₁sq * (64 * κ : ℕ) ^ C
  Returns P κ (G, X, R₁sq, ε) steps ((64 * κ) ^ C)
    (OneSided (AreUnimodularSummands G) (AreAllUnimodularSummands G) ε)
```

## A5.1.64. `QL.P01.Corollary_38_4`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L447).

**Lean proof:** [`QL.P01.corollary_38_4`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartOne.lean#L215).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_38_4 : Prop :=
  ∃ A₀ A₁ C, IsSampler A₀ A₁ (sharperTime C 1) C fun G Sigma ε => HasWidthForRadius G Sigma ε (1 / √2)
```

## A5.1.65. `QL.P01.Theorem_38_5`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L457).

**Lean proof:** [`QL.P01.theorem_38_5`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFour.lean#L241).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_38_5 : Prop := ∃ C C',
  let T := sharperTime C' 1
  (∃ P, FindsForms C T P) ∧ (∃ P, FindsShortVectors C T P) ∧ (∃ P, FindsShortVectorsInSubfields C T P) ∧
    ∃ I₀ I₁, SamplesFromIdeals C T I₀ I₁
```

## A5.1.66. `QL.P01.Abstract_lowerBoundsFail`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L465).

**Lean proof:** [`QL.P01.abstract_lowerBoundsFail`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L79).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Abstract_lowerBoundsFail : Prop :=
  (IsFamily (· + 1) (fun _ => 1) ∧ ∃ P, ∀ c > (0 : ℝ), ∀ a, Searches P (· + 1) (fun _ => 1) a (c * ·)) ∧
  let n (i : ℕ) := (i + 1) + (i + 1)
  let Q (i : ℕ) : Fin 2 → Square (n i) ℚ := scalePair 1 2
  (∀ b, IsFamily n (Q · b)) ∧ (∀ i, SameGenus (Q i 0) (Q i 1)) ∧
    ∃ P, ∀ c > (0 : ℝ), ∀ a, Distinguishes P n Q a (c * ·)
```

## A5.1.67. `QL.P01.Statement_smallerBounds`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L477).

**Lean proof:** [`QL.P01.statement_smallerBounds`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L85).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Statement_smallerBounds : Prop := ∀ C C' a : ℕ, ∀ᶠ m : ℕ in atTop, ∀ k ∈ Set.Icc 1 (m + 1), ∀ κ ≥ 1,
  64 * κ ≤ m ^ a → sharperTime C k m κ < runningTime C' m κ
```

## A5.1.68. `QL.P01.Theorem_40_3a`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L482).

**Lean proof:** [`QL.P01.theorem_40_3a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L141).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_40_3a : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G Z G' Z' : Square m) (e u : ℕ) (V : List (Square m)) (ε : ℚ),
  ArePiInputs G Z G' Z' e u V ε → IsFiniteTwoGroup (flagGroup G Z (flagOf V)) ∧
    ∀ V', IsCompleteFlag Z' u (flagOf V') → ∀ κ, Returns P κ (G, G', Z, Z', e, V, ε, V')
      (sharperTime C 1 m κ + flagFactor (commutantRank Z Z') m u e * (64 * κ : ℕ) ^ C) (sharperTime C 1 m κ)
      (OneAndGenerators (fun φ => IsLinearIsometry G Z G' Z' φ ∧ (flagOf V).map (image φ) = flagOf V')
        (flagGroup G Z (flagOf V)) ε)
```

## A5.1.69. `QL.P01.Theorem_40_3b`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L492).

**Lean proof:** [`QL.P01.theorem_40_3b`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L146).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_40_3b : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G Z G' Z' : Square m) (e u : ℕ) (V : List (Square m)) (ε : ℚ),
  let H := flagGroup G Z (flagOf V)
  ArePiInputs G Z G' Z' e u V ε → ∀ κ, Returns P κ (G, G', Z, Z', e, V, ε)
    (sharperTime C 1 m κ + (2 ^ (u * (u + 1) / 2) : ℕ) * flagFactor (commutantRank Z Z') m u e * (64 * κ : ℕ) ^ C)
    (sharperTime C 1 m κ) <| OneSided (ε := ε)
    (TwoLists fun φ α => (∀ g ∈ φ, IsLinearIsometry G Z G' Z' g) ∧
      (φ.Pairwise fun g g' => (flagOf V).map (image g) ≠ (flagOf V).map (image g')) ∧ AreElementsOf H α)
    (TwoLists fun φ α => generatedGroup α = H ∧ AreCosets (IsLinearIsometry G Z G' Z') φ α)
```

## A5.1.70. `QL.P01.Theorem_40_3c`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L503).

**Lean proof:** [`QL.P01.theorem_40_3c`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L151).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Theorem_40_3c : Prop := ∃ P C, ∀ m ≥ 1, ∀ (G Z G' Z' : Square m) (e u : ℕ) (V : List (Square m)) (ε : ℚ),
  let Λ := ℤ^m
  ArePiInputs G Z G' Z' e u V ε → IsFiniteTwoGroup (residueGroup G Z) ∧ ∀ Θ : Square m,
    (∀ x ∈ Λ, rational Θ *ᵥ x ∈ image (rational Z') Λ ↔ x ∈ image (rational Z) Λ) →
    (∀ y ∈ Λ, ∃ x ∈ Λ, rational Θ *ᵥ x - y ∈ image (rational Z') Λ) → ∀ κ,
      Returns P κ (G, G', Z, Z', e, V, ε, Θ)
        (sharperTime C 1 m κ + (commutantRank Z Z' : ℝ) ^ logb 2 (m ^ 2 * e) * (64 * κ : ℕ) ^ C) (sharperTime C 1 m κ)
        (OneAndGenerators
          (fun φ => IsLinearIsometry G Z G' Z' φ ∧ ∀ x ∈ Λ, rational Θ *ᵥ x - φ *ᵥ x ∈ image (rational Z') Λ)
          (residueGroup G Z) ε)
```

## A5.1.71. `QL.P01.Proposition_42_1`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L517).

**Lean proof:** [`QL.P01.proposition_42_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Apply.lean#L74).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Proposition_42_1 : Prop := ∀ (m : ℕ) (G₁ G₂ U : Square m) (c : ℤ),
  IsGramMatrix G₁ → IsGramMatrix G₂ → IsUnit U → G₁ = Uᵀ * G₂ * U → 3 ≤ c →
  let b (u w u' w' : Fin m → ℤ) : ℚ := (u ⬝ᵥ G₁ *ᵥ u' + (c - 1) * w ⬝ᵥ G₂ *ᵥ w' : ℤ) / c
  let InM (u w : Fin m → ℤ) := ∀ i, w i ≡ (U *ᵥ u) i [ZMOD c]
  (∀ u w u' w', InM u w → InM u' w' → ∃ z : ℤ, b u w u' w' = z) ∧
  (∀ u w, InM u w ↔ ∃ x z, u = x + -(c - 1) • z ∧ w = U *ᵥ x + U *ᵥ z) ∧
  ∀ x z, b x (U *ᵥ x) (-(c - 1) • z) (U *ᵥ z) = 0 ∧ b x (U *ᵥ x) z (U *ᵥ z) = (x ⬝ᵥ G₁ *ᵥ z : ℤ) ∧
    b (-(c - 1) • x) (U *ᵥ x) (-(c - 1) • z) (U *ᵥ z) = ((c - 1) * x ⬝ᵥ G₁ *ᵥ z : ℤ)
```

## A5.1.72. `QL.P01.Corollary_42_4`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L528).

**Lean proof:** [`QL.P01.corollary_42_4`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L171).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_42_4 : Prop := ∃ P, ∃ C : ℕ, ∀ m ≥ 1, ∀ (G : Square m) (ε g : ℚ), IsGramMatrix G → 0 < ε → ε ≤ 1 / 2 →
  IsFullRankSet (rational G) ℤ^m 1 g → ∀ κ,
    Returns P κ (G, ε) (((m : ℝ) ^ 2 + 1) ^ (logb 2 g + C) * (64 * κ : ℕ) ^ C) ((64 * κ : ℕ) ^ C)
      (BlocksOf (rational G) ε)
```

## A5.1.73. `QL.P01.Corollary_42_6a`

**Statement URL:** [PaperDefs/P01/PartFive.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean#L535).

**Lean proof:** [`QL.P01.corollary_42_6a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/PartFive.lean#L176).

**Complete formal statement** (namespace `QL.P01`):

```lean
def Corollary_42_6a : Prop := ∃ P, ∃ C : ℕ, ∀ m ≥ 1, ∀ q ≥ 2, ∀ (code : AddSubgroup (Fin m → ZMod q))
  (G G' : Square m ℚ) (ε : ℚ), HasTrivialHull code → IsConstructionA code G → G'.PosDef → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    let IsWanted := IsIsometry G ℤ^m G' ℤ^m
    Returns P κ (q, G, G', ε) (sharperTime C m m κ + 2 ^ logb 2 (2 * m) ^ C * (64 * κ : ℕ) ^ C)
      (sharperTime C 1 m κ) (OneSided (∀ φ ∈ ·, IsWanted φ) (fun o : Option _ => o = none → ∀ φ, ¬IsWanted φ) ε)
```

## A5.1.74. `QL.Minimal.RotationTheorem`

**Statement URL:** [PaperDefs/P01/Cases.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Cases.lean#L440).

**Lean proof:** [`QL.Minimal.rotation`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Cases.lean#L27).

**Complete formal statement** (namespace `QL.Minimal`):

```lean
def RotationTheorem : Prop :=
  ∃ program : QuantumProgram, ∃ c outputDegree : ℕ, ∀ rank ≥ 1, ∀ entryWords ≥ 1,
    program.SolvesEveryInstance (orthonormalBasisOfRotation rank entryWords outputDegree) (told := [rank, entryWords])
      (time := 2 ^ (c * rank.log2 ^ 2) * squareBits rank entryWords ^ c)
```

## A5.1.75. `QL.Minimal.UnitVectorsFromGramTheorem`

**Statement URL:** [PaperDefs/P01/Cases.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Cases.lean#L449).

**Lean proof:** [`QL.Minimal.unitVectorsFromGram`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Cases.lean#L39).

**Complete formal statement** (namespace `QL.Minimal`):

```lean
def UnitVectorsFromGramTheorem : Prop :=
  ∃ program : QuantumProgram, ∃ c outputDegree : ℕ, ∀ rank ≥ 1, ∀ entryWords ≥ 1,
    program.SolvesEveryInstance (unitVectorsFromGramMatrix rank entryWords outputDegree) (told := [rank, entryWords])
      (time := 2 ^ (c * rank.log2 ^ 2) * gramMatrixBits rank entryWords ^ c)
```

## A5.1.76. `QL.Minimal.ModuleSISTheorem`

**Statement URL:** [PaperDefs/P01/Cases.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Cases.lean#L461).

**Lean proof:** [`QL.Minimal.moduleSIS_exists`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Cases.lean#L44).

**Complete formal statement** (namespace `QL.Minimal`):

```lean
def ModuleSISTheorem : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rows ≥ 1, ∀ columns > rows,
    ∀ n ≥ 32, n.isPowerOfTwo → ∀ q ≤ 2 ^ n, normBound n rows columns q < q →
      program.SolvesEveryInstance (moduleSIS n rows columns q (normBound n rows columns q))
        (told := [n, rows, columns]) (time := 2 ^ (c * columns ^ 8 * n.log2 ^ 2))
```

## A5.1.77. `QL.Minimal.ModuleLWEGeneral.AllRanksTheorem`

**Statement URL:** [PaperDefs/P01/Cases.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Cases.lean#L475).

**Lean proof:** [`QL.Minimal.ModuleLWEGeneral.allRanks`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Cases.lean#L56).

**Complete formal statement** (namespace `QL.Minimal.ModuleLWEGeneral`):

```lean
def AllRanksTheorem : Prop :=
  ∃ (P : QuantumProgram) (C : ℕ),
    ∀ (x : Parameters) [NeZero x.q] (Seed : Type) [Fintype Seed] [Nonempty Seed] (χ : Seed → ℤ),
      x.Admissible → x.IsSampler χ →
        P.Uses Arity.empty.withCoin x.told { time := x.time C, qubits := x.time C } ∧
        (1 - x.badFraction) / 2 ≤ (problem x.n x.d x.m x.q χ).adv P x.told (x.time C)
```

## A5.1.78. `QL.Minimal.ModuleLWETheorem`

**Statement URL:** [PaperDefs/P01/Cases.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Cases.lean#L494).

**Lean proof:** [`QL.Minimal.moduleLWE_exists`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Cases.lean#L51).

**Complete formal statement** (namespace `QL.Minimal`):

```lean
def ModuleLWETheorem : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ rank ≥ (1 : ℕ),
    ∀ᶠ n : ℕ in largePowersOfTwo, ∀ noise ≥ 1, ∀ q ∈ Set.Icc (11 * rank * noise ^ 2 * n) (2 ^ n),
      ForAllButFraction (2 ^ (-(n : ℝ) / (240 * rank))) fun A : Fin rank → Fin rank → Fin n → Fin q =>
        program.SolvesEveryInstance (moduleLWE A noise) (told := [n, rank, rank])
          (time := 2 ^ (c * rank ^ 8 * n.log2 ^ 2))
```

## A5.1.79. `QL.Minimal.MLDSALike.KeyRecoveryInFamiliesTheorem`

**Statement URL:** [PaperDefs/P01/Cases.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Cases.lean#L540).

**Lean proof:** [`QL.Minimal.MLDSALike.keyRecoveryInFamilies`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Signing.lean#L20).

**Complete formal statement** (namespace `QL.Minimal.MLDSALike`):

```lean
def KeyRecoveryInFamiliesTheorem : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ p ∈ parameterSets,
    ∀ n ≥ 2 ^ 30, n.isPowerOfTwo → ∀ q ∈ Set.Icc (32736 * n) (2 ^ n), q.Prime →
      program.SolvesAllInstancesButFraction (keyRecovery p n q) (told := [n, p.rows]) (time := 2 ^ (c * n.log2 ^ 2))
        (fraction := 2 ^ (-(n : ℝ) / 2 ^ 15))
```

## A5.1.80. `QL.Minimal.MLKEMLike.KeyRecoveryInFamiliesTheorem`

**Statement URL:** [PaperDefs/P01/Cases.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Cases.lean#L511).

**Lean proof:** [`QL.Minimal.MLKEMLike.keyRecoveryInFamilies`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Cases.lean#L62).

**Complete formal statement** (namespace `QL.Minimal.MLKEMLike`):

```lean
def KeyRecoveryInFamiliesTheorem : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ p ∈ parameterSets,
    ∀ n ≥ 2 ^ 29, n.isPowerOfTwo → ∀ q ∈ Set.Icc (13 * n) (2 ^ n), q.Prime →
      program.SolvesAllInstancesButFraction (keyRecovery p n q) (told := [n, p.rank]) (time := 2 ^ (c * n.log2 ^ 2))
        (fraction := 2 ^ (-(n : ℝ) / 2 ^ 17))
```

## A5.1.81. `QL.Minimal.MLKEMLike.MessageRecoveryInFamiliesTheorem`

**Statement URL:** [PaperDefs/P01/Cases.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Cases.lean#L523).

**Lean proof:** [`QL.Minimal.MLKEMLike.messageRecoveryInFamilies`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P01/Cases.lean#L69).

**Complete formal statement** (namespace `QL.Minimal.MLKEMLike`):

```lean
def MessageRecoveryInFamiliesTheorem : Prop :=
  ∃ program : QuantumProgram, ∃ c : ℕ, ∀ p ∈ parameterSets,
    ∀ n ≥ 2 ^ 30, n.isPowerOfTwo → ∀ q ∈ Set.Icc (13 * n) (2 ^ n), q.Prime →
      ∀ uBits ≤ n, 2 ^ p.du * q ≤ 3329 * 2 ^ uBits → ∀ message,
        program.SolvesAllInstancesButFraction (messageRecovery p n q uBits message) (told := [n, p.rank])
          (time := 2 ^ (c * n.log2 ^ 2)) (fraction := 2 ^ (-(n : ℝ) / 2 ^ 19))
```
