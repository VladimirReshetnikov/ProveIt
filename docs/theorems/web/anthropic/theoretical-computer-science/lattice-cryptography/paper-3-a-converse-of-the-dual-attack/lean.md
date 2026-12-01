# A5.3. A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates: Lean

[Web catalog](../../../../README.md) › [Anthropic](../../../README.md) › [Theoretical computer science](../../README.md) › [A5](../README.md) › [A5.3](README.md)

Natural-language statements: [`statements.md`](statements.md). Definitions used in the formal statements: [`lean-notation.md`](../lean-notation.md).

## A5.3.1. `QL.P03.Theorem_A`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L322).

**Lean proof:** [`QL.P03.theorem_A`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Named/Papers03.lean#L13).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Theorem_A : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ A : TwoForms,
  ∀ (n p : ℕ) (B : RatMatrix n n) (τ2 δ : ℚ) (D : QuantumCircuit 𝒢.Gate),
    1 ≤ n → HasIndependentColumns B → 0 < τ2 → 0 < δ → δ ≤ 1 → IsDistinguisher D (n * p) →
    let finds := A.FindsInLinearTime ⌈1 / δ⌉₊ (B, τ2, δ, unary p) D (C * n ^ 7 / δ * log (2 * n / δ) ^ 3)
      (ShortDual B (C * √n * log (2 * n / δ) / √τ2))
    finds 0 ∧ (δ ≤ circuitAdvantage D (digits p) (noiseModLattice B p √τ2) (uniformLaw _) → finds (1 / 2))
```

## A5.3.2. `QL.P03.Abstract_converse`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L332).

**Lean proof:** [`QL.P03.abstract_converse`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03One.lean#L115).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Abstract_converse : Prop :=
  ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ D : ∀ n, RatMatrix n n → RatVector n → ℕ → QuantumCircuit 𝒢.Gate,
  FP (fun z : Σ n, RatMatrix n n × RatVector n × ℕ => (z.2.1, z.2.2.1, unary z.2.2.2))
    (fun z => D z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
  ∀ n (B : RatMatrix n n) (d : RatVector n) (p : ℕ),
    HasIndependentColumns B → toSpace d ∈ dual (latticeOf B) → d ≠ 0 →
    IsDistinguisher (D n B d p) (n * p) ∧ ∀ τ > (0 : ℝ),
      let advantage := circuitAdvantage (D n B d p) (digits p) (noiseModLattice B p τ) (uniformLaw _)
      let rounding := π * (∑ i, |(Bᵀ *ᵥ d) i| : ℚ) + 4
      |advantage - exp (-π * τ ^ 2 * ‖toSpace d‖ ^ 2) / 2| ≤ rounding * 2⁻¹ ^ p ∧
        ∀ c : ℝ, ‖toSpace d‖ ≤ c * √(log n) / τ → 4 * rounding * n ^ (π * c ^ 2) ≤ 2 ^ p →
          1 / (4 * n ^ (π * c ^ 2)) ≤ advantage
```

## A5.3.3. `QL.P03.Abstract_Regev`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L349).

**Lean proof:** [`QL.P03.abstract_Regev`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03One.lean#L193).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Abstract_Regev : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (P : Prog Empty Empty) (e : ℕ),
  ∀ (c : ℕ) (t : ℝ), 0 < t → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (D : QuantumCircuit 𝒢.Gate),
    let m := ⌈(1 + t) * (n + 1) * logb 2 q⌉₊
    let α2 : ℚ := 1 / (n * Nat.clog 2 n ^ 4)
    q.Prime → n ^ 2 ≤ q → q ≤ 2 * n ^ 2 → BreaksEncryption D n m q √α2 (1 / n ^ c) →
      SolvesInTime P e (n ^ C) (((n, m, q, unary c), D), ·) (CVP (n - 1) (C * n ^ (3 / 2 : ℝ) * log n ^ 4)) n
```

## A5.3.4. `QL.P03.Theorem_B`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L359).

**Lean proof:** [`QL.P03.theorem_B`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03.lean#L82).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Theorem_B : Prop := ∀ ξ ∈ Set.Ico (1 : ℝ) 2, ∃ C ≥ (1 : ℕ), ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ (R : PolyOracleProgram) (e : ℕ), ∀ (k m l p n : ℕ) (α δ : ℚ) (solver : Bool) (V : QuantumCircuit 𝒢.Gate),
    let q : ℕ := 2 ^ l; let ℓ := log (n * m / δ); let Q := C * n ^ (5 / 2 : ℝ) * √(ℓ * log n)
    2 ≤ n → Q ≤ α * q → n ≤ ξ * (k * l / logb 2 (Q / α) - C * √n) → AttacksLWE V solver k m q p α δ →
      SolvesByCalls R e (n + m + ⌈1 / δ⌉₊) (k, m, q, p, α, δ, solver) V ((n * m / δ) ^ C)
        (SIVP n (C * n ^ (5 / 4 : ℝ) * √ℓ * α ^ (-1 / 2 : ℝ))) n
```

## A5.3.5. `QL.P03.Theorem_C`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L370).

**Lean proof:** [`QL.P03.theorem_C`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03Ranks.lean#L54).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Theorem_C : Prop :=
  ∃ (C : ℝ) (secret : ∀ {N k q p : ℕ}, Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N) → Fin k → ZMod q),
  let Input := Σ N k q p : ℕ, Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N)
  FP (ι := {x : Input // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1}) (·.1.2.2.2.2) (fun x => secret x.1.2.2.2.2) ∧
  ∀ (N k q p : ℕ) [NeZero q] (α γ ε : ℝ), C ≤ N → 1 ≤ k → k ≤ (3 / 4 : ℝ) * N → 2 ≤ q → C * √N ≤ q ^ (k / N : ℝ) →
    logb 2 q ≤ 2 ^ N → 0 < α → 1 ≤ γ → 0 < ε → ε < 1 → C * γ * √(N * log (N / ε)) * q ^ (k / N : ℝ) ≤ 1 / α →
    logb 2 (C * N / α) ≤ p →
    ∀ (s : Fin k → ZMod q) (Z : Matrix (Fin k) (Fin N) (ZMod q) → PMF (Fin N → RatVector N)),
      (∀ A, ∀ z ∈ (Z A).support, IsSIVP γ (kernelLattice A) z) →
      1 - (ε + 2 ^ (-N / 8 : ℝ)) ≤ ((lweTorusAt N q p α s).bind fun x => (Z x.1ᵀ).map fun z => secret (x, z)).prob {s}
```

## A5.3.6. `QL.P03.Theorem_20_1`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L396).

**Lean proof:** [`QL.P03.theorem_20_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03Ranks.lean#L226).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Theorem_20_1 : Prop := ∃ C₀ : ℕ, ∀ K ≥ (1 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ (R₁ R₂ R₃ : PolyOracleProgram) (e : ℕ), ∀ (k m l n : ℕ) (α δ : ℚ),
    let q := 2 ^ l; let N := criticalRank k q α; let ϑ := hermiteExponent k q α; let ℓα := logb 2 (1 / α)
    2 ≤ k → 1 ≤ m → m ≤ (k : ℝ) ^ K → 0 < α → α < 1 → (k : ℝ) ^ (-K) ≤ δ → δ ≤ 1 → C * logb 2 k ≤ ℓα →
    ℓα + C * logb 2 k ≤ l → l ≤ (k : ℝ) ^ K → N / K ≤ n → n ≤ K * N →
    (∀ p solver (V : QuantumCircuit 𝒢.Gate), AttacksLWE V solver k m q p α δ →
      SolvesByCalls R₁ e k ((k, m, q, p, α, δ, solver), n) V (k ^ C) (SIVP n (2 ^ ((1 + ε) * ϑ * n))) n) ∧
    (∀ V : QuantumCircuit 𝒢.Gate, IsSolverUpToLength V (SIVP n (2 ^ ((1 - ε) * ϑ * n))) (k ^ C) →
      SolvesLWEByCalls R₂ e k (k, m, q, α, δ, n) V (k ^ C) C₀ k ⌈N⌉₊ q α) ∧
    ∀ (k' q' : ℕ) (α' : ℚ), let ℓα' := logb 2 (1 / α')
      1 ≤ k' → 2 ≤ q' → 0 < α' → α' < 1 → ℓα' ≤ logb 2 q' → logb 2 q' ≤ (k : ℝ) ^ K → ℓα / K ≤ ℓα' → ℓα' ≤ K * ℓα →
      (1 + ε) * ϑ ≤ hermiteExponent k' q' α' →
      ∃ m' : ℕ, m' ≤ 5 * K * N ∧ ∀ p solver (V : QuantumCircuit 𝒢.Gate), AttacksLWE V solver k m q p α δ →
        SolvesLWEByCalls R₃ e k ((k, m, q, p, α, δ, solver), n, k', q', α') V (k ^ C) C₀ k' m' q' α'
```

## A5.3.7. `QL.P03.Corollary_18_9`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L415).

**Lean proof:** [`QL.P03.corollary_18_9`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03.lean#L293).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Corollary_18_9 : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (R : PolyOracleProgram) (e : ℕ),
  ∀ (n : ℕ) (γ : ℚ) (V : QuantumCircuit 𝒢.Gate), let b := (n + bitSize γ) ^ C; let V' := V.resize b (C * b ^ 3)
    C ≤ n → 1 ≤ γ → IsSolverUpToLength V (SVP (n + 1) γ) b → ∀ B, HasIndependentColumns B →
      R.RunsTemplates 0 (γ, B) (V'.spec 𝒢.Gate) (fun T => T.WellFormed b (C * b ^ 3) ∧ T.Plain) (C * n ^ 2)
        ((bitSize (γ, B) + 2) ^ e) (1 - 2⁻¹ ^ n ≤ (SIVP n (C * n * √γ)).wins B ·)
```

## A5.3.8. `QL.P03.Abstract_exponents`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L425).

**Lean proof:** [`QL.P03.abstract_exponents`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03Linear.lean#L110).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Abstract_exponents : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∀ (a c θ : ℝ) (d n₀ : ℕ) (R : ℕ × ℚ → ℕ → Prop),
  let dom (i : ℕ × ℚ) := n₀ ≤ i.1 ∧ (i.1 : ℝ) ^ c ≤ i.2 ∧ i.2 ≤ 2 ^ i.1
  (∀ i r, dom i → R i r → 1 ≤ r ∧ r ≤ i.1 + d) →
  (θ < 2 ∧ IsBlackBox 𝒢 dom (fun i => SVP i.1 (i.1 ^ a * i.2 ^ θ)) (fun i => .all (R i) (SIVP · i.2)) ∨
    θ < 1 / 2 ∧ IsBlackBox 𝒢 dom (fun i => SIVP i.1 (i.1 ^ a * i.2 ^ θ)) fun i => .all (R i) (SVP · i.2)) →
  QuasiPolynomialTime
```

## A5.3.9. `QL.P03.Theorem_5_1`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L442).

**Lean proof:** [`QL.P03.theorem_5_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03Decoding.lean#L105).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Theorem_5_1 : Prop := ∃ (κ : ℕ → ℚ → ℕ) (H : Prog Empty Empty) (P₁ P₂ : PolyOracleProgram) (C : ℕ),
  (∀ n δ, 1 ≤ n → 0 < δ → δ ≤ 1 → κ n δ ≤ C * log (2 * n / δ)) ∧
  FP (fun z : {z : ℕ × ℚ // 1 ≤ z.1 ∧ 0 < z.2 ∧ z.2 ≤ 1} => (unary z.1.1, z.1.2)) (fun z => κ z.1.1 z.1.2) ∧
  ∀ (n p : ℕ) (B : RatMatrix n n) (τ2 δ ε : ℚ) (a : (Fin n → ZMod (2 ^ p)) → PMF Bool),
    1 ≤ n → HasIndependentColumns B → 0 < τ2 → 0 < δ → δ ≤ 1 → 0 < ε → ε < 1 →
    let u := n + ⌈1 / δ⌉₊ + ⌈1 / ε⌉₊.size
    P₁.Runs u (B, τ2, δ, ε, unary p) (asOracle a) ⊤ (u ^ C : ℕ)
      fun μ : PMF (Option (RatVector n ⊕ Σ k, RatMatrix n k × RatMatrix k k × List Bool)) =>
      (∀ k S Γ w, some (.inr ⟨k, S, Γ, w⟩) ∈ μ.support →
        ∀ (a' : (Fin n → ZMod (2 ^ p)) → PMF Bool) (τ'2 : ℚ) (x : RatVector n),
        P₂.Runs (γ := Fin k → ℤ) (u + p) (w, τ'2, x) (asOracle a') ⊤ (u ^ C : ℕ) ⊤) ∧
      (δ ≤ Cryptography.testAdvantage a (noiseModLattice B p √τ2) (uniformLaw _) →
        (1 : ℝ) - ε ≤ μ.prob {o | ∃ y ∈ o, match y with
        | .inl d => ShortDual B (√(κ n δ) / √τ2) d
        | .inr ⟨_, S, Γ, w⟩ => IsDenseSublattice B a √τ2 δ (κ n δ) S Γ ∧ ∃ h : ℕ,
            (∃ T, DeterministicTime H w T (· = h)) ∧ h ≤ (bitSize (B, τ2, δ) + p + 2) ^ C ∧
            DecodesQuotient P₂ (u + p) (u ^ C) B a (√τ2 / κ n δ) S w h})
```

## A5.3.10. `QL.P03.Corollary_5_2`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L463).

**Lean proof:** [`QL.P03.corollary_5_2`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Named/Papers03.lean#L17).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Corollary_5_2 : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Alg : TwoForms,
  ∀ (m n q g : ℕ) [NeZero q] [NeZero g] (A : Matrix (Fin m) (Fin n) ℤ) (α2 δ : ℚ) (D : QuantumCircuit 𝒢.Gate),
    1 ≤ m → 1 ≤ n → 2 ≤ q → 0 < α2 → 0 < δ → δ ≤ 1 → IsDistinguisher D (m * Nat.clog 2 (g * q)) →
    δ ≤ circuitAdvantage D (digits (Nat.clog 2 (g * q))) (roundedLWE q g √α2 A) (uniformLaw _) →
      Alg.FindsInLinearTime ⌈1 / δ⌉₊ (A, q, g, α2, δ) D (C * m ^ 7 / δ * log (2 * m / δ) ^ 3)
        ((SIS n m q (C * √m * log (2 * m / δ) / √α2)).IsSolution (Aᵀ.map (↑))) (1 / 2)
```

## A5.3.11. `QL.P03.Corollary_12_1`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L475).

**Lean proof:** [`QL.P03.corollary_12_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03One.lean#L123).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Corollary_12_1 : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (P₁ P₂ P₃ P₄ : Prog Empty Empty) (e : ℕ),
  ∀ (n m q : ℕ) [NeZero q] (α2 δ : ℚ) (D : QuantumCircuit 𝒢.Gate), 2 ≤ n → 2 ≤ m → 2 ≤ q → 0 < α2 → α2 < 1 →
    0 < δ → δ ≤ 1 → C * √m * logb 2 (m / δ) ≤ √α2 * q →
    let γ := C * √(n * m * logb 2 (n * m / (√α2 * δ))) * logb 2 (m / δ) / √α2
    let u := m + ⌈1 / δ⌉₊ + ⌈1 / α2⌉₊
    (∀ (g : ℕ) [NeZero g], BreaksDecisionLWE D n m q g √α2 δ →
      SolvesInTime P₁ e u (((n, m, q, g, α2, δ), D), ·) (MinimaFiltration n γ) n ∧
        SolvesInTime P₂ e u (((n, m, q, g, α2, δ), D), ·) (CVP (n - 1) γ) n) ∧
    (BreaksEncryption D n m q √α2 (2 * δ + 2 * √(q ^ (n + 1) / 2 ^ m)) →
      SolvesInTime P₃ e u (((n, m, q, α2, δ), D), ·) (MinimaFiltration n γ) n ∧
        SolvesInTime P₄ e u (((n, m, q, α2, δ), D), ·) (CVP (n - 1) γ) n)
```

## A5.3.12. `QL.P03.Proposition_13_1`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L490).

**Lean proof:** [`QL.P03.proposition_13_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03OneT.lean#L242).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Proposition_13_1 : Prop := ∀ n ≥ 6, ∃ (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (τ : ℝ)
  (a : EuclideanSpace ℝ (Fin n) → ℝ), 0 < τ ∧ Measurable a ∧ (∀ z, a z ∈ Set.Icc 0 1) ∧
    (∀ v ∈ spannedLattice b, a.Periodic v) ∧
    0.72 ≤ |∫ z, a (.toLp 2 z) ∂(.pi fun _ => realGaussian τ) - ⨍ z in ZSpan.fundamentalDomain b, a z| ∧
    ∀ d ∈ Euclid.dual (spannedLattice b), d ≠ 0 → 0.07 * √n / τ ≤ ‖d‖
```

## A5.3.13. `QL.P03.Proposition_16_5`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L500).

**Lean proof:** [`QL.P03.proposition_16_5`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03.lean#L272).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Proposition_16_5 : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (R : PolyOracleProgram) (e : ℕ),
  ∀ (k m l p n : ℕ) (α δ : ℚ) (solver : Bool) (V : QuantumCircuit 𝒢.Gate), let q : ℕ := 2 ^ l; let ℓ := log (n * m / δ)
    C ≤ n → C * n * √ℓ ≤ α * q → n * logb 2 (C * n * √ℓ / α) ≤ k * l → AttacksLWE V solver k m q p α δ →
      SolvesByCalls R e (n + m + ⌈1 / δ⌉₊) (k, m, q, p, α, δ, solver) V ((n * m / δ) ^ C)
        (MinimaFiltration n (C * n ^ (3 / 2 : ℝ) * ℓ / α)) n
```

## A5.3.14. `QL.P03.Overview_moduli`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L508).

**Lean proof:** [`QL.P03.overview_moduli`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03.lean#L96).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Overview_moduli : Prop := ∀ ξ ∈ Set.Ico (1 : ℝ) 2, ∃ C ≥ (1 : ℕ), ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ (R : PolyOracleProgram) (e : ℕ), ∀ (k m q p n : ℕ) (α δ : ℚ) (solver : Bool) (V : QuantumCircuit 𝒢.Gate),
    let ℓ := log (n * m / δ); let Q := C * n ^ (5 / 2 : ℝ) * √(ℓ * log n)
    2 ≤ n → n * Q ≤ α * q → n ≤ ξ * (k * logb 2 (q / n) / logb 2 (Q / α) - C * √n) → AttacksLWE V solver k m q p α δ →
      SolvesByCalls R e (n + m + ⌈1 / δ⌉₊) (k, m, q, p, α, δ, solver) V ((n * m / δ) ^ C)
        (SIVP n (C * n ^ (5 / 4 : ℝ) * √ℓ * α ^ (-1 / 2 : ℝ))) n
```

## A5.3.15. `QL.P03.Corollary_18_10`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L519).

**Lean proof:** [`QL.P03.corollary_18_10`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03.lean#L325).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Corollary_18_10 : Prop := ∃ C₀ ≥ (1 : ℕ),
  let solves {𝒢 : GateSet} (V : QuantumCircuit 𝒢.Gate) (k m q : ℕ) (β : ℝ) (α δ : ℚ) :=
    1 ≤ k ∧ 1 ≤ m ∧ 2 ≤ q ∧ 1 ≤ β ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 / (5 * β) ≤ α ∧ α ≤ 1 / (4 * β) ∧ V.WellFormed ∧
      ∃ _ : NeZero q, δ ≤ V.solver.success (SIS k m q β) (uniformLaw _)
  (∀ 𝒢 : GateSet, 𝒢.Standard → ∃ D : ℕ → ℕ → ℕ → ℚ → QuantumCircuit 𝒢.Gate → QuantumCircuit 𝒢.Gate,
    FP (fun z : ℕ × ℕ × ℕ × ℚ × QuantumCircuit 𝒢.Gate => (z.1, unary z.2.1, z.2.2))
      (fun z => D z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∧
    ∀ k m q β α δ V, solves V k m q β α δ →
      AttacksLWE (D k m q α V) false k m q (Nat.clog 2 ⌈25 * m / α⌉₊) α (δ / C₀) ∧ (D k m q α V).outputQubits = 1) ∧
  ∀ ξ ∈ Set.Ico (1 : ℝ) 2, ∃ C ≥ (1 : ℕ), ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ (R : PolyOracleProgram) (e : ℕ),
    ∀ (k m l n : ℕ) (β : ℝ) (α δ : ℚ) (V : QuantumCircuit 𝒢.Gate),
      let Q := C * n ^ (5 / 2 : ℝ) * √(log (n * m / (δ / C₀ : ℚ)) * log n)
      solves V k m (2 ^ l) β α δ → 2 ≤ n → Q ≤ α * (2 ^ l : ℕ) → n ≤ ξ * (k * l / logb 2 (Q / α) - C * √n) →
        SolvesByCalls R e (n + m + ⌈1 / δ⌉₊) (k, m, 2 ^ l, α, δ) V ((n * m / δ) ^ C)
          (SIVP n (C * n ^ (5 / 4 : ℝ) * √(log (n * m / δ) * β))) n
```

## A5.3.16. `QL.P03.Corollary_19_4`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L539).

**Lean proof:** [`QL.P03.corollary_19_4`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03Ranks.lean#L69).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Corollary_19_4 : Prop := ∃ C > (0 : ℝ), ∃ P : PolyOracleProgram,
  ∀ (k q p : ℕ) [NeZero q] (α : ℝ), let ℓα := logb 2 (1 / α); let N := ⌈criticalRank k q α⌉₊
  1 ≤ k → 2 ≤ q → 0 < α → α < 1 → C ≤ N → logb 2 (N * log N) + C ≤ ℓα → ℓα ≤ logb 2 q → logb 2 q ≤ 2 ^ N →
  ℓα ^ 2 ≤ 2 * k * logb 2 q → logb 2 (C * N / α) ≤ p →
  ∀ 𝒪 : RandomFunction _ _, 𝒪.Solves (SIVP N (α ^ (-1 / 2 : ℝ) / (C * √(N * log N)))) (2 / 3) →
    ∃ W : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) N k) fun _ => Fin k → ZMod q,
      (∀ x, P.Runs 0 x 𝒪.spec HasIndependentColumns 3 (· = W x)) ∧ 1 / 2 ≤ W.finds (uniformLaw _) (lweTorusAt N q p α)
```

## A5.3.17. `QL.P03.Proposition_20_4`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L550).

**Lean proof:** [`QL.P03.proposition_20_4`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03Ranks.lean#L138).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Proposition_20_4 : Prop := ∀ K ≥ (1 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∃ (R : PolyOracleProgram) (e : ℕ), ∀ (N n f₀ : ℕ) (f : ℝ) (V : QuantumCircuit 𝒢.Gate),
    C ≤ N → C * logb 2 N ≤ f → N / K ≤ n → n ≤ K * N → f ≤ f₀ → f₀ ≤ f + 2 →
    IsSolverUpToLength V (SIVP N (2 ^ f)) (N ^ C) → ∀ r, 1 ≤ r → r ≤ n →
      SolvesByCalls R e N (N, n, f₀) V (N ^ C) (SIVP r (2 ^ ((1 + ε) * (n / N) * f))) r
```

## A5.3.18. `QL.P03.Theorem_21_2`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L559).

**Lean proof:** [`QL.P03.theorem_21_2`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03Linear.lean#L33).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Theorem_21_2 : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard →
  ∀ ε c : ℝ, 0 < ε → ε < 1 → 1 ≤ c → ImprovesSIVP 𝒢 ε c → QuasiPolynomialTime
```

## A5.3.19. `QL.P03.Corollary_21_3`

**Statement URL:** [PaperDefs/P03.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean#L568).

**Lean proof:** [`QL.P03.corollary_21_3`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P03Linear.lean#L81).

**Complete formal statement** (namespace `QL.P03`):

```lean
def Corollary_21_3 : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∀ (K c θ : ℝ) (n₀ : ℕ) (R : ℕ × ℕ → ℕ → Prop),
  let dom (i : ℕ × ℕ) := n₀ ≤ i.1 ∧ c * logb 2 i.1 ≤ i.2 ∧ i.2 ≤ K * i.1
  let svp (i : ℕ × ℕ) := SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)
  let sivp (i : ℕ × ℕ) := SIVP i.1 (i.1 ^ c * (2 ^ i.2) ^ θ)
  let gap (r : ℕ) (γ : ℝ) : Search (RatMatrix r r × ℚ) fun _ => Bool :=
    ⟨fun x => HasIndependentColumns x.1 ∧ 0 < x.2, (GapSVP r γ).IsSolution⟩
  1 ≤ K → 1 ≤ c → 0 ≤ θ → (∀ i r, dom i → R i r → 1 ≤ r ∧ r ≤ K * i.1 + c) →
  (θ * K < 2 ∧ (IsLinearInGates 𝒢 dom svp (fun i => .all (R i) (SIVP · (2 ^ i.2))) ∨
      IsLinearInGates 𝒢 dom svp fun i => .all (R i) (gap · (2 ^ i.2))) ∨
    2 * θ * K < 1 ∧ IsLinearInGates 𝒢 dom sivp fun i => .all (R i) (SVP · (2 ^ i.2))) →
  (∃ ε c', 0 < ε ∧ ε < 1 ∧ 1 ≤ c' ∧ ImprovesSIVP 𝒢 ε c') ∧ QuasiPolynomialTime
```
