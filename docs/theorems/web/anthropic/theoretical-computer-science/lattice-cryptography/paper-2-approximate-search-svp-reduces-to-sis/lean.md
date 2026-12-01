# A5.2. Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP: Lean

[Web catalog](../../../../README.md) › [Anthropic](../../../README.md) › [Theoretical computer science](../../README.md) › [A5](../README.md) › [A5.2](README.md)

Natural-language statements: [`statements.md`](statements.md). Definitions used in the formal statements: [`lean-notation.md`](../lean-notation.md).

## A5.2.1. `QL.P02.Theorem_A`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L289).

**Lean proof:** [`QL.P02.theorem_A`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02.lean#L61).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Theorem_A : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ (n m q βsq : ℕ) [NeZero q] (δ : ℚ),
  2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ βsq → 0 < δ → δ ≤ 1 → C * √βsq * √(n * logb 2 n) ≤ q →
  let numbers := (n, m, q, βsq, δ)
  let u := m + ⌈1 / δ⌉₊
  let A := AllSublattices n (C * √βsq * √(n * logb 2 (n * m / δ))) (C * √βsq * √n) ((δ / (n * m)) ^ C)
  let A' := CVP (n - 1) (C * √βsq * √(n * logb 2 (n * m * √βsq / δ)))
  (∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (SIS n m q √βsq) (uniformLaw _) →
    SolvesWith P₁ u numbers 𝒪 A (1 - 2⁻¹ ^ n) ∧ SolvesWith P₂ (u + ⌈√βsq⌉₊) numbers 𝒪 A' (1 - 2⁻¹ ^ n)) ∧
  (∀ B, A.IsInstance B → P₁.Halts u (numbers, B)) ∧ ∀ x, A'.IsInstance x → P₂.Halts (u + ⌈√βsq⌉₊) (numbers, x)
```

## A5.2.2. `QL.P02.Abstract_SIS`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L301).

**Lean proof:** [`QL.P02.abstract_SIS`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02.lean#L72).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Abstract_SIS : Prop := ∃ (C : ℕ) (P₁ P₂ P₃ : PolyOracleProgram), ∀ (n m q βsq : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ βsq → 0 < δ → δ ≤ 1 → C * √βsq * √(n * logb 2 n) ≤ q →
  δ ≤ RandomFunction.success 𝒪 (SIS n m q √βsq) (uniformLaw _) →
    let γ := C * √βsq * √(n * logb 2 (n * m / δ))
    SolvesWith P₁ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SVP n γ) (1 - 2⁻¹ ^ n) ∧
    SolvesWith P₂ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SMP n γ) (1 - 2⁻¹ ^ n) ∧
    SolvesWith P₂ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SIVP n γ) (1 - 2⁻¹ ^ n) ∧
    SolvesWith P₃ (m + ⌈1 / δ⌉₊) (n, m, q, βsq, δ) 𝒪 (SAP n γ) (1 - 2⁻¹ ^ n)
```

## A5.2.3. `QL.P02.Theorem_B`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L313).

**Lean proof:** [`QL.P02.theorem_B`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartTwo.lean#L96).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Theorem_B : Prop := ∃ (C : ℕ) (P₁ P₂ P₂' P₃ : PolyOracleProgram), ∀ n ≥ 2, ∀ g γ δ : ℚ,
  0 < g → 1 ≤ γ → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  ((∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) (randomLattice n) →
      SolvesWith P₁ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n) ⌊C * n ^ 2 / δ⌋₊) ∧
    ∀ B : RatMatrix n n, HasIndependentColumns B → P₁.IgnoresAnswers ⌈δ⁻¹⌉₊ ((g, δ), B)) ∧
  (P₂.Reduces 0 γ (MinimaFiltration n (C * √n ^ 3 * √(logb 2 n) * γ ^ 2)) (SIVP n γ) (1 - 2⁻¹ ^ n) ∧
    P₂'.Reduces 0 γ (SVP n (C * √n ^ 3 * √(logb 2 n) * γ ^ 2)) (SIVP n γ) (1 - 2⁻¹ ^ n)) ∧
  ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n) →
    SolvesWith P₃ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (MinimaFiltration n (C * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2)) (1 - 2⁻¹ ^ n)
```

## A5.2.4. `QL.P02.Abstract_random_lattices`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L325).

**Lean proof:** [`QL.P02.abstract_random_lattices`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartTwo.lean#L116).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Abstract_random_lattices : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ n ≥ 2, ∀ g δ : ℚ,
  0 < g → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 → ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n) →
    SolvesWith P₁ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n) ∧
    SolvesWith P₂ ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SVP n (C * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2)) (1 - 2⁻¹ ^ n)
```

## A5.2.5. `QL.P02.Theorem_C`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L351).

**Lean proof:** [`QL.P02.theorem_C`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartThree.lean#L137).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Theorem_C : Prop := ∃ C, TheoremCWith C
```

## A5.2.6. `QL.P02.Abstract_LWE`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L355).

**Lean proof:** [`QL.P02.abstract_LWE`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartThree.lean#L182).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Abstract_LWE : Prop := ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : PolyOracleProgram,
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (solver) (D : QuantumCircuit 𝒢.Gate) (σ),
    AdmissibleNumbers n k m q α δ → D.WellFormed → AttacksLWE solver k m q p α δ (D.lawWithState σ) →
    SolvesWithCircuit Q ⌈m / δ⌉₊ (solver, k, m, q, p, α, δ) D σ
      (SVP n (C * n * √(logb 2 (n * m * log (2 / α) / δ)) / α)) (1 - 2⁻¹ ^ n)
```

## A5.2.7. `QL.P02.Corollary_18_2`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L369).

**Lean proof:** [`QL.P02.corollary_18_2`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartThree.lean#L252).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Corollary_18_2 : Prop := ∃ C degree : ℕ,
  (∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : PolyOracleProgram, ∀ (n m : ℕ) (γ : ℚ) (D : QuantumCircuit 𝒢.Gate) (σ),
    GapNumbersAdmissible n m γ → D.WellFormed → SolvesGapSVP degree m γ (D.deciderWithState σ) →
    SolvesWithCircuit Q m (m, γ) D σ (MinimaFiltration n (C * n * √(m * logb 2 m) * γ)) (1 - 2⁻¹ ^ n)) ∧
  ∀ c : ℕ, ∃ M M' : ℕ, ∀ n ≥ 2, let m := M * n
    C * n * √(m * logb 2 m) ≤ M' * n ^ (3 / 2 : ℝ) * √(logb 2 n) ∧
      ∀ γ : ℚ, 1 ≤ γ → γ ≤ n ^ c → GapNumbersAdmissible n m γ
```

## A5.2.8. `QL.P02.Abstract_GapSVP`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L379).

**Lean proof:** [`QL.P02.abstract_GapSVP`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartThree.lean#L274).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Abstract_GapSVP : Prop := ∃ degree : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : PolyOracleProgram,
  ∀ c : ℕ, ∃ M M' : ℕ, ∀ n ≥ 2, let m := M * n
    ∀ (γ : ℚ) (D : QuantumCircuit 𝒢.Gate) (σ),
      1 ≤ γ → γ ≤ n ^ c → D.WellFormed → SolvesGapSVP degree m γ (D.deciderWithState σ) →
      SolvesWithCircuit Q m (m, γ) D σ (SVP n (M' * n ^ (3 / 2 : ℝ) * √(logb 2 n) * γ)) (1 - 2⁻¹ ^ n)
```

## A5.2.9. `QL.P02.Statement_minimaFiltrationSolves`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L391).

**Lean proof:** [`QL.P02.statement_minimaFiltrationSolves`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02.lean#L44).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Statement_minimaFiltrationSolves : Prop := ∀ (n : ℕ) (γ : ℝ) (B : RatMatrix n n) (v : Fin n → RatVector n),
  1 ≤ γ → HasIndependentColumns B → (MinimaFiltration n γ).IsSolution B v →
  (∀ σ : Equiv.Perm (Fin n), (Monotone fun i => ‖toSpace (v (σ i))‖) → (SMP n γ).IsSolution B (v ∘ σ) ∧
    (SIVP n γ).IsSolution B (v ∘ σ) ∧ ∀ i, i.1 = 0 → (SVP n γ).IsSolution B (v (σ i))) ∧
  ∀ S, (SAP n γ).IsInstance (B, S) → let W := Submodule.span ℝ (toSpace '' {u | u ∈ S})
    (∃ i, toSpace (v i) ∉ W) ∧ ∀ i, toSpace (v i) ∉ W →
      (∀ j, toSpace (v j) ∉ W → ‖toSpace (v i)‖ ≤ ‖toSpace (v j)‖) → (SAP n γ).IsSolution (B, S) (v i)
```

## A5.2.10. `QL.P02.Corollary_9_1ab`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L403).

**Lean proof:** [`QL.P02.corollary_9_1ab`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02.lean#L146).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Corollary_9_1ab : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ (n m q : ℕ) [NeZero q] (γ δ : ℚ),
  2 ≤ n → 1 ≤ m → 2 ≤ q → q.Coprime 3 → 4 * m * q ^ n ≤ 2 ^ (m - 1) → 1 ≤ γ → 0 < δ → δ ≤ 1 →
    (∀ A : Matrix (Fin n) (Fin m) (ZMod q), successiveMinimum (kernelLattice A) 1 < 2 * √m) ∧
    3 / 4 ≤ (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).prob {A | successiveMinimum (kernelLattice A) m < 3 * √m} ∧
    ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (ShortInKernel n m q γ) (uniformLaw _) →
      δ ≤ RandomFunction.success 𝒪 (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _) ∧
      (C * γ * √(m * n * logb 2 n) ≤ q → FindMinimaAndClosest P₁ P₂ (m + ⌈1 / δ⌉₊) (m + ⌈1 / δ⌉₊ + ⌈γ⌉₊)
        (n, m, q, γ, δ) 𝒪 n (C * γ * √(m * n * logb 2 (n * m * γ / δ))))
```

## A5.2.11. `QL.P02.Corollary_9_1c`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L428).

**Lean proof:** [`QL.P02.corollary_9_1c`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02.lean#L172).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Corollary_9_1c : Prop := ∃ C, SolverYieldsSIS C SVP ∧ SolverYieldsSIS C SIVP ∧ SolverYieldsSIS C SMP ∧
  SolverYieldsSIS C SAP ∧ SolverYieldsSIS C CVP
```

## A5.2.12. `QL.P02.Corollary_9_1_parameters`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L433).

**Lean proof:** [`QL.P02.corollary_9_1_parameters`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02.lean#L176).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Corollary_9_1_parameters : Prop :=
  ∀ C c : ℕ, ∃ K : ℕ, ∀ (n : ℕ) (γ δ : ℚ), 2 ≤ n → 1 ≤ γ → γ ≤ n ^ c → 0 < δ → δ ≤ 1 → 1 / δ ≤ n ^ c →
    ∃ m q : ℕ, 1 ≤ m ∧ 2 ≤ q ∧ q.Coprime 3 ∧ 4 * m * q ^ n ≤ 2 ^ (m - 1) ∧ C * γ * √(m * n * logb 2 n) ≤ q ∧
      m ≤ K * n * logb 2 n ∧ q ≤ n ^ K ∧ C * γ * √(m * n * logb 2 (n * m * γ / δ)) ≤ K * γ * n * logb 2 n
```

## A5.2.13. `QL.P02.Theorem_10_2`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L440).

**Lean proof:** [`QL.P02.theorem_10_2`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02.lean#L187).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Theorem_10_2 : Prop := ∃ (C : ℕ) (P : PolyOracleProgram), ∀ (a d m q βsq : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  let n := 2 ^ a * d
  2 ≤ n → 1 ≤ m → IsPrimePow q → 1 ≤ βsq → 0 < δ → δ ≤ 1 → C * √βsq * √(n * logb 2 n) ≤ q →
  δ ≤ RandomFunction.success 𝒪 (ModuleSIS (2 ^ a) d m q √βsq) (uniformLaw _) →
    let A := AllSublattices n (C * √βsq * √(n * logb 2 (n * m / δ))) (C * √βsq * √n) ((δ / (n * m)) ^ C)
    SolvesWith P (m + ⌈1 / δ⌉₊) (2 ^ a, d, m, q, βsq, δ) 𝒪
      ⟨fun B => HasIndependentColumns B ∧ IsModuleLattice (2 ^ a) B, A.IsSolution⟩
      (1 - 2⁻¹ ^ n)
```

## A5.2.14. `QL.P02.Theorem_11_1`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L450).

**Lean proof:** [`QL.P02.theorem_11_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02.lean#L199).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Theorem_11_1 : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ (n m q βsq βinf : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  2 ≤ n → 2 ≤ m → 2 ≤ q → 1 ≤ βinf → βinf ^ 2 ≤ βsq → βsq < q ^ 2 → 0 < δ → δ ≤ 1 →
  δ ≤ RandomFunction.success 𝒪 (SISIn n m q {z | √(∑ j, z j ^ 2 : ℤ) ≤ √βsq ∧ ∀ j, |z j| ≤ βinf}) (uniformLaw _) →
    let γ := C * √βsq * √(n * logb 2 (n * m * βinf / δ) / (1 - βsq / q ^ 2))
    FindMinimaAndClosest P₁ P₂ (m + βinf + ⌈1 / δ⌉₊) (m + βinf + ⌈1 / δ⌉₊) (n, m, q, βsq, βinf, δ) 𝒪 n γ
```

## A5.2.15. `QL.P02.Corollary_11_2`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L457).

**Lean proof:** [`QL.P02.corollary_11_2`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02.lean#L211).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Corollary_11_2 : Prop := ∃ (C : ℕ) (P₁ P₂ : PolyOracleProgram), ∀ (n m q : ℕ) [NeZero q] (δ : ℚ) (𝒪),
  2 ≤ n → 2 ≤ m → 2 ≤ q → m < q ^ 2 → 0 < δ → δ ≤ 1 → δ ≤ RandomFunction.success 𝒪 (Collision n m q) (uniformLaw _) →
    let γ := C * √(n * m * logb 2 (n * m / δ) / (1 - m / q ^ 2))
    FindMinimaAndClosest P₁ P₂ (m + ⌈1 / δ⌉₊) (m + ⌈1 / δ⌉₊) (n, m, q, δ) 𝒪 n γ
```

## A5.2.16. `QL.P02.Corollary_11_2_parameters`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L465).

**Lean proof:** [`QL.P02.corollary_11_2_parameters`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02.lean#L216).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Corollary_11_2_parameters : Prop := ∃ K : ℕ, ∀ c : ℕ, ∃ K' : ℕ, ∀ n ≥ 2, ∃ q m : ℕ,
  IsLeast {q : ℕ | 2 ≤ q ∧ 2 * ⌈2 * (n : ℕ) * logb 2 q⌉₊ ≤ q ^ 2} q ∧ m = ⌈2 * n * logb 2 q⌉₊ ∧
  √(n * logb 2 n) ≤ q ∧ q ≤ K * √(n * logb 2 n) ∧ 2 ≤ m ∧ m < q ^ 2 ∧ (Collision n m q).Total ∧
  ∀ δ : ℝ, 0 < δ → 1 / δ ≤ n ^ c → √(n * m * logb 2 (n * m / δ) / (1 - m / q ^ 2)) ≤ K' * (n * logb 2 n)
```

## A5.2.17. `QL.P02.Proposition_13_5`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L478).

**Lean proof:** [`QL.P02.proposition_13_5`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartTwo.lean#L258).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Proposition_13_5 : Prop := ∃ C, ∀ n ≥ C, (∃! μ : Measure (Haar.LatticeSpace n), Haar.IsHaarRandom μ) ∧
  ∀ μ, Haar.IsHaarRandom μ →
  let noise := (Haar.lebesgue n).withDensity fun T => .ofReal (gaussianDensity (2⁻¹ ^ (6 * n)) T)
  let determinant := (volume.restrict (Set.Ioi 0)).withDensity fun τ => .ofReal (tent τ / (τ * log 2))
  noise.real {T | 2⁻¹ ^ (5 * n) < ‖T - 1‖} ≤ exp (-3 ^ n) ∧
  ∃ point : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ × Haar.LatticeSpace n,
    (∀ Λ, Euclid.IsFullRankLattice Λ → MapsOnto 1 (point Λ) Λ) ∧
    let law := Measure.sum fun H => randomLattice n H • noise.map fun T =>
      point (columnLattice (T⁻¹ * (dilation n : ℝ)⁻¹ • H.map (↑)))
    ∀ B, MeasurableSet B → |law.real B - (determinant.prod μ).real B| ≤ 2⁻¹ ^ (4 * n)
```

## A5.2.18. `QL.P02.Corollary_16_4`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L490).

**Lean proof:** [`QL.P02.corollary_16_4`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartTwo.lean#L177).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Corollary_16_4 : Prop := ∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ γ δ : ℚ, 1 ≤ γ → 4 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (SIVP n γ) (randomLattice n) →
    SolvesWith P ⌈δ⁻¹⌉₊ (γ, δ) 𝒪 (SIVP n (C * n * γ)) (1 - 2⁻¹ ^ n)
```

## A5.2.19. `QL.P02.Corollary_16_6`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L496).

**Lean proof:** [`QL.P02.corollary_16_6`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartTwo.lean#L250).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Corollary_16_6 : Prop := ∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ g δ : ℚ, 0 < g → 8 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  ∀ 𝒪, (∀ ν, IsPerturbedHaar ν → δ ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) ν) →
    SolvesWith P ⌈δ⁻¹⌉₊ (g, δ) 𝒪 (SIVP n (C * √n * g)) (1 - 2⁻¹ ^ n) ⌊C * n ^ 2 / δ⌋₊
      fun Θ => HasIndependentColumns Θ ∧ bitSize Θ ≤ n ^ C
```

## A5.2.20. `QL.P02.Theorem_17_2`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L503).

**Lean proof:** [`QL.P02.theorem_17_2`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartTwo.lean#L190).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Theorem_17_2 : Prop :=
  ∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ g g' δ : ℚ, 0 < g → 0 < g' → 2 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
  ∀ 𝒪, δ ≤ RandomFunction.success 𝒪 (PrimalDualPair n g g') (randomLattice n) →
    SolvesWith P ⌈δ⁻¹⌉₊ (g, g', δ) 𝒪 ⟨HasIndependentColumns, fun B v =>
      (MinimaFiltration n (C * √(n * logb 2 (n / δ)) * g * g')).IsSolution B v ∧
        (SmoothingFiltration n ((δ / n) ^ C) (C * √n * g * g')).IsSolution B v⟩ (1 - 2⁻¹ ^ n)
```

## A5.2.21. `QL.P02.Corollary_17_5`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L513).

**Lean proof:** [`QL.P02.corollary_17_5`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartTwo.lean#L209).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Corollary_17_5 : Prop :=
  (∃ (C : ℕ) (P : PolyOracleProgram), ∀ n ≥ 2, ∀ γ : ℚ, 1 ≤ γ →
    P.Reduces 0 γ (CVP n (C * γ ^ 4 * √n ^ 7 * logb 2 n)) (SIVP (n + 1) γ) (2 / 3)) ∧
  ∃ e : ℕ, ∀ i j, ∃ d ≤ 1, ∃ P : PolyOracleProgram, ∀ n ≥ 2, ∀ γ : ℚ, 1 ≤ γ →
    P.Reduces 0 γ (latticeProblem n ((n * γ) ^ e) i) (latticeProblem (n + d) γ j) (2 / 3)
```

## A5.2.22. `QL.P02.Theorem_18_1`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L524).

**Lean proof:** [`QL.P02.theorem_18_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartThree.lean#L201).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Theorem_18_1 : Prop := ∃ C C' : ℕ, 1 ≤ C' ∧ TheoremCWith C ∧
  ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : PolyOracleProgram,
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (solver) (D : QuantumCircuit 𝒢.Gate) (σ),
    AdmissibleNumbers n k m q α δ → C' * log (n * m * log (2 / α) / δ) ≤ n →
    D.WellFormed → AttacksLWE solver k m q p α δ (D.lawWithState σ) →
    let A := BasisBetween n (smoothingError C n m α δ) (C' * √n / α)
    SolvesWithCircuit Q ⌈m / δ⌉₊ (solver, k, m, q, p, α, δ) D σ
      (O := fun _ => List (RatVector n) × List (RatVector n)) ⟨A.IsInstance, fun (B, s) (U, V) =>
        A.IsSolution (B, s) U ∧ V.length = U.length ∧ LinearIndependent ℝ (points V) ∧
          ∀ i, points V i ∈ spannedLattice (points U) ∧ ‖points V i‖ ≤ C' * n / α * s⟩
      (1 - 2⁻¹ ^ n)
```

## A5.2.23. `QL.P02.Proposition_23_1a`

**Statement URL:** [PaperDefs/P02.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean#L539).

**Lean proof:** [`QL.P02.proposition_23_1a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartThree.lean#L306).

**Complete formal statement** (namespace `QL.P02`):

```lean
def Proposition_23_1a : Prop := ∃ (C C' : ℕ) (P : PolyOracleProgram), 1 ≤ C' ∧ TheoremCWith C ∧
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (T), AdmissibleNumbers n k m q α δ → C' * log (n * m * log (2 / α) / δ) ≤ n →
    √2 ^ n ≤ q → δ ≤ Cryptography.testAdvantage T (lweTorus k m q p α) (uniformLaw _) →
    SolvesWith P (⌈m / δ⌉₊ + k + p) (k, m, q, p, α, δ) (fun x => (T x).map some)
      (BasisBetween n (smoothingError C n m α δ) (C' * √n / α)) (1 - 2⁻¹ ^ n)
```

## A5.2.24. `QL.StandardGatesExist`

**Statement URL:** [PaperDefs/Common/Circuits.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/Common/Circuits.lean#L165).

**Lean proof:** [`QL.standardGatesExist`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P02PartThree.lean#L382).

**Complete formal statement** (namespace `QL.GateSet`):

```lean
def _root_.QL.StandardGatesExist : Prop := ∃ 𝒢 : GateSet, 𝒢.Standard
```
