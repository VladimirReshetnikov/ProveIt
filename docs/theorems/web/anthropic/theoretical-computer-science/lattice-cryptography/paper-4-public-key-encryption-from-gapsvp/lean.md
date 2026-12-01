# A5.4. Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE in dimension kn with exponential modulus: Lean

[Web catalog](../../../../README.md) › [Anthropic](../../../README.md) › [Theoretical computer science](../../README.md) › [A5](../README.md) › [A5.4](README.md)

Natural-language statements: [`statements.md`](statements.md). Definitions used in the formal statements: [`lean-notation.md`](../lean-notation.md).

## A5.4.1. `QL.P04.Theorem_1_2`

**Statement URL:** [PaperDefs/P04.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P04.lean#L212).

**Lean proof:** [`QL.P04.theorem_1_2`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P04.lean#L154).

**Complete formal statement** (namespace `QL.P04`):

```lean
def Theorem_1_2 : Prop := ∀ c ≥ (1 : ℝ), ∃ (algorithm : PolyOracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let T₀ := log x.n + √(x.k * log (log x.n))
  x.Decides algorithm (x.n * Nat.clog 2 x.n ^ x.k) (fun L d => successiveMinimum L 1 ≤ d)
    fun L d => C * √x.n * x.factor T₀ * d < successiveMinimum L 1
```

## A5.4.2. `QL.P04.Theorem_1_3`

**Statement URL:** [PaperDefs/P04.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P04.lean#L219).

**Lean proof:** [`QL.P04.theorem_1_3`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P04.lean#L158).

**Complete formal statement** (namespace `QL.P04`):

```lean
def Theorem_1_3 : Prop := ∀ c ≥ (1 : ℝ), ∃ (algorithm : PolyOracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let T₀ := log x.n + √(x.k * log x.n)
  x.Decides algorithm (x.n ^ x.k) (fun L d => minNormalizedDet L ≤ d)
    fun L d => C * x.factor T₀ * d < minNormalizedDet L
```

## A5.4.3. `QL.P04.Corollary_1_4a`

**Statement URL:** [PaperDefs/P04.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P04.lean#L227).

**Lean proof:** [`QL.P04.corollary_1_4a`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P04.lean#L302).

**Complete formal statement** (namespace `QL.P04`):

```lean
def Corollary_1_4a : Prop := ∀ c ≥ (1 : ℝ), ∀ k ≥ (1 : ℕ),
  EncryptionFromGapSVP c (fun _ => k) fun n => n ^ (1 + 1 / k : ℝ) * log n ^ (1 + 2 / k : ℝ)
```

## A5.4.4. `QL.P04.Corollary_1_4b`

**Statement URL:** [PaperDefs/P04.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P04.lean#L232).

**Lean proof:** [`QL.P04.corollary_1_4b`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P04.lean#L310).

**Complete formal statement** (namespace `QL.P04`):

```lean
def Corollary_1_4b : Prop := ∀ c ≥ (1 : ℝ), ∀ c₀ ≥ (1 : ℕ),
  ((fun n => (largestExponent c₀ n : ℝ)) =Θ[atTop] fun n : ℕ => log n / log (log n)) ∧
    EncryptionFromGapSVP c (largestExponent c₀) fun n => n * log n ^ (3 / 2 + 1 / c₀ : ℝ)
```

## A5.4.5. `QL.P04.Corollary_8_3`

**Statement URL:** [PaperDefs/P04.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P04.lean#L239).

**Lean proof:** [`QL.P04.corollary_8_3`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P04.lean#L326).

**Complete formal statement** (namespace `QL.P04`):

```lean
def Corollary_8_3 : Prop := ∀ c > (0 : ℝ), ∀ c' ≥ (0 : ℝ), ∀ c₀ ≥ (1 : ℕ), ∃ C : ℕ,
  HardInDimension c c' (fun n => (largestExponent c₀ n * n + 3) * n) fun n => C * n * log n ^ (3 / 2 + (1 + c) / c₀ : ℝ)
```

## A5.4.6. `QL.P04.Abstract_polynomialModuli`

**Statement URL:** [PaperDefs/P04.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P04.lean#L245).

**Lean proof:** [`QL.P04.abstract_polynomialModuli`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P04.lean#L334).

**Complete formal statement** (namespace `QL.P04`):

```lean
def Abstract_polynomialModuli : Prop := ∀ (c δ : ℝ) (c₀ : ℕ), 0 < c → 0 < δ → (1 + c) / δ < c₀ →
  let dimension (n : ℕ) := (largestExponent c₀ n * n + 3) * n
  ((fun n => (dimension n : ℝ)) =Θ[atTop] fun n : ℕ => n ^ 2 * (log n / log (log n))) ∧
    ∀ c' ≥ (0 : ℝ), HardInDimension c c' dimension fun n => n * log n ^ (3 / 2 + δ : ℝ)
```

## A5.4.7. `QL.P04.Statement_secondReduction`

**Statement URL:** [PaperDefs/P04.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P04.lean#L254).

**Lean proof:** [`QL.P04.statement_secondReduction`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P04.lean#L178).

**Complete formal statement** (namespace `QL.P04`):

```lean
def Statement_secondReduction : Prop := ∀ c ≥ (1 : ℝ), ∃ (algorithm : PolyOracleProgram) (C : ℕ), ∀ x : Parameters,
  x.Bounded c →
  let T₀ := log x.n + √(x.k * log (log x.n))
  x.Decides algorithm (x.n * Nat.clog 2 x.n ^ x.k) (fun L d => successiveMinimum L 1 ≤ d)
    fun L d => C * x.factor T₀ * d < minNormalizedDet L
```

## A5.4.8. `QL.P04.Corollary_8_4`

**Statement URL:** [PaperDefs/P04.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P04.lean#L262).

**Lean proof:** [`QL.P04.corollary_8_4`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/proof/QL/Papers/P04.lean#L264).

**Complete formal statement** (namespace `QL.P04`):

```lean
def Corollary_8_4 : Prop := ∀ c ≥ (1 : ℝ), ∃ (algorithm : PolyOracleProgram) (C : ℕ), ∀ x : Parameters, x.Bounded c →
  let γ := C * x.factor (log x.n + √(x.k * log x.n))
  ∀ ε, 0 < ε → ε ≤ 1 / 2 → x.Decides algorithm (x.n ^ x.k) (fun L s => smoothingParameter ε L ≤ s)
    fun L s => 2 * γ * (10 * (log x.n + 2) + √(log (1 / ε))) * s < smoothingParameter ε L
```
