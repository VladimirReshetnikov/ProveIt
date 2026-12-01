<a id="lattices-definitions"></a>

# Formal notation reference for the lattice statements

The following source excerpts supply the custom definitions used in the 132 statements. Main statement bodies are omitted here because they appear individually above. These are notation and context excerpts, not additional entries in the main-theorem count or standalone compilable Lean modules. Imports still refer to the linked repository and Mathlib.

<details>
<summary>PaperDefs/Common/Circuits.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/Common/Circuits.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations
public import PaperDefs.Common.Programs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Gates, quantum circuits, circuits as oracles and solvers

Where no set of gates is named, the gates are those of the machine (`Crypto.Gate`). -/

@[expose] public section

/-! ## Sets of gates and unitary circuits -/

namespace QL

open Crypto Matrix

/-- `G` is a set of gates: each acts on a number of qubits, some of which it uses only as controls. -/
class Gates (G : Type) : Type where
  arity : G → ℕ
  control : ∀ g, Fin (arity g) → Bool

/-- The matrices of the gates; bit `j` of an index is the qubit `j` of the gate. -/
class Gates.Matrices (G : Type) [Gates G] : Type where
  mat : ∀ g : G, Matrix (BitVec (arity g)) (BitVec (arity g)) ℂ

/-- The gate `g` is the operator `U` on `k` qubits. -/
def Gates.HasMatrix {G : Type} [Gates G] [Gates.Matrices G] (g : G) {k : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) :
    Prop :=
  ∃ e : arity g = k, ∀ x y, Matrices.mat g x y = U (x.cast e) (y.cast e)

/-- A gate on distinct qubits among `w`. -/
structure Placed (w : ℕ) (G : Type := Gate) [Gates G] : Type where
  gate : G
  qubit : Fin (Gates.arity gate) → Fin w
  distinct : qubit.Injective

variable {w : ℕ} {G : Type} [Gates G]

/-- The gate and the list of its qubits. -/
instance [Enc G] : Enc (Placed w G) := ⟨fun g => enc (g.gate, List.ofFn g.qubit)⟩

/-- The qubits on which a gate acts otherwise than as on controls. -/
def Common.target (g : Placed w G) : Set (Fin w) := g.qubit '' {j | Gates.control g.gate j = false}

variable [Gates.Matrices G]

/-- The operator of a gate. -/
noncomputable abbrev Placed.operator (g : Placed w G) : Matrix (BitVec w) (BitVec w) ℂ :=
  onQubits (Gates.Matrices.mat g.gate) g.qubit

/-- The operator of a unitary circuit, the first gate first. -/
noncomputable def circuitOperator : List (Placed w G) → Matrix (BitVec w) (BitVec w) ℂ
  | [] => 1
  | g :: C => circuitOperator C * g.operator

end QL

/-! ## Finite sets of gates -/

namespace QL

open Crypto Matrix

/-- A finite set of gates. -/
structure GateSet : Type where
  card : ℕ
  arity : Fin card → ℕ
  mat : ∀ g, Matrix (BitVec (arity g)) (BitVec (arity g)) ℂ
  unitary : ∀ g, mat g ∈ unitaryGroup _ ℂ

namespace GateSet

variable (𝒢 : GateSet)

/-- The gates. -/
def Gate : Type := Fin 𝒢.card

/-- A gate is written as its number. -/
instance : Enc 𝒢.Gate := inferInstanceAs (Enc (Fin 𝒢.card))

open Classical in
/-- A qubit is a control of a gate if the gate does not change its content. -/
noncomputable instance : Gates 𝒢.Gate :=
  ⟨𝒢.arity, fun g j => decide (∀ x y, 𝒢.mat g x y ≠ 0 → x[j] = y[j])⟩

/-- The matrices of the gates. -/
instance : Gates.Matrices 𝒢.Gate := ⟨𝒢.mat⟩

/-- The operator `U` on `k` qubits is a gate of the set. -/
def Has {k : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) : Prop := ∃ g : 𝒢.Gate, Gates.HasMatrix g U

/-- On `l` qubits every unitary operator is, up to a global phase, a limit of products of gates. -/
def UniversalOn (l : ℕ) : Prop := ∀ U ∈ unitaryGroup (BitVec l) ℂ, ∀ ε > (0 : ℝ),
  ∃ (C : List (Placed l 𝒢.Gate)) (z : ℂ), ‖z‖ = 1 ∧ ∀ x y, ‖U x y - z * circuitOperator C x y‖ ≤ ε

end GateSet

end QL

/-! ### Elementary sets (paper 1, Definition A.8) -/

namespace QL.GateSet

open Crypto Matrix

variable (𝒢 : GateSet)

/-- The controlled Hadamard gate; qubit 0 is the control. -/
noncomputable def controlledHadamard : Matrix (BitVec 2) (BitVec 2) ℂ := .of fun x y =>
  if x[0] ∧ y[0] then Crypto.Gate.h.mat (x.extractLsb' 1 1) (y.extractLsb' 1 1) else if x = y then 1 else 0

/-- The gate `diag(1, 1, 1, e^(2πi/16))`. -/
noncomputable def phase16 : Matrix (BitVec 2) (BitVec 2) ℂ :=
  diagonal fun x => if x = 3 then Complex.exp (2 * Real.pi * Complex.I / 16) else 1

/-- The entries are algebraic; the set contains the inverse of each of its gates, the NOT, Hadamard,
controlled-NOT and Toffoli gates and the two gates above; it is universal on every number of qubits. -/
structure Elementary : Prop where
  algebraic : ∀ g x y, IsAlgebraic ℚ (𝒢.mat g x y)
  inverse : ∀ g, 𝒢.Has (𝒢.mat g)ᴴ
  basic : ∀ g ∈ [Crypto.Gate.x, .h, .cnot, .ccx], 𝒢.Has g.mat
  controlledHadamard : 𝒢.Has controlledHadamard
  phase16 : 𝒢.Has phase16
  universal : ∀ n ≥ 1, 𝒢.UniversalOn n

end QL.GateSet

/-! ### Standard sets: universal, with computable entries (papers 2 and 3) -/

namespace QL.GateSet

open Crypto Matrix

variable (𝒢 : GateSet)

/-- The set is universal on some number of qubits, at least two. -/
def Universal : Prop := ∃ l ≥ 2, 𝒢.UniversalOn l

/-- A program computes the entries of the gates with error at most `2^(-j)` in time polynomial in `j`. -/
def Computed : Prop := ∃ f : (Σ g : Fin 𝒢.card, BitVec (𝒢.arity g) × BitVec (𝒢.arity g)) × ℕ → ℚ × ℚ,
  FP (fun i => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, unary i.2)) f ∧
    ∀ g x y j, ‖𝒢.mat g x y - ⟨(f (⟨g, x, y⟩, j)).1, (f (⟨g, x, y⟩, j)).2⟩‖ ≤ 2⁻¹ ^ j

/-- The set is universal, has computable entries, and contains the Hadamard, NOT, controlled-NOT and Toffoli gates and
the inverse of each of its gates. -/
structure Standard : Prop where
  basic : ∀ g ∈ [Crypto.Gate.h, .x, .cnot, .ccx], 𝒢.Has g.mat
  inverse : ∀ g, 𝒢.Has (𝒢.mat g)ᴴ
  universal : 𝒢.Universal
  computed : 𝒢.Computed

/-- There is a standard set of gates. -/
-- Main statement QL.StandardGatesExist is cataloged above.

end QL.GateSet

/-! ## The preparation of a state `∑ p(y)^(1/2) |y⟩` on integer vectors (paper 1, Convention A.9) -/

namespace QL

open Crypto Matrix

/-- The vector that `y` spells: entry `j` is block `j` of `64 κ` bits, in two's complement. -/
def registerValue {κ m : ℕ} (y : BitVec (wordBits * κ * m)) (j : Fin m) : ℤ := (blocks y j).toInt

variable {G : Type} [Gates G] [Gates.Matrices G]

/-- `C` maps `|0⟩` to within `ε` of `∑ p(y)^(1/2) |y⟩ ⊗ |0⟩`, `y ∈ ℤ^m`. The low qubits hold `y`, `κ` words an entry;
the `y` that do not fit count in the distance. No global phase is allowed, though the convention would allow one. -/
def Prepares {a κ m : ℕ} (C : List (Placed (a + wordBits * κ * m) G)) (p : (Fin m → ℤ) → ℝ) (ε : ℝ) : Prop :=
  √(∑ x : BitVec a, ∑ y : BitVec (wordBits * κ * m),
    ‖circuitOperator C (x ++ y) 0 - (if x = 0 then √(p (registerValue y)) else 0 : ℝ)‖ ^ 2 +
    ∑' y : {y : Fin m → ℤ // y ∉ Set.range (registerValue (κ := κ))}, p y) ≤ ε

end QL

/-! ## Circuits with measurements, on density operators

Inside a circuit a measurement forgets its result; `read` keeps one result, and the trace of the state that follows is
the probability of the results so far. -/

namespace QL.Density

open Crypto
open scoped ComplexOrder

variable {w a : ℕ} {G : Type} [Gates G]

/-- A gate, the inverse of a gate (for sets of gates that lack inverses), or the measurement of a qubit. -/
inductive Step (w : ℕ) (G : Type := Gate) [Gates G] : Type
  | gate (g : Placed w G)
  | inverse (g : Placed w G)
  | measure (i : Fin w)

/-- A circuit on `w` qubits; its size is its length. -/
abbrev StepList (w : ℕ) (G : Type := Gate) [Gates G] : Type := List (Step w G)

/-- What a step does to the state. -/
noncomputable def Step.act [Gates.Matrices G] : Step w G → QState w → QState w
  | .gate g, σ => QState.conj g.operator σ
  | .inverse g, σ => QState.conj g.operator.conjTranspose σ
  | .measure i, σ => σ.measured i false + σ.measured i true

/-- What a circuit does to the state, the first step first. -/
noncomputable def StepList.act [Gates.Matrices G] (C : StepList w G) (σ : QState w) : QState w :=
  C.foldl (fun σ s => s.act σ) σ

/-- The state after the qubits `l` have been measured with the results `x`. -/
def read (l : List (Fin w)) (x : Fin l.length → Bool) (σ : QState w) : QState w :=
  (List.finRange l.length).foldl (fun σ j => σ.measured l[j] (x j)) σ

/-- The law of the results when the qubits `l` are measured in the state `σ`, divided by its trace (which is one at the
end of a circuit of unitary gates that starts in a state). -/
noncomputable def results (l : List (Fin w)) (σ : QState w) : PMF (Fin l.length → Bool) :=
  .weighted fun x => .ofReal (read l x σ).trace.re

/-- A density operator: positive semidefinite, of trace one. -/
abbrev _root_.QL.IsDensity {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A state of `a` qubits. -/
def IsState (σ : QState a) : Prop := IsDensity σ

/-- `k` copies of a state. -/
noncomputable def copies (σ : QState a) (k : ℕ) : QState (a * k) :=
  Matrix.of fun x y => ∏ j, σ (blocks x j) (blocks y j)

variable [Enc G]

/-- A step as it is written: its kind (`0` gate, `1` inverse, `2` measurement), the gate, the qubits. -/
def Step.view : Step w G → ℕ × BinaryTree × List ℕ
  | .gate g => (0, enc g.gate, List.ofFn fun j => (g.qubit j).1)
  | .inverse g => (1, enc g.gate, List.ofFn fun j => (g.qubit j).1)
  | .measure i => (2, enc 0, [i.1])

/-- A step is written as its view. -/
instance : Enc (Step w G) := ⟨fun s => enc s.view⟩

end QL.Density

/-! ## Circuits on fresh qubits and copies of a state, as queries to an oracle (paper 2, Section 19.1) -/

namespace QL

open Crypto

namespace Density

variable {a : ℕ} {G : Type} [Gates G]

/-- A circuit on copies of a state of `a` qubits and on qubits in the state `0`; the qubits `out` are measured. -/
structure Routine (a : ℕ) (G : Type) [Gates G] : Type where
  (copyCount zeroQubits : ℕ)
  circuit : StepList (a * copyCount + zeroQubits) G
  out : List (Fin (a * copyCount + zeroQubits))

/-- The law of the measured bits when the circuit is applied to copies of `σ`. -/
noncomputable def Routine.law [Gates.Matrices G] (R : Routine a G) (σ : QState a) : PMF (List Bool) :=
  (results R.out (R.circuit.act ((copies σ R.copyCount).extend R.zeroQubits))).map List.ofFn

variable [Enc G]

/-- The numbers of copies and of further qubits are written in unary. -/
instance : Enc (Routine a G) :=
  ⟨fun R => enc (unary R.copyCount, unary R.zeroQubits, R.circuit, R.out.map (·.1))⟩

end Density

/-- The oracle that applies a circuit over `G` to fresh copies of `σ` and returns the measured bits. -/
noncomputable def Density.laboratory {a : ℕ} (σ : QState a) (G : Type) [Gates G] [Gates.Matrices G] :
    Common.RandomFunction (Density.Routine a G) fun _ => List Bool := fun R => (R.law σ).map some

end QL

/-! ## Quantum circuits as objects: gates and measurements of single qubits -/

namespace QL.Common

open Crypto Matrix

variable {G : Type} [Gates G]

/-- A circuit: the input register comes first, then the output register, then the other qubits; a step is a gate or the
measurement of a qubit. The output register starts in `|0⟩` and is measured at the end, if it has not been measured
before. -/
structure QuantumCircuit (G : Type := Gate) [Gates G] : Type where
  (inputQubits outputQubits otherQubits : ℕ)
  steps : List (Placed (inputQubits + outputQubits + otherQubits) G ⊕ Fin (inputQubits + outputQubits + otherQubits))

namespace QuantumCircuit

variable (C : QuantumCircuit G)

/-- The numbers of qubits are written in unary, as lists of that length. -/
instance [Enc G] : Enc (QuantumCircuit G) :=
  ⟨fun C => enc (unary C.inputQubits, unary C.outputQubits,
    unary C.otherQubits, C.steps)⟩

/-- The number of qubits, gates and measurements. The measurement at the end of output qubits that no step measures is
not counted; it adds at most `outputQubits`. -/
def size : ℕ := C.inputQubits + C.outputQubits + C.otherQubits + C.steps.length

/-- Well formed: gates use the input register, and every qubit that has been measured, only as a control. -/
structure WellFormed : Prop where
  input : ∀ g, .inl g ∈ C.steps → ∀ q ∈ target g, C.inputQubits ≤ q
  measured : C.steps.Pairwise fun s s' => ∀ q g, s = .inr q → s' = .inl g → q ∉ target g

/-- The circuit without its measurements. -/
def gates : List (Placed (C.inputQubits + C.outputQubits + C.otherQubits) G) := C.steps.filterMap Sum.getLeft?

/-- There is no measurement. -/
def Unitary : Prop := ∀ s ∈ C.steps, s.isLeft

/-- The basis state with these contents of the input register, the output register and the other qubits. -/
def join (x y : List Bool) (h : BitVec C.otherQubits) : BitVec (C.inputQubits + C.outputQubits + C.otherQubits) :=
  .ofFnLE fun i =>
  if i < C.inputQubits then x.getD i false else if i < C.inputQubits + C.outputQubits then
    y.getD (i - C.inputQubits) false else h.getLsbD (i - (C.inputQubits + C.outputQubits))

/-- The law with the probabilities `p`. The second case, where they do not add up to one, does not occur for well-formed
circuits over unitary gates. -/
noncomputable def lawWith {o : ℕ} (p : (Fin o → Bool) → ℝ) : PMF (Fin o → Bool) :=
  if h : ∑ y, ENNReal.ofReal (p y) = 1 then .ofFintype _ h else .pure fun _ => false

end QuantumCircuit

end QL.Common

/-! ### The same circuit with input and output registers of other lengths; its qubits are renumbered -/

namespace QL

/-- The gate on other qubits. -/
def Placed.move {G : Type} [Gates G] {n m : ℕ} (p : Placed n G) {e : Fin n → Fin m} (he : e.Injective) :
    Placed m G :=
  ⟨p.gate, e ∘ p.qubit, he.comp p.distinct⟩

namespace Common.QuantumCircuit

variable {G : Type} [Gates G]

/-- The new number of a qubit: qubits that are cut off the registers are moved behind the new registers. -/
def moved (a o a' o' q : ℕ) : ℕ :=
  if q < a ∧ q < a' then q else if a ≤ q ∧ q < a + o ∧ q < a + o' then a' + (q - a) else a' + o' + q

@[inherit_doc moved] def move (C : QuantumCircuit G) (a' o' : ℕ)
    (q : Fin (C.inputQubits + C.outputQubits + C.otherQubits)) :
    Fin (a' + o' + (C.inputQubits + C.outputQubits + C.otherQubits)) :=
  ⟨moved C.inputQubits C.outputQubits a' o' q, by unfold moved; split_ifs <;> omega⟩

variable {C : QuantumCircuit G} {a' o' : ℕ}

theorem move_injective : (C.move a' o').Injective := fun p q e => by
  simp only [move, moved, Fin.ext_iff] at e ⊢
  split_ifs at e <;> omega

/-- The circuit with `a'` input and `o'` output qubits. The qubits that are cut off the registers become further qubits;
new qubits of the registers are idle. -/
@[reducible] def resize (C : QuantumCircuit G) (a' o' : ℕ) : QuantumCircuit G :=
  ⟨a', o', C.inputQubits + C.outputQubits + C.otherQubits, C.steps.map (Sum.map (·.move move_injective) (C.move a' o'))⟩

end Common.QuantumCircuit

end QL

/-! ## Runs of a quantum circuit on state vectors

In a well-formed circuit a qubit that has been measured is used only as a control, so that the measurements could
stand at the end. -/

namespace QL.Common.QuantumCircuit

open Crypto Matrix

variable {G : Type} [Gates G] (C : QuantumCircuit G)

/-- The states after the steps, one for each sequence of outcomes, not normalized. -/
noncomputable def branches [Gates.Matrices G] {n : ℕ} : List (Placed n G ⊕ Fin n) → (BitVec n → ℂ) → List (BitVec n → ℂ)
  | [], ψ => [ψ]
  | .inl g :: l, ψ => branches l (g.operator *ᵥ ψ)
  | .inr q :: l, ψ => [false, true].flatMap fun b => branches l fun z => if z[q] = b then ψ z else 0

variable [Gates.Matrices G]

/-- The probability that a run on the input `x`, all other qubits starting in `|0⟩`, has the output `y`. -/
noncomputable def prob (x : Fin C.inputQubits → Bool) (y : Fin C.outputQubits → Bool) : ℝ :=
  ((branches C.steps (Pi.single (C.join (.ofFn x) [] 0) 1)).map fun ψ =>
    ∑ h, ∑ x' : Fin C.inputQubits → Bool, ‖ψ (C.join (.ofFn x') (.ofFn y) h)‖ ^ 2).sum

/-- The law of the output. -/
noncomputable def law (x : Fin C.inputQubits → Bool) : PMF (Fin C.outputQubits → Bool) := lawWith (C.prob x)

end QL.Common.QuantumCircuit

/-! ## The runs of a circuit as an oracle -/

namespace QL.Common.QuantumCircuit

/-- Runs with the law `μ` as an oracle: the query is written at the beginning of the input register, and `rd` reads the
answer from the output bits. There is none if the query does not fit. -/
noncomputable def asOracle {a o : ℕ} (μ : (Fin a → Bool) → PMF (Fin o → Bool)) {I : Type} {O : I → Type}
    [Enc I] (rd : ∀ x, List Bool → Option (O x)) : RandomFunction I O := fun x =>
  if (bitsOf x).length ≤ a then (μ fun k => (bitsOf x).getD k false).map fun y => rd x (.ofFn y) else .pure none

end QL.Common.QuantumCircuit

/-! ## Circuits with quantum advice, a mixed state (paper 2, Section 19.1) -/

namespace QL.Common.QuantumCircuit

open Crypto Matrix

variable {G : Type} [Gates G] (C : QuantumCircuit G)

/-- A state of the qubits outside the two registers. -/
def State : Type := {σ : QState C.otherQubits // Density.IsState σ}

variable [Gates.Matrices G]

/-- What the steps do to a density operator. -/
noncomputable def evolve {n : ℕ} (l : List (Placed n G ⊕ Fin n)) (ρ : QState n) : QState n :=
  Density.StepList.act (l.map (Sum.elim .gate .measure)) ρ

/-- The probability that a run on the input `x`, with the advice `σ`, has the output `y`. -/
noncomputable def probWithState (σ : C.State) (x : Fin C.inputQubits → Bool) (y : Fin C.outputQubits → Bool) : ℝ :=
  ∑ h, ∑ x' : Fin C.inputQubits → Bool,
    (evolve C.steps (∑ k, ∑ k', single (C.join (.ofFn x) [] k) (C.join (.ofFn x) [] k') (σ.1 k k'))
      (C.join (.ofFn x') (.ofFn y) h) (C.join (.ofFn x') (.ofFn y) h)).re

/-- The law of the output. -/
noncomputable def lawWithState (σ : C.State) (x : Fin C.inputQubits → Bool) : PMF (Fin C.outputQubits → Bool) :=
  lawWith (C.probWithState σ x)

/-- The circuit as a solver of a promise problem: the answer is the first output bit. -/
noncomputable def deciderWithState {I : Type} [Enc I] (σ : C.State) : RandomFunction I fun _ => Bool :=
  asOracle (C.lawWithState σ) fun _ => List.head?

end QL.Common.QuantumCircuit

/-! ## A quantum circuit as a solver -/

namespace QL.Common.QuantumCircuit

variable {G : Type} [Gates G] (C : QuantumCircuit G) [Gates.Matrices G]

/-- The circuit as an oracle: the answer is the object that the output bits spell after a leading one. -/
noncomputable def solver {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] : RandomFunction I O :=
  asOracle C.law fun _ => reading

end QL.Common.QuantumCircuit

/-! ## Circuits that solve search or decision LWE -/

namespace QL.Common

/-- A circuit whose output on the input `x` has the law `μ x` is a `δ`-solver (if `solver`) or a `δ`-distinguisher for
`LWE_(k,m,q,α)` that reads `p` binary digits of each sample. A solver writes the secret after a leading one; a
distinguisher accepts by its first output bit, and rejects if there is none or the samples do not fit. -/
def AttacksLWE (solver : Bool) (k m q p : ℕ) [NeZero q] (α δ : ℚ) {a o : ℕ} (μ : (Fin a → Bool) → PMF (Fin o → Bool)) :
    Prop :=
  if solver then δ ≤ (QuantumCircuit.asOracle μ fun _ => reading).finds (uniformLaw _)
    (lweTorusAt (k := k) m q p α)
  else δ ≤ Cryptography.testAdvantage (QuantumCircuit.asOracle μ fun _ => List.head?).test
    (lweTorus k m q p α) (uniformLaw _)

end QL.Common

/-! ## Templates: circuits that call a given circuit coherently -/

namespace QL.Common

open Crypto Matrix

variable {G G' : Type} [Gates G] [Gates G']

/-- A step of a circuit on `w` qubits and `r` registers, each for the qubits of a given circuit outside its input and
output. -/
inductive Template.Step (w r : ℕ) (G : Type := Gate) [Gates G] : Type
  | gate (g : Placed w G)
  /-- a coherent call: the given circuit without its measurements, or its inverse -/
  | call (inv : Bool) (ins outs : List (Fin w)) (k : Fin r)
  /-- `t` is flipped if the register is in the state `|0⟩` -/
  | zero (k : Fin r) (t : Fin w)
  /-- controlled exchange of two registers -/
  | swap (c : Fin w) (k k' : Fin r)

/-- A circuit that depends on a given circuit only through copies of it and of its inverse and through its number of
qubits. Each block of steps is repeated the given number of times. -/
structure Template (G : Type := Gate) [Gates G] : Type where
  (qubits registerCount : ℕ)
  blocks : List (ℕ × List (Template.Step qubits registerCount G))

namespace Template

/-- The first number tells the kind of the step. -/
instance instEncStep [Enc G] {w r : ℕ} : Enc (Step w r G) := ⟨fun
  | .gate g => enc (0, g)
  | .call b ins outs k => enc (1, b, ins, outs, k)
  | .zero k t => enc (2, k, t)
  | .swap c k k' => enc (3, c, k, k')⟩

/-- The numbers of qubits and registers are written in unary, as lists of that length. -/
instance [Enc G] : Enc (Template G) :=
  ⟨fun T => enc (unary T.qubits, unary T.registerCount, T.blocks)⟩

/-- A call is made on `a` input and `o` output qubits, all distinct; an exchange is of two different registers. -/
def Step.Formed {w r : ℕ} (a o : ℕ) : Step w r G → Prop
  | .call _ ins outs _ => ins.length = a ∧ outs.length = o ∧ (ins ++ outs).Nodup
  | .swap _ k k' => k ≠ k'
  | _ => True

variable (T : Template G')

/-- All steps. -/
def steps : List (Step T.qubits T.registerCount G') := T.blocks.flatMap fun b => (List.replicate b.1 b.2).flatten

/-- All steps are well formed. -/
def WellFormed (a o : ℕ) : Prop := ∀ s ∈ T.steps, s.Formed a o

/-- The number of coherent calls. -/
def calls : ℕ := T.steps.countP fun | .call .. => true | _ => false

/-- The number of qubits, registers, steps and measurements (one for each qubit outside the registers). A call, a test
and an exchange count as one step; written out they take a number of gates that is linear in the size of the given
circuit. -/
def size : ℕ := 2 * T.qubits + T.registerCount + T.steps.length

variable [Gates.Matrices G] [Gates.Matrices G']

/-- The operator of a step; it is unitary if the gates are and if `C` and the template are well formed. -/
noncomputable def Step.matrix {w r : ℕ} (C : QuantumCircuit G) : Step w r G' →
    Matrix (BitVec w × (Fin r → BitVec C.otherQubits)) (BitVec w × (Fin r → BitVec C.otherQubits)) ℂ
  | .gate g => .of fun p q => if p.2 = q.2 then g.operator p.1 q.1 else 0
  | .call inv ins outs k => .of fun p q =>
      if (∀ i ∉ outs, p.1[i] = q.1[i]) ∧ ∀ k' ≠ k, p.2 k' = q.2 k' then
        (bif inv then (circuitOperator C.gates)ᴴ else circuitOperator C.gates)
          (C.join (ins.map (p.1[·])) (outs.map (p.1[·])) (p.2 k))
          (C.join (ins.map (q.1[·])) (outs.map (q.1[·])) (q.2 k))
      else 0
  | .zero k t => .of fun p q => if p = (if q.2 k = 0 then q.1 ^^^ .twoPow w t else q.1, q.2) then 1 else 0
  | .swap c k k' => .of fun p q => if p = (q.1, if q.1[c] then q.2 ∘ Equiv.swap k k' else q.2) then 1 else 0

/-- The state after the steps, when all qubits and registers start in `|0⟩`. -/
noncomputable def final (C : QuantumCircuit G) : BitVec T.qubits × (Fin T.registerCount → BitVec C.otherQubits) → ℂ :=
  T.steps.foldl (fun ψ s => s.matrix C *ᵥ ψ) fun p => if p = (0, 0) then 1 else 0

/-- The probability of the outcome `y` when all qubits outside the registers are measured. -/
noncomputable def prob (C : QuantumCircuit G) (y : BitVec T.qubits) : ℝ := ∑ h, ‖T.final C (y, h)‖ ^ 2

end Template

variable [Gates.Matrices G]

/-- The oracle that runs templates over `G'` whose calls fit `C`, with copies of `C`, and returns their outcomes. -/
def QuantumCircuit.spec (C : QuantumCircuit G) (G' : Type := Gate) [Gates G'] [Gates.Matrices G'] :
    OracleClass (Template G') fun _ => List Bool := fun T =>
  {μ | T.WellFormed C.inputQubits C.outputQubits →
    ∀ y : BitVec T.qubits, μ (some (List.ofFn fun i : Fin T.qubits => y[i])) = .ofReal (T.prob C y)}

/-- The classical algorithm `P`, told `u` and given `x`, generates templates that are `ok` and reads their outcomes from
the oracle `S`; the law of its output satisfies `Φ`. In every run the templates contain at most `Q` calls and have size
at most `T` in all. -/
structure PolyOracleProgram.RunsTemplates {α γ : Type} [Enc α] [Enc γ] [Enc G'] (P : PolyOracleProgram) (u : ℕ) (x : α)
    (S : OracleClass (Template G') fun _ => List Bool) (ok : Template G' → Prop) (Q T : ℕ) (Φ : PMF (Option γ) → Prop) :
    Prop where
  runs : P.Runs u x S ok ⊤ Φ
  calls : P.Spends u x S Template.calls Q
  size : P.Spends u x S Template.size T

/-- Coherent calls: the templates are over `G'`, and a call is a copy of `C` without its measurements or of its inverse.
A statement keeps `C` out of `u` and `x`. -/
abbrev PolyOracleProgram.Coherent {α γ : Type} [Enc α] [Enc γ] (P : PolyOracleProgram) (u : ℕ) (x : α)
    (C : QuantumCircuit G) (Q T : ℕ) (Φ : PMF (Option γ) → Prop) (G' : Type := Gate) [Gates G'] [Gates.Matrices G']
    [Enc G'] : Prop :=
  P.RunsTemplates u x (C.spec G') (·.WellFormed C.inputQubits C.outputQubits) Q T Φ

end QL.Common

/-! ### Templates without tests and exchanges -/

namespace QL.Common.Template

variable {G' : Type} [Gates G'] (T : Template G')

/-- There is no test for `|0⟩` and no exchange: no step touches qubits of a register on which no gate of the given
circuit acts. -/
def Plain : Prop := ∀ s ∈ T.steps, match s with
  | .zero .. | .swap .. => False
  | _ => True

end QL.Common.Template
```

</details>

<details>
<summary>PaperDefs/Common/Encodings.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/Common/Encodings.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Batteries.Data.BitVec.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Multiset.Sort

/-! # How objects are written; problems

Trees and strings, index types, the codes of numbers, vectors and finite sets, search and promise problems. -/

@[expose] public section

/-! ## Trees

How objects are written as bit strings: an object is a binary tree, and the tree is written in prefix notation,
`0` for a leaf and `1 a b` for a node. A string begins with at most one tree. -/

namespace QL

/-- Binary trees. -/
inductive BinaryTree : Type
  | nil
  | cons (a b : BinaryTree)
deriving DecidableEq

/-- The tree with these two subtrees. -/
infixr:67 " ⫶ " => BinaryTree.cons

namespace BinaryTree

/-- A bit: `false` is a leaf, `true` is the node of two leaves. -/
def bit (b : Bool) : BinaryTree := bif b then nil ⫶ nil else nil

/-- A list: the empty list is a leaf, any other is the node of its head and its tail. -/
def list (l : List BinaryTree) : BinaryTree := l.foldr (· ⫶ ·) nil

/-- A tree in prefix notation. -/
def prefixCode : BinaryTree → List Bool
  | nil => [false]
  | a ⫶ b => true :: (a.prefixCode ++ b.prefixCode)

end BinaryTree

open QL.BinaryTree

/-- The tree that stands for an object. -/
class Enc (α : Type) where
  enc : α → BinaryTree

export Enc (enc)

variable {α β : Type} [Enc α] [Enc β]

/-! `()` is a leaf and a pair is a node; a member of a sum is the pair of a bit and the member; `some a` is `(true, a)`,
and `none` is `(false, ())`. -/

instance : Enc BinaryTree := ⟨fun t => t⟩
instance : Enc Unit := ⟨fun _ => nil⟩
instance : Enc Empty := ⟨nofun⟩
instance : Enc Bool := ⟨bit⟩
instance : Enc (α × β) := ⟨fun p => enc p.1 ⫶ enc p.2⟩
instance : Enc (α ⊕ β) := ⟨Sum.elim (fun a => nil ⫶ enc a) fun b => (nil ⫶ nil) ⫶ enc b⟩
instance : Enc (Option α) := ⟨fun o => o.elim (nil ⫶ nil) fun a => (nil ⫶ nil) ⫶ enc a⟩
instance : Enc (List α) := ⟨fun l => list (l.map enc)⟩
instance {P : α → Prop} : Enc {a // P a} := ⟨fun a => enc a.1⟩
instance {γ : α → Type} [∀ a, Enc (γ a)] : Enc (Σ a, γ a) := ⟨fun p => enc p.1 ⫶ enc p.2⟩

/-- Binary digits, the lowest first. -/
instance : Enc ℕ := ⟨fun n => enc n.bits⟩

/-- The string of an object. -/
def Enc.bitsOf (a : α) : List Bool := (enc a).prefixCode

export Enc (bitsOf)

/-- The number `n` in unary. -/
def unary (n : ℕ) : List Unit := List.replicate n ()

/-- The length of the string of an object. -/
abbrev bitSize (x : α) : ℕ := (bitsOf x).length

end QL

/-! ## The bits of a word, and the word with given bits -/

namespace QL

/-- The bits of a word, the lowest first. -/
abbrev bitList {n : ℕ} (x : BitVec n) : List Bool := List.ofFn fun i : Fin n => x.getLsbD i

/-- The word of `W` bits that begins with the bits `l`; the rest is zero. -/
def Common.word (W : ℕ) (l : List Bool) : BitVec W := .ofFnLE fun i => l.getD i false

end QL

/-! ## Index types with a fixed order of their elements -/

namespace QL

/-- A finite index type with the list of its elements, in the order in which they are written. -/
class Enumeration (ι : Type) where
  list : List ι
  nodup : list.Nodup
  complete : ∀ i, i ∈ list

namespace Enumeration

variable (ι : Type) [Enumeration ι]

attribute [simp] complete

instance (n : ℕ) : Enumeration (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
instance {κ : Type} [Enumeration κ] : Enumeration (ι × κ) := ⟨list ×ˢ list, nodup.product nodup, by simp⟩

end Enumeration

variable {α : Type*} {m : ℕ}

/-- A vector with `m` coordinates, continued by zeros. -/
def extendByZero [Zero α] (c : Fin m → α) (i : ℕ) : α := if h : i < m then c ⟨i, h⟩ else 0

end QL

/-! ### The members with a property -/

namespace QL

namespace Enumeration

variable (ι : Type) [Enumeration ι]

open Classical in
/-- The members with a property, in the order of the type. -/
noncomputable instance {p : ι → Prop} : Enumeration {i // p i} where
  list := list.filterMap fun i => if h : p i then some ⟨i, h⟩ else none
  nodup := nodup.filterMap (by grind)
  complete i := List.mem_filterMap.2 ⟨i.1, complete _, by simp [i.2]⟩

end Enumeration

end QL

/-! ## How numbers, residues, vectors and matrices are written -/

namespace QL

variable {ι κ : Type}

/-- Sign and absolute value. -/
instance : Enc ℤ := ⟨fun z => enc (decide (z < 0), z.natAbs)⟩

/-- Numerator and denominator, in lowest terms. -/
instance : Enc ℚ := ⟨fun q => enc (q.num, q.den)⟩

/-- The number itself. -/
instance {n : ℕ} : Enc (Fin n) := ⟨fun i => enc i.1⟩

/-- The modulus and the representative in `[0, q)`; for `q = 0` the integer itself. -/
instance {q : ℕ} : Enc (ZMod q) := ⟨fun x => enc (q, (x.cast : ℤ))⟩

/-- A function on an index type (a vector): the list of the pairs `(i, f i)`. -/
instance {β : ι → Type} [Enumeration ι] [Enc ι] [∀ i, Enc (β i)] : Enc (∀ i, β i) :=
  ⟨fun f => enc ((Enumeration.list : List ι).map fun i => (⟨i, f i⟩ : Σ i, β i))⟩

/-- A matrix: the function that gives its rows. -/
instance {R : Type} [Enumeration ι] [Enc ι] [Enumeration κ] [Enc κ] [Enc R] : Enc (Matrix ι κ R) :=
  inferInstanceAs (Enc (ι → κ → R))

/-- Rational vectors. -/
abbrev RatVector (d : ℕ) : Type := Fin d → ℚ

/-- Rational matrices. -/
abbrev RatMatrix (d n : ℕ) : Type := Matrix (Fin d) (Fin n) ℚ

end QL

/-! ## How finite sets are written

Trees are ordered by their strings. -/

namespace QL

/-- A string begins with at most one tree. -/
theorem BinaryTree.eq_of_prefixCode_append {a b : BinaryTree} {r s : List Bool}
    (h : a.prefixCode ++ r = b.prefixCode ++ s) :
    a = b ∧ r = s := by
  induction a generalizing b r s with
  | nil => cases b <;> simp_all [prefixCode]
  | cons a a' left right =>
    cases b with
    | nil => simp [prefixCode] at h
    | cons b b' =>
      simp only [prefixCode, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rest⟩ := left h
      obtain ⟨rfl, same⟩ := right rest
      exact ⟨rfl, same⟩

theorem BinaryTree.injective_prefixCode : Function.Injective BinaryTree.prefixCode := fun _ _ h =>
  (BinaryTree.eq_of_prefixCode_append (congrArg (· ++ []) h)).1

/-- Trees in the lexicographic order of their bit strings. -/
instance : LinearOrder BinaryTree := .lift' BinaryTree.prefixCode BinaryTree.injective_prefixCode

/-- A multiset: the sorted list of the trees of its elements. -/
instance {α : Type} [Enc α] : Enc (Multiset α) := ⟨fun s => enc ((s.map enc).sort (· ≤ ·))⟩

/-- A finite set: the sorted list of the trees of its elements. -/
instance {α : Type} [Enc α] : Enc (Finset α) := ⟨fun s => enc s.1⟩

end QL

/-! ## Search problems and promise problems -/

namespace QL

/-- A problem: which inputs are instances (satisfy the promise), and which outputs are solutions (correct answers). -/
structure Common.Search (I : Type) (O : I → Type) : Type where
  IsInstance : I → Prop
  IsSolution : ∀ x, O x → Prop

/-- Every instance has a solution. -/
def Common.Search.Total {I : Type} {O : I → Type} (A : Common.Search I O) : Prop :=
  ∀ x, A.IsInstance x → ∃ y, A.IsSolution x y

/-- The problems `A k` for all `k` with `K k` (for instance, all ranks `1 ≤ k ≤ n`), as one problem. -/
def Common.Search.all {κ : Type} {I : κ → Type} {O : ∀ k, I k → Type} (K : κ → Prop)
    (A : ∀ k, Common.Search (I k) (O k)) :
    Common.Search (Σ k, I k) fun x => O x.1 x.2 :=
  ⟨fun x => K x.1 ∧ (A x.1).IsInstance x.2, fun x => (A x.1).IsSolution x.2⟩

/-- A promise problem: the YES instances and the NO instances. -/
structure Promise (α : Type) : Type where
  (yes no : α → Prop)

/-- `b` is a right answer for `x`; outside the promise both answers are. -/
def Promise.Answer {α : Type} (A : Promise α) (x : α) (b : Bool) : Prop := (A.yes x → b = true) ∧ (A.no x → b = false)

/-- The problem of finding a right answer. -/
def Promise.search {α : Type} (A : Promise α) : Common.Search α fun _ => Bool := ⟨fun x => A.yes x ∨ A.no x, A.Answer⟩

namespace Promise

variable {α : Type} (A : Promise α)

/-- The problem of deciding `L`. -/
def ofLanguage (L : α → Prop) : Promise α := ⟨L, fun x => ¬L x⟩

/-- Yes and no are exchanged. -/
def complement : Promise α := ⟨A.no, A.yes⟩

/-- The instances that satisfy the promise. -/
abbrev Instances : Type := {x // A.yes x ∨ A.no x}

end Promise

end QL
```

</details>

<details>
<summary>PaperDefs/Common/Lattices.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/Common/Lattices.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.FractionalIdeal.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.OfFn

/-! # Lattices, rings and number fields; lattice problems

Spans and coordinates; minima, duals, determinants, the canonical filtration, Gaussians and smoothing; Hermite normal
forms; Haar-random lattices; number fields and the rings `S[X]/(X^N + 1)`; rational bases, worst-case problems, SIS. -/

@[expose] public section

/-! ## Spans and rank

Subgroups of a module: rank, span, points, relations, images, saturated submodules. The ring of scalars
is `ℝ` unless another one is named. -/

namespace QL

open Module Submodule

variable {ι E E' : Type} [AddCommGroup E] [AddCommGroup E']

/-- The rank of a lattice. -/
noncomputable def latticeRank (Λ : Submodule ℤ E) : ℕ := finrank ℤ Λ

/-- The lattice that a family generates. -/
abbrev spannedLattice (b : ι → E) : Submodule ℤ E := span ℤ (Set.range b)

/-- The point `∑ᵢ xᵢ bᵢ` with the integer coordinates `x`. -/
abbrev latticePoint [Fintype ι] (b : ι → E) : (ι → ℤ) →ₗ[ℤ] E := Fintype.linearCombination ℤ b

/-- The relations among the `b j`: the integer vectors `z` with `∑ z j • b j = 0`. -/
abbrev relations [Fintype ι] (b : ι → E) : Submodule ℤ (ι → ℤ) := LinearMap.ker (latticePoint b)

/-- The span of a lattice. -/
abbrev linearSpan {R : Type} [Semiring R] [Module R E] (Λ : Submodule R E) (K : Type := ℝ) [Ring K] [Module K E] :
    Submodule K E := span K (Λ : Set E)

variable {R : Type} [Semiring R] [Module R E]

/-- The image of a lattice under a linear map. -/
def linearImage {K : Type} [Ring K] [Module K E] [Module K E'] [Module R E'] [LinearMap.CompatibleSMul E E' R K]
    (f : E →ₗ[K] E') (Λ : Submodule R E) : Submodule R E' :=
  Λ.map (f.restrictScalars R)

/-- `Λ'` is saturated (primitive) in `Λ`: it is the part of `Λ` in its own span. -/
structure IsSaturated (Λ' Λ : Submodule R E) (K : Type := ℝ) [Ring K] [Module K E] : Prop where
  le : Λ' ≤ Λ
  mem : ∀ x ∈ Λ, x ∈ linearSpan Λ' K → x ∈ Λ'

end QL

/-! ## Coordinates

Points and sublattices that are given by their coordinates in a basis; Gram matrices. -/

namespace QL

open Matrix Submodule

variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r : ℕ}

/-- The point `∑ᵢ xᵢ bᵢ` with the rational coordinates `x`. -/
noncomputable def rationalPoint (b : ι → F) : (ι → ℚ) →+ F where
  toFun x := ∑ i, (x i : ℝ) • b i
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

omit [Fintype ι] in
/-- `b` is a basis with the rational Gram matrix `G`. -/
structure IsGram (G : Matrix ι ι ℚ) (b : ι → F) : Prop where
  gram_eq : gram ℝ b = G.map (↑)
  linearIndependent : LinearIndependent ℝ b

/-- The sublattice that is generated by the points with the coordinates in `B`. -/
def sublattice (b : Fin r → F) (B : List (Fin r → ℤ)) : Submodule ℤ F := span ℤ (latticePoint b '' {x | x ∈ B})

end QL

/-! ## Forms

Integer vectors among the rational ones; orthogonal complements and summands. The form of a matrix `G` is
`G.toBilin'`; its value `xᵀ G y` is also written `x ⬝ᵥ G *ᵥ y`. -/

namespace QL

/-- `ℤ^ι` in `ℚ^ι`. -/
def integerVectors (ι : Type) : Submodule ℤ (ι → ℚ) where
  carrier := {y | ∀ i, ∃ n : ℤ, y i = n}
  zero_mem' _ := ⟨0, rfl⟩
  add_mem' ha hb i := have ⟨m, hm⟩ := ha i; have ⟨n, hn⟩ := hb i; ⟨m + n, by simp [hm, hn]⟩
  smul_mem' c _ ha i := have ⟨m, hm⟩ := ha i; ⟨c * m, by simp [hm]⟩

@[inherit_doc integerVectors] scoped notation:max "ℤ^" n:max => integerVectors (Fin n)

end QL

namespace LinearMap.BilinForm

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (B : LinearMap.BilinForm R V)

/-- `P^⊥`, all vectors that are orthogonal to `P`. -/
def perp (P : Submodule ℤ V) : Submodule ℤ V := P.orthogonalBilin (B.restrictScalars₁₂ ℤ ℤ)

/-- `P` is an orthogonal summand of `L`: `L = P ⊥ (L ∩ P^⊥)`. -/
def IsSummand (P L : Submodule ℤ V) : Prop := P ⊔ L ⊓ B.perp P = L

/-- `L ≠ 0`, and its only orthogonal summands are `0` and `L`. -/
def IsIndecomposable (L : Submodule ℤ V) : Prop := L ≠ ⊥ ∧ ∀ P, B.IsSummand P L → P = ⊥ ∨ P = L

end LinearMap.BilinForm

/-! ## The Hermite normal form by columns (paper 2, Section 13.2) -/

/-- Upper triangular, with positive diagonal and the entries right of it reduced modulo the diagonal entry. -/
structure QL.IsHermiteForm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop where
  upper : ∀ i j, j < i → H i j = 0
  pos : ∀ i, 0 < H i i
  reduced : ∀ i j, i < j → 0 ≤ H i j ∧ H i j < H i i

/-! ## Lattices in Euclidean spaces: minima, duals, quotients

The definitions are meant for lattices (`IsDiscreteLattice`) and indices `1 ≤ j ≤ rk L`; the statements carry these
ranges. -/

namespace QL

open Module Submodule
open scoped Real ENNReal InnerProductSpace

namespace Euclid

section

variable {E : Type} [NormedAddCommGroup E]

/-- A lattice: a discrete `ℤ`-submodule, of any rank. -/
abbrev IsDiscreteLattice (Λ : Submodule ℤ E) : Prop := DiscreteTopology Λ

variable [NormedSpace ℝ E]

/-- A lattice of full rank. -/
structure IsFullRankLattice (L : Submodule ℤ E) : Prop where
  isLattice : IsDiscreteLattice L
  top : linearSpan L = ⊤

/-- The successive minima `λ_j(L)`, `1 ≤ j ≤ rk L`: the least `l` such that the vectors of norm at most `l` span a space
of dimension at least `j`. -/
noncomputable def successiveMinimum (L : Submodule ℤ E) (j : ℕ) : ℝ :=
  sInf {l | j ≤ finrank ℝ (span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l})}

end

/-- The lattice `ℤ^ι`. -/
def integerLattice (ι : Type) : Submodule ℤ (EuclideanSpace ℝ ι) where
  carrier := {x | ∀ i, ∃ z : ℤ, x i = z}
  add_mem' h h' i := by
    obtain ⟨a, e⟩ := h i
    obtain ⟨b, e'⟩ := h' i
    exact ⟨a + b, by simp [e, e']⟩
  zero_mem' _ := ⟨0, by simp⟩
  smul_mem' c _ h i := by
    obtain ⟨a, e⟩ := h i
    exact ⟨c * a, by simp [e]⟩

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The dual of `Λ`: the vectors of its real span whose inner products with `Λ` are integers. -/
noncomputable def dual (Λ : Submodule ℤ F) : Submodule ℤ F :=
  (linearSpan Λ).restrictScalars ℤ ⊓ LinearMap.BilinForm.dualSubmodule (innerₗ F) Λ

variable [FiniteDimensional ℝ F]

/-- The quotient `Λ/Λ'`: the orthogonal projection of `Λ` along the span of `Λ'`. -/
noncomputable def quotientLattice (Λ' Λ : Submodule ℤ F) : Submodule ℤ F :=
  linearImage ((linearSpan Λ')ᗮ.starProjection : F →ₗ[ℝ] F) Λ

end Euclid

end QL

/-! ## Determinants of lattices and of their sublattices -/

namespace QL.Euclid

open Module Submodule
open scoped Real InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open Classical in
/-- The covolume of a lattice in its span, `√(det Gram)` for a `ℤ`-basis; 0 if there is none. -/
@[irreducible] noncomputable def covolume (Λ : Submodule ℤ F) : ℝ :=
  if h : Module.Free ℤ Λ ∧ Module.Finite ℤ Λ then
    haveI := h.1
    haveI := h.2
    √(Matrix.gram ℝ fun i => ((finBasis ℤ Λ i : Λ) : F)).det
  else 0

/-- The normalized determinant `nd X = (det X)^(1 / rk X)` of `X ≠ 0`. -/
noncomputable def normalizedDet (X : Submodule ℤ F) : ℝ := covolume X ^ ((latticeRank X : ℝ)⁻¹)

/-- `nd_min X`, the least normalized determinant of a sublattice `W ≠ 0`. -/
noncomputable def minNormalizedDet (X : Submodule ℤ F) : ℝ := sInf (normalizedDet '' {W | W ≤ X ∧ W ≠ ⊥})

/-- `X ≠ 0` is semistable: `nd_min X = nd X`. -/
def Semistable (X : Submodule ℤ F) : Prop := X ≠ ⊥ ∧ minNormalizedDet X = normalizedDet X

/-- `η_det(L)`, the maximum of `1 / nd W` over the sublattices `W ≠ 0` of the dual lattice. It is also the maximum of
`nd (L / W)` over the primitive `W ≠ L`. -/
noncomputable def determinantSmoothing (L : Submodule ℤ F) : ℝ :=
  sSup {x | ∃ W ≤ dual L, W ≠ ⊥ ∧ x = 1 / normalizedDet W}

end QL.Euclid

/-! ## The canonical polygon and its slopes; chains of sublattices -/

namespace QL.Euclid

open Set Real

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The canonical polygon `P_L`: the largest convex function on `[0, rk L]` with `P_L(rk W) ≤ ln det W` for all `W ⊆ L`.
(With degrees `-ln det W` in place of `ln det W` the polygon changes its sign.) -/
noncomputable def polygon (L : Submodule ℤ F) (x : ℝ) : ℝ :=
  sSup {y | ∃ f : ℝ → ℝ, ConvexOn ℝ (Icc 0 (latticeRank L : ℝ)) f ∧ (∀ W ≤ L, f (latticeRank W) ≤ log (covolume W)) ∧
    y = f x}

/-- The numbers `nd_j(L)`, `1 ≤ j ≤ rk L`, with `ln nd_j(L) = P_L(j) - P_L(j - 1)`. -/
noncomputable def successiveNormalizedDet (L : Submodule ℤ F) (j : ℕ) : ℝ := exp (polygon L j - polygon L (j - 1))

/-- A chain `0 = Y 0 ⊊ Y 1 ⊊ … ⊊ Y s = L` of primitive sublattices. -/
structure IsSaturatedChain (L : Submodule ℤ F) (Y : ℕ → Submodule ℤ F) (s : ℕ) : Prop where
  zero : Y 0 = ⊥
  last : Y s = L
  isSat : ∀ i ≤ s, IsSaturated (Y i) L
  lt : ∀ i < s, Y i < Y (i + 1)

end QL.Euclid

/-! ## The canonical filtration by destabilizing sublattices; chains with semistable quotients -/

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `W` is the destabilizing sublattice of `X`: the largest one that attains `nd_min X`. -/
def IsDestabilizing (W X : Submodule ℤ F) : Prop :=
  IsGreatest {W' | W' ≤ X ∧ W' ≠ ⊥ ∧ normalizedDet W' = minNormalizedDet X} W

variable [FiniteDimensional ℝ F]

/-- The canonical filtration: `Y (i + 1) / Y i` is the destabilizing sublattice of `L / Y i`. Its terms are the
sublattices at the vertices of the canonical polygon. -/
structure IsCanonical (L : Submodule ℤ F) (Y : ℕ → Submodule ℤ F) (s : ℕ) : Prop extends IsSaturatedChain L Y s where
  destabilizing : ∀ i < s, IsDestabilizing (quotientLattice (Y i) (Y (i + 1))) (quotientLattice (Y i) L)

/-- The list `Y` holds the terms of the canonical filtration, from `0` to `L`. -/
def IsCanonicalList (L : Submodule ℤ F) (Y : List (Submodule ℤ F)) : Prop :=
  Y ≠ [] ∧ IsCanonical L (Y.getD · L) (Y.length - 1)

/-- A chain of primitive sublattices with semistable quotients of increasing normalized determinants. -/
structure IsStableChain (X : Submodule ℤ F) (Y : ℕ → Submodule ℤ F) (s : ℕ) : Prop extends IsSaturatedChain X Y s where
  semistable : ∀ i < s, Semistable (quotientLattice (Y i) (Y (i + 1)))
  rises : ∀ i, i + 1 < s → normalizedDet (quotientLattice (Y i) (Y (i + 1))) <
    normalizedDet (quotientLattice (Y (i + 1)) (Y (i + 2)))

end QL.Euclid

/-! ## The Gaussian function of width `s > 0` and its sums -/

namespace QL

open scoped Real

variable {F : Type*} [NormedAddCommGroup F]

/-- The Gaussian function `ρ_s(y) = exp(-π ‖y‖²/s²)` of width `s > 0`. -/
noncomputable def gaussianWeight (s : ℝ) (y : F) : ℝ := Real.exp (-π * (‖y‖ ^ 2 / s ^ 2))

/-- The Gaussian mass `ρ_s(Z)`, the sum of `ρ_s` over `Z`. -/
noncomputable def gaussianMass (s : ℝ) (Z : Set F) : ℝ := ∑' y : Z, gaussianWeight s (y : F)

end QL

/-! ## Gaussian masses of quadratic functions; samples from a law -/

namespace QL

open scoped Real

variable {α : Type*}

/-- The Gaussian mass `∑ₓ exp(-π q x)`. -/
noncomputable def gaussianSum (q : α → ℝ) : ℝ := ∑' x, Real.exp (-π * q x)

/-- The share of `S` in the mass: its probability under the law proportional to `exp(-π q)`. -/
noncomputable def gaussianShare (q : α → ℝ) (S : Set α) : ℝ := (gaussianSum fun x : S => q x) / gaussianSum q

/-- There is always an output, and its law is within statistical distance `ε` of `D`. -/
def P01.Samples {β : Type} (D : Set β → ℝ) (ε : ℚ) (probability : Set β → ℝ) : Prop :=
  probability .univ = 1 ∧ ∀ S, |probability S - D S| ≤ ε

end QL

/-! ## The smoothing parameter -/

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The flatness factor `ε_L(s) = ρ_(1/s)(L^* ∖ 0)`. -/
noncomputable def flatness (L : Submodule ℤ F) (s : ℝ) : ℝ := gaussianMass (1 / s) ((dual L : Set F) \ {0})

/-- The smoothing parameter `η_ε(L)`, the least `s > 0` with `ρ_(1/s)(L^* ∖ 0) ≤ ε`. -/
noncomputable def smoothingParameter (ε : ℝ) (L : Submodule ℤ F) : ℝ := sInf {s | 0 < s ∧ flatness L s ≤ ε}

end QL.Euclid

/-! ## The Hermite normal form by rows -/

/-- `T` is in Hermite normal form, with pivot columns `j₁ < ⋯ < j_r` (paper 1, Definition 3.2). That `T` has rank `r`
follows. -/
def QL.IsHNF {r ν : ℕ} (T : Matrix (Fin r) (Fin ν) ℤ) : Prop :=
  ∃ j : Fin r → Fin ν, StrictMono j ∧
    ∀ i, (∀ k < j i, T i k = 0) ∧ 0 < T i (j i) ∧ ∀ l < i, 0 ≤ T l (j i) ∧ T l (j i) < T i (j i)

/-! ## Haar-random lattices

The space `SL_n(ℝ)/SL_n(ℤ)` of the lattices of rank `n` and determinant `1` in `ℝ^n`, and the `SL_n(ℝ)`-invariant
probability measure on it. -/

namespace QL.Haar

open Matrix MeasureTheory

variable {n : ℕ}

/-- The `i`-th column of `B`, as a point of `ℝ^n`. -/
def column (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin n) := .toLp 2 (B.col i)

/-- The lattice that the columns of `B` generate. -/
abbrev columnLattice (B : Matrix (Fin n) (Fin n) ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  spannedLattice (column B)

/-- `SL_n(ℝ)` -/
abbrev SL (n : ℕ) : Type := SpecialLinearGroup (Fin n) ℝ

/-- The Borel sets of `SL_n(ℝ) ⊆ ℝ^{n × n}`. -/
instance : MeasurableSpace (SL n) := inferInstanceAs (MeasurableSpace {A : Matrix (Fin n) (Fin n) ℝ // A.det = 1})

/-- `SL_n(ℤ)` in `SL_n(ℝ)`. -/
def integerSubgroup (n : ℕ) : Subgroup (SL n) := (SpecialLinearGroup.map (Int.castRingHom ℝ)).range

/-- `SL_n(ℝ)/SL_n(ℤ)`; a set is measurable if its preimage in `SL_n(ℝ)` is. -/
abbrev LatticeSpace (n : ℕ) : Type := SL n ⧸ integerSubgroup n

/-- `μ` is an `SL_n(ℝ)`-invariant probability measure on the space of lattices. -/
structure IsHaarRandom (μ : Measure (LatticeSpace n)) : Prop where
  isProbability : IsProbabilityMeasure μ
  invariant : ∀ g : SL n, μ.map (g • ·) = μ

end QL.Haar

/-! ### The Lebesgue measure on matrices -/

namespace QL.Haar

open MeasureTheory

/-- The Lebesgue measure on `ℝ^{n × n}`. -/
noncomputable def lebesgue (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (volume : Measure (Fin n → Fin n → ℝ))

end QL.Haar

/-! ## Number fields: the canonical norm; fractional ideals, their bases and first minima -/

open scoped NumberField nonZeroDivisors in
/-- The fractional ideals of the ring of integers of `E` (`0` is excluded where they are used). -/
abbrev QL.FractionalIdealOf (E : Type) [Field E] : Type := FractionalIdeal (𝓞 E)⁰ E

namespace QL.NumberFields

open NumberField Module

variable {K : Type} [Field K] [NumberField K]

/-- The norm induced by the canonical embedding. -/
noncomputable def canonicalNorm (x : K) : ℝ := √(∑ σ : K →+* ℂ, ‖σ x‖ ^ 2)

/-- The first minimum `λ₁(I)`, the least norm of a nonzero element. -/
noncomputable def firstMinimum (I : FractionalIdealOf K) : ℝ := sInf (canonicalNorm '' {x | x ∈ I ∧ x ≠ 0})

/-- The element of `K` with the rational coordinates `x` in a basis of the ring of integers. -/
noncomputable def element {n : ℕ} (o : Basis (Fin n) ℤ (𝓞 K)) (x : Fin n → ℚ) : K := ∑ i, x i • (o i : K)

/-- The family `b` is a `ℤ`-basis of the nonzero fractional ideal `I`. -/
structure IsIdealBasis {m : ℕ} (I : FractionalIdealOf K) (b : Fin m → K) : Prop where
  ne : I ≠ 0
  indep : LinearIndependent ℚ b
  span : ∀ x, x ∈ I ↔ ∃ z : Fin m → ℤ, x = ∑ i, z i • b i

end QL.NumberFields

/-! ## The rings `S[X]/(X^N + 1)`, `N ≥ 1`, with their norms

`R = Negacyclic ℤ N` (this is `ℤ[ζ_(2N)]` if `N` is a power of two), `R_q = NegacyclicMod N q`,
`R ⊗ ℚ = Negacyclic ℚ N`. -/

namespace QL

open Polynomial

/-- The ring `S[X]/(X^N + 1)`. -/
abbrev Negacyclic (S : Type) [CommRing S] (N : ℕ) : Type := AdjoinRoot (X ^ N + 1 : S[X])

/-- `R_q = R/qR = ℤ_q[X]/(X^N + 1)`. -/
abbrev NegacyclicMod (N q : ℕ) : Type := Negacyclic (ZMod q) N

namespace Negacyclic

variable {S T ι : Type} [CommRing S] [CommRing T] {N q : ℕ}

/-- `ζ`, the class of `X`. -/
noncomputable abbrev zeta (S : Type) [CommRing S] (N : ℕ) : Negacyclic S N := AdjoinRoot.root (X ^ N + 1 : S[X])

/-- The element `v₀ + v₁ X + … + v_(N-1) X^(N-1)`. -/
noncomputable def ofCoefficients : (Fin N → S) →ₗ[S] Negacyclic S N :=
  Fintype.linearCombination S fun j => zeta S N ^ (j : ℕ)

variable [NeZero N]

/-- The modulus is monic. -/
theorem monic (S : Type) [CommRing S] (N : ℕ) [NeZero N] : (X ^ N + 1 : S[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : S) (NeZero.ne N)

/-- The coefficients of the representative of degree less than `N`. -/
noncomputable def coefficients : Negacyclic S N →ₗ[S] (Fin N → S) := toFn N ∘ₗ AdjoinRoot.modByMonicHom (monic S N)

/-- The ring map that applies `f` to the coefficients. -/
noncomputable def map (f : S →+* T) : Negacyclic S N →+* Negacyclic T N :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp f) (AdjoinRoot.root _) (by
    have h := AdjoinRoot.eval₂_root (X ^ N + 1 : T[X])
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h ⊢
    exact h)

/-- Reduction `R → R_q`. -/
noncomputable abbrev reduceCoefficients (q : ℕ) : Negacyclic ℤ N →+* NegacyclicMod N q := map (Int.castRingHom (ZMod q))

/-- A vector over `R` modulo `q`. -/
noncomputable abbrev reduceVector (q : ℕ) (z : ι → Negacyclic ℤ N) :
    ι → NegacyclicMod N q := fun i => reduceCoefficients q (z i)

/-- `‖a‖₂²`, the sum of the squares of the coefficients. -/
noncomputable def squaredNorm (a : Negacyclic ℤ N) : ℕ := ∑ j, (a.coefficients j).natAbs ^ 2

/-- `‖v‖₂` for a vector over `R`: the Euclidean norm of all its coefficients. -/
noncomputable def vectorNorm [Fintype ι] (v : ι → Negacyclic ℤ N) : ℝ := √(∑ i, (v i).squaredNorm)

end Negacyclic

export Negacyclic (ofCoefficients)

/-- An element is written by its coefficients. -/
noncomputable instance Negacyclic.instEnc {N : ℕ} [NeZero N] {S : Type} [CommRing S] [Enc S] : Enc (Negacyclic S N) :=
  ⟨fun a => enc a.coefficients⟩

end QL

/-! ## Rational bases

Integer and rational vectors as points of `ℝ^ι`; lattices that are given by rational bases or by relations. -/

namespace QL

section

variable {ι : Type*}

/-- A vector over `A` as a point of `ℝ^ι` with the `ℓ_p` norm, along `f : A → ℝ`. -/
def castPoint (p : ENNReal) {A : Type*} [Ring A] (f : A →+* ℝ) : (ι → A) →ₗ[ℤ] PiLp p fun _ : ι => ℝ :=
  (WithLp.linearEquiv p ℤ _).symm.toLinearMap ∘ₗ f.toAddMonoidHom.toIntLinearMap.compLeft ι

/-- A rational vector as a point of `ℝ^ι`. -/
noncomputable abbrev toSpace : (ι → ℚ) →ₗ[ℤ] EuclideanSpace ℝ ι := castPoint 2 (Rat.castHom ℝ)

/-- An integer vector as a point of `ℝ^ι`. -/
abbrev Euclid.integerPoint : (ι → ℤ) →ₗ[ℤ] EuclideanSpace ℝ ι := castPoint 2 (Int.castRingHom ℝ)

end

section

variable {ι G : Type} [Fintype ι] [AddCommGroup G]

/-- The relations as a lattice in `ℝ^ι`. -/
def Euclid.relationLattice (a : ι → G) : Submodule ℤ (EuclideanSpace ℝ ι) := (relations a).map integerPoint

end

namespace Common

open scoped ENNReal

/-- The lattice that the columns of `B` generate. -/
noncomputable def latticeOf {d n : ℕ} (B : Matrix (Fin d) (Fin n) ℚ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  spannedLattice fun j => toSpace (B.col j)

/-- The columns of `B` are a basis of a lattice of rank `n`; for `d = n`, `B` is nonsingular. -/
def HasIndependentColumns {d n : ℕ} (B : Matrix (Fin d) (Fin n) ℚ) : Prop := LinearIndependent ℚ B.col

end Common

end QL

/-! ## Worst-case lattice problems

The norm is Euclidean, the rank and the dimension are `n`. A problem is the pair of the condition on instances and the
condition on solutions. -/

namespace QL.Euclid

open Submodule

variable {E : Type} [NormedAddCommGroup E]

/-- The span of the vectors of a family whose norm is at most `r`. -/
def spanOfShort {ι : Type} [NormedSpace ℝ E] (v : ι → E) (r : ℝ) : Submodule ℝ E := span ℝ (v '' {i | ‖v i‖ ≤ r})

end QL.Euclid

namespace QL.Common

open Euclid (successiveMinimum)

/-- `v₁, …, v_n` are linearly independent vectors of the lattice with the basis `B`. -/
def AreIndependentLatticeVectors {d n : ℕ} (B : RatMatrix d n) (v : Fin n → RatVector d) : Prop :=
  (∀ i, toSpace (v i) ∈ latticeOf B) ∧ LinearIndependent ℚ v

variable (n : ℕ) (γ : ℝ)

/-- `SVP_γ`: a nonzero vector of norm at most `γ λ₁`. For `n ≥ 1`. -/
def SVP : Search (RatMatrix n n) fun _ => RatVector n :=
  ⟨HasIndependentColumns, fun B v => toSpace v ∈ latticeOf B ∧ v ≠ 0 ∧
    ‖toSpace v‖ ≤ γ * successiveMinimum (latticeOf B) 1⟩

/-- `CVP_γ`: a lattice vector within `γ dist(t, L)` of the target `t`. -/
def CVP : Search (RatMatrix n n × RatVector n) fun _ => RatVector n :=
  ⟨fun x => HasIndependentColumns x.1, fun x v => toSpace v ∈ latticeOf x.1 ∧ ‖toSpace v - toSpace x.2‖ ≤
    γ * Metric.infDist (toSpace x.2) (latticeOf x.1)⟩

/-- `z₁, …, z_n` are linearly independent vectors of `L` of norm at most `γ λ_n`. -/
def IsSIVP {d n : ℕ} (γ : ℝ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (z : Fin n → RatVector d) : Prop :=
  ((∀ i, toSpace (z i) ∈ L) ∧ LinearIndependent ℚ z) ∧ ∀ i, ‖toSpace (z i)‖ ≤ γ * successiveMinimum L n

/-- `SIVP_γ`, in `ℚ^d` (`d = n` if it is not given) -/
def SIVP (d := n) : Search (RatMatrix d n) fun _ => Fin n → RatVector d :=
  ⟨HasIndependentColumns, fun B => IsSIVP γ (latticeOf B)⟩

/-- Linearly independent lattice vectors such that every lattice vector `x` is a linear combination of those of norm at
most `γ ‖x‖`: they approximate the filtration by minima. Ordered by norm they solve SVP, SIVP and SMP. -/
def MinimaFiltration : Search (RatMatrix n n) fun _ => Fin n → RatVector n :=
  ⟨HasIndependentColumns, fun B v => AreIndependentLatticeVectors B v ∧
    ∀ x ∈ latticeOf B, x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) (γ * ‖x‖)⟩

/-- `GapSVP_γ`: `λ₁ ≤ r` or `λ₁ > γ r`, for a rational `r > 0`. For `n ≥ 1`. Where `r < λ₁ ≤ γ r`, the input is no
instance, and nothing is asked. -/
def GapSVP : Search (RatMatrix n n × ℚ) fun _ => Bool := Promise.search
  ⟨fun x => HasIndependentColumns x.1 ∧ 0 < x.2 ∧ successiveMinimum (latticeOf x.1) 1 ≤ x.2,
    fun x => HasIndependentColumns x.1 ∧ 0 < x.2 ∧ γ * x.2 < successiveMinimum (latticeOf x.1) 1⟩

end QL.Common

/-! ## The short integer solution problem (SIS) and its lattice -/

namespace QL.Common

open Matrix

/-- SIS for a set `S` of admitted vectors: `z ∈ S`, `z ≠ 0`, `A z = 0` modulo `q`. -/
def SISIn (n m q : ℕ) (S : Set (Fin m → ℤ)) : Search (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => Fin m → ℤ :=
  ⟨fun _ => True, fun A z => z ∈ S ∧ z ≠ 0 ∧ A *ᵥ (fun j => (z j : ZMod q)) = 0⟩

/-- `SIS_(n,m,q,β)`: the Euclidean norm of `z` is at most `β`. -/
def SIS (n m q : ℕ) (β : ℝ) : Search (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => Fin m → ℤ :=
  SISIn n m q {z | √(∑ j, z j ^ 2 : ℤ) ≤ β}

variable {n m q : ℕ}

/-- The `q`-ary lattice `Λ^⊥(A) = {z ∈ ℤ^m : A z = 0}`, the relations among the columns of `A`. -/
abbrev kernelLattice (A : Matrix (Fin n) (Fin m) (ZMod q)) : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  Euclid.relationLattice A.col

end QL.Common
```

</details>

<details>
<summary>PaperDefs/Common/Probability.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/Common/Probability.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Laws, samples, advantage; the samples and tests of LWE -/

@[expose] public section

/-! ## Probabilities as real numbers; laws with given weights; the uniform law -/

namespace PMF

open scoped ENNReal

variable {α : Type*}

/-- The probability of an event, as a real number. -/
noncomputable def prob (μ : PMF α) (A : Set α) : ℝ := (μ.toOuterMeasure A).toReal

/-- The distribution with probabilities proportional to `w`; the point mass at `d` if the sum is `0` or `∞`. -/
noncomputable def weighted (w : α → ℝ≥0∞) (d : α := by exact Classical.arbitrary _) : PMF α :=
  if h : tsum w ≠ 0 ∧ tsum w ≠ ∞ then normalize w h.1 h.2 else pure d

end PMF

namespace QL

/-- The uniform distribution: `uniformLaw α` for a finite nonempty type `α`. -/
scoped notation "uniformLaw" => PMF.uniformOfFintype

end QL

/-! ## Independent samples -/

namespace PMF

open scoped ENNReal

variable {ι : Type*}

private theorem tsum_prod_fin : ∀ {n : ℕ} {α : Fin n → Type*} (f : ∀ i, α i → ℝ≥0∞),
    ∑' x : ∀ i, α i, ∏ i, f i (x i) = ∏ i, ∑' a, f i a
  | 0, _, f => by simp
  | n + 1, α, f => by
    rw [← (Fin.consEquiv α).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ, ← tsum_prod_fin]
    simp [Fin.prod_univ_succ, Fin.consEquiv, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

variable [Fintype ι] {α : ι → Type*}

/-- The weights of independent samples add up to the product of the sums. -/
theorem tsum_prod (f : ∀ i, α i → ℝ≥0∞) : ∑' x : ∀ i, α i, ∏ i, f i (x i) = ∏ i, ∑' a, f i a := by
  have e := (Fintype.equivFin ι).symm
  rw [← (e.piCongrLeft α).tsum_eq, ← e.prod_comp, ← tsum_prod_fin]
  exact tsum_congr fun x => by rw [← e.prod_comp]; simp

/-- The law of independent samples, the `i`-th with the law `μ i`. -/
noncomputable def pi (μ : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  ⟨fun x => ∏ i, μ i (x i), by
    exact ENNReal.summable.hasSum_iff.2 (by simp [tsum_prod fun i a => μ i a])⟩

end PMF

/-- `m` independent draws. -/
noncomputable abbrev QL.Common.iid {α : Type} (μ : PMF α) (m : ℕ) : PMF (Fin m → α) := PMF.pi fun _ => μ

/-! ## The advantage of a test -/

namespace QL.Cryptography

/-- The probability of the output `1`. -/
noncomputable def acceptProbability (μ : PMF Bool) : ℝ := μ.prob {true}

/-- The probability that the test `D` accepts a sample of `P`, minus that for `P'`. -/
noncomputable abbrev signedAdvantage {X : Type} (D : X → PMF Bool) (P P' : PMF X) : ℝ :=
  acceptProbability (P.bind D) - acceptProbability (P'.bind D)

/-- The advantage of `D` in distinguishing `P` from `P'`. -/
noncomputable def testAdvantage {X : Type} (D : X → PMF Bool) (P P' : PMF X) : ℝ :=
  |signedAdvantage D P P'|

end QL.Cryptography

/-! ## LWE samples over `ℤ_q` -/

namespace QL.Common

open Matrix

/-- `m` samples `(aᵢ, bᵢ)`: the rows of a matrix, and a vector. -/
abbrev Samples (R T : Type) (m k : ℕ) : Type := Matrix (Fin m) (Fin k) R × (Fin m → T)

section

variable {q k m : ℕ} [NeZero q]

/-- `(A, A s + e)` with uniform `A`, the secret `s` and an error vector `e` with the joint law `χ`. -/
noncomputable def lweSamplesAt (χ : PMF (Fin m → ZMod q)) (s : Fin k → ZMod q) :
    PMF (Samples (ZMod q) (ZMod q) m k) :=
  (uniformLaw (Matrix (Fin m) (Fin k) (ZMod q))).bind fun A => χ.map fun e => (A, A *ᵥ s + e)

/-- The same with a secret of law `σ`. Uniform samples have the law `uniformLaw _`. -/
noncomputable def lweSamples (σ : PMF (Fin k → ZMod q)) (χ : PMF (Fin m → ZMod q)) :
    PMF (Samples (ZMod q) (ZMod q) m k) :=
  σ.bind (lweSamplesAt χ)

end

/-- `m` independent errors with the law `χ` on `ℤ`, modulo `q`. -/
noncomputable def errors (q m : ℕ) (χ : PMF ℤ) : PMF (Fin m → ZMod q) := iid (χ.map (↑)) m

/-- `m` samples in dimension `n` with a uniform secret and independent errors with the law `χ` on `ℤ`. -/
noncomputable abbrev lweInteger (n m q : ℕ) [NeZero q] (χ : PMF ℤ) : PMF (Samples (ZMod q) (ZMod q) m n) :=
  lweSamples (uniformLaw _) (errors q m χ)

/-- The same with the `aᵢ` as columns: `(A, sᵀ A + eᵀ)`. -/
noncomputable def lweColumns (n m q : ℕ) [NeZero q] (χ : PMF ℤ) :
    PMF (Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q)) :=
  (lweInteger n m q χ).map fun x => (x.1ᵀ, x.2)

end QL.Common

/-! ## LWE with errors from a continuous Gaussian, rounded or given by binary digits -/

namespace QL.Common

open Real MeasureTheory ProbabilityTheory Matrix

/-- The continuous Gaussian `ν_s` of width `s` on `ℝ`, with density `ρ_s(x)/s` and variance `s²/(2π)`. -/
noncomputable def realGaussian (s : ℝ) : Measure ℝ := gaussianReal 0 (s ^ 2 / (2 * π)).toNNReal

/-- It is a probability measure. -/
instance (s : ℝ) : IsProbabilityMeasure (realGaussian s) := by unfold realGaussian; infer_instance

/-- The law of `⌊c + e⌋` for `e ∼ ν_s`. The integer nearest to `e` has the law `floorLaw s (1/2)`. -/
noncomputable def floorLaw (s c : ℝ) : PMF ℤ := ((realGaussian s).map fun e => ⌊c + e⌋).toPMF

/-- `LWE_(k,m,q,α)`: a uniform secret, and as errors the integers nearest to Gaussians of width `α q`. -/
noncomputable def lweRounded (k m q : ℕ) [NeZero q] (α : ℝ) : PMF (Samples (ZMod q) (ZMod q) m k) :=
  lweSamples (uniformLaw _) (errors q m (floorLaw (α * q) (1 / 2)))

/-- LWE with continuous errors: `bᵢ = ⟨aᵢ, s⟩/q + eᵢ mod 1` with `eᵢ ∼ ν_α`, given by its first `p` binary digits
`⌊2^p bᵢ⌋`. -/
noncomputable def lweTorusAt {k : ℕ} (m q p : ℕ) [NeZero q] (α : ℝ) (s : Fin k → ZMod q) :
    PMF (Samples (ZMod q) (ZMod (2 ^ p)) m k) :=
  (iid ((uniformLaw (Fin k → ZMod q)).bind fun a =>
    (floorLaw (2 ^ p * α) (2 ^ p * ((a ⬝ᵥ s).val / q))).map fun b => (a, (b : ZMod (2 ^ p)))) m).map
      fun z => (.of fun i => (z i).1, fun i => (z i).2)

/-- The same with a uniform secret. Uniform samples have the law `uniformLaw (Samples (ZMod q) (ZMod (2 ^ p)) m k)`. -/
noncomputable def lweTorus (k m q p : ℕ) [NeZero q] (α : ℝ) : PMF (Samples (ZMod q) (ZMod (2 ^ p)) m k) :=
  (uniformLaw (Fin k → ZMod q)).bind (lweTorusAt m q p α)

end QL.Common

/-! ## Tests for decision LWE and their advantage -/

namespace QL.Common

/-- A stateless test for lists of `m` pairs in `ℤ_q^dimension × ℤ_q`. -/
abbrev LWETest (dimension m q : ℕ) : Type := Samples (ZMod q) (ZMod q) m dimension → PMF Bool

/-- The absolute difference of the probabilities with which the test accepts LWE samples with rounded Gaussian errors of
rate `α` and uniform pairs. -/
noncomputable def LWETest.advantage {dimension m q : ℕ} [NeZero q] (test : LWETest dimension m q) (α : ℝ) : ℝ :=
  Cryptography.testAdvantage test (lweRounded dimension m q α) (uniformLaw _)

end QL.Common
```

</details>

<details>
<summary>PaperDefs/Common/Programs.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/Common/Programs.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import CryptoDefs.Foundations
public import PaperDefs.Common.Probability
public import CryptoDefs.Problem
public import Mathlib.Probability.Distributions.Uniform

/-! # Programs of the machine: time, classes, oracles, solvers, reductions -/

@[expose] public section

/-! ## Words

Objects as inputs and outputs of a program. A program finds the string of its input in words of 64 bits and is told
some numbers, usually the number of these words; it writes a one and the string of its output. -/

namespace QL

open Crypto

variable {α β : Type} [Enc α] [Enc β]

/-- The input has `κ` words, so `64 κ` bits, and begins with the string of `x`. -/
def Gives (κ : ℕ) (input : List Word) (x : α) : Prop :=
  input.length = κ ∧ bitsOf x <+: List.ofFn fun i : Fin (64 * κ) => (wordsNum input).testBit i

/-- The string of `x`, filled up with zeros to whole words. -/
def wordsOf (x : α) : List Word := toWords (BitVec.ofFnLE fun i : Fin (bitSize x) => (bitsOf x)[i])

/-- The word `r` begins with the string of `y`. -/
def Common.Holds {m : ℕ} (r : BitVec m) (y : α) : Prop := bitsOf y <+: bitList r

/-- The result `r` begins with a one and the string of the output `y`. -/
def Says {m : ℕ} (r : BitVec m) (y : β) : Prop := true :: bitsOf y <+: bitList r

/-- Told `ps`, the classical program `P` writes `y` within `N` steps. -/
def Prints (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (N : ℕ) (y : β) : Prop :=
  P.classical ∧ Says (P.result Arity.empty nofun ps input N N) y

namespace Common

open Classical in
/-- The object that the bits spell after a leading one; it is unique if objects are determined by their trees. -/
noncomputable def reading {γ : Type} [Enc γ] (l : List Bool) : Option γ :=
  if h : ∃ y, true :: bitsOf y <+: l then some h.choose else none

end Common

end QL

/-! ## Steps

Runs of a classical program, and its time and memory on a given input. Steps and memory (in words of 64 bits) are
those of the machine; they include the text of the program. Memory counts the cells that differ from the input, the
registers, also those of subprograms in progress, and a record for each call in progress. -/

namespace QL

open Crypto

/-- The configuration from which `Prog.run` starts: `P` at its first instruction, told `ps` and given `input`, with no
exchange and no qubit. -/
noncomputable abbrev _root_.Crypto.Prog.atStart {Ω Ξ : Type} {ar : Arity Ω Ξ} (P : Prog Ω Ξ) (ps : List ℕ)
    (input : List Word) : Prog.Cfg Ω Ξ (Transcript ar) :=
  .start P ps input []

section

variable {Ω : Type} {ar : Arity Ω Empty} {m : ℕ}

/-- The end of a branch, with `m` bits of output. -/
abbrev RunOutcome (ar : Arity Ω Empty) (m : ℕ) : Type := Prog.Outcome Ω Empty (Transcript ar) m

variable [DecidableEq Ω] (P : Prog Ω Empty) (ps : List ℕ) (T : ℕ) (input : List Word)

/-- The branches within `T` steps when `O` gives the answers. -/
noncomputable def runsWith (O : Oracle ar) (m : ℕ) : List (RunOutcome ar m) := P.run ar O nofun ps T input m

variable (ar)

/-- The program is classical; whatever the answers are, it halts within `T` steps. -/
def HaltsWith : Prop := P.classical ∧ ∀ O : Oracle ar, ∀ r ∈ runsWith P ps T input O 0, r.halted ∧ r.cost ≤ T

end

variable {α β : Type} [Enc α] [Enc β]

/-- `P` is classical; whatever the oracles answer, it halts on `x` within `T` steps and `space` words of memory
with an output that is `ok`. It is `told` the number of words of `x`, unless a statement says otherwise. Memory never
exceeds the steps, so `space` is named only where a statement bounds it below the time. -/
def TimeWithOracles {Ω : Type} [DecidableEq Ω] (ar : Arity Ω Empty) (P : Prog Ω Empty) (x : α) (T : ℝ) (ok : β → Prop)
    (told : List ℕ := [(wordsOf x).length]) (space : ℝ := T) : Prop :=
  P.classical ∧ ∃ N : ℕ, ∀ O : Oracle ar, ∀ r ∈ runsWith P told N (wordsOf x) O N,
    r.halted ∧ r.cost ≤ T ∧ r.space ≤ space ∧ ∃ y, ok y ∧ Says r.out y

/-- Deterministic programs: no coin and no oracle. -/
abbrev DeterministicTime (P : Prog Empty Empty) (x : α) (T : ℝ) (good : β → Prop) (space : ℝ := T) : Prop :=
  TimeWithOracles .empty P x T good (space := space)

end QL

/-! ## Deterministic polynomial time -/

namespace QL

open Crypto

section

variable {α β : Type} [Enc α] [Enc β]

/-- Told `κ`, the classical program `V` halts within `(64 κ)^C` steps on every input. -/
def PolyTime (V : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ κ, 1 ≤ κ → ∀ input, HaltsWith .empty V [κ] ((64 * κ) ^ C) input

/-- Given `x` in any number `κ` of words, `V` writes `y` within `(64 κ)^C` steps. -/
def Maps (V : Prog Empty Empty) (C : ℕ) (x : α) (y : β) : Prop :=
  ∀ κ input, Gives κ input x → Prints V [κ] input ((64 * κ) ^ C) y

end

section

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]

/-- The program `V` computes `f i` from `x i`, for all `i`, in time `n^C` on inputs of `n` bits. -/
def FPBy (V : Prog Empty Empty) (C : ℕ) (x : ∀ i, α i) (f : ∀ i, β i) : Prop := PolyTime V C ∧ ∀ i, Maps V C (x i) (f i)

/-- `f i` is computed from `x i` in polynomial time. -/
def FP (x : ∀ i, α i) (f : ∀ i, β i) : Prop := ∃ V C, FPBy V C x f

end

end QL

/-! ## Probabilistic polynomial time

A probabilistic algorithm is a deterministic one that reads a random tape. -/

namespace QL.Cryptography

open Crypto

/-- Bit strings. -/
abbrev BitSequence : Type := List Bool

/-- A fair bit. -/
noncomputable def fair : PMF Bool := PMF.uniformOfFintype Bool

/-- `n` fair bits: the uniform law on the strings of length `n`. -/
noncomputable def coins : ℕ → PMF BitSequence
  | 0 => .pure []
  | n + 1 => fair.bind fun b => (coins n).map (b :: ·)

/-- The polynomial `(β + 1)^c` in the number `β` of bits of `x`. -/
def polyIn {α : Type} [Enc α] (c : ℕ) (x : α) : ℕ := ((bitsOf x).length + 1) ^ c

section

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]

/-- On the input `x i` and a random tape of `(|x i| + 1)^c` bits, the polynomial-time program `V` has an output of law
`K i`. -/
def PPTBy (V : Prog Empty Empty) (C c : ℕ) (x : ∀ i, α i) (K : ∀ i, PMF (β i)) : Prop :=
  ∃ f : ∀ i, BitSequence → β i,
    FPBy V C (ι := Σ i, {r : BitSequence // r.length = polyIn c (x i)}) (fun p => (x p.1, p.2.1))
      (fun p => f p.1 p.2.1) ∧ ∀ i, K i = (coins (polyIn c (x i))).map (f i)

/-- A probabilistic polynomial-time algorithm whose output on `x i` has the law `K i`. All probabilities of such a law
are dyadic. -/
def PPT (x : ∀ i, α i) (K : ∀ i, PMF (β i)) : Prop := ∃ V C c, PPTBy V C c x K

end

/-- `f n x` is sampled from `1^n` and `x` in probabilistic polynomial time. -/
abbrev PPTInParameter {X Y : ℕ → Type} [∀ n, Enc (X n)] [∀ n, Enc (Y n)] (f : ∀ n, X n → PMF (Y n)) : Prop :=
  PPT (ι := Σ n, X n) (fun p => (unary p.1, p.2)) fun p => f p.1 p.2

end QL.Cryptography

/-! ## The classes P, NP and coNP of promise problems -/

namespace QL.Promise

variable {α : Type} (A : Promise α)

/-- `R` is the problem on pairs `(x, w)` that is left when a witness `w` of at most `(|x| + 2)^c` bits is guessed. -/
def Guesses [Enc α] (R : Promise (α × List Bool)) (c : ℕ) : Prop :=
  (∀ x, A.yes x → ∃ w, w.length ≤ (bitSize x + 2) ^ c ∧ R.yes (x, w)) ∧
    ∀ x, A.no x → ∀ w, w.length ≤ (bitSize x + 2) ^ c → R.no (x, w)

variable [Enc α]

/-- Deterministic polynomial time. -/
def InP : Prop := ∃ f : A.Instances → Bool, FP (fun x => x.1) f ∧ ∀ x, A.Answer x.1 (f x)

/-- Nondeterministic polynomial time. -/
def InNP : Prop := ∃ R c, A.Guesses R c ∧ R.InP

/-- The complement is in NP. -/
def InCoNP : Prop := A.complement.InNP

/-- The language of the strings `code x` of the objects `x` in `A`. -/
def language {ι : Type} (code : ι → List Bool) (A : ι → Prop) : Promise (List Bool) :=
  ofLanguage fun s => ∃ x, A x ∧ s = code x

end QL.Promise

/-! ## Quantum runs

Runs of a program without oracle, which may use qubits: branches, probabilities of outputs, time. -/

namespace QL

open Crypto

/-- The branches of `A`, told `ps`, in the time `T`, with `m` bits of output. -/
noncomputable def runs (A : Prog Empty Empty) (ps : List ℕ) (T : ℕ) (input : List Word) (m : ℕ) :
    List (Prog.Outcome Empty Empty (Transcript Arity.empty) m) :=
  A.run Arity.empty nofun nofun ps T input m

open scoped Classical in
/-- The probability of a `good` output: the total weight of the branches that have one. -/
noncomputable def outputWeight (A : Prog Empty Empty) (ps : List ℕ) (T : ℕ) (input : List Word) {m : ℕ}
    (good : BitVec m → Prop) : ℝ :=
  Prog.haltedPayoff (fun r => if good r.out then 1 else 0) (runs A ps T input m)

section

variable (A : Prog Empty Empty) (ps : List ℕ) (input : List Word)

/-- On `input` the machine never holds more than `s` qubits. -/
def QubitsOn (s : ℝ) : Prop :=
  ∀ fuel, ∀ r ∈ Prog.exec Arity.empty nofun nofun fuel (A.atStart ps input), r.1.bank.W ≤ s

/-- On `input` every branch halts within `T` steps. -/
def HaltsOn (T : ℕ) : Prop := ∀ r ∈ runs A ps T input 0, r.halted ∧ r.cost ≤ T

/-- At most `N` steps and `s` qubits; the probabilities of the sets of outputs satisfy `Φ`. -/
def Within (N s : ℝ) {m : ℕ} (Φ : ((BitVec m → Prop) → ℝ) → Prop) : Prop :=
  QubitsOn A ps input s ∧ ∃ T : ℕ, T ≤ N ∧ HaltsOn A ps input T ∧ Φ (outputWeight A ps T input)

end

variable {α β : Type} [Enc α] [Enc β]

/-- Quantum programs, without coin and oracle: on every branch `P` halts on `x` within `T` steps and holds at most `T`
qubits, and its output is `good` with probability at least `p`. -/
def QuantumTime (P : Prog Empty Empty) (x : α) (T : ℝ) (good : β → Prop) (p : ℝ) : Prop :=
  ∃ m, Within P [(wordsOf x).length] (wordsOf x) T T fun pr : (BitVec m → Prop) → ℝ =>
    p ≤ pr fun r => ∃ y, good y ∧ Says r y

end QL

/-! ## Queries

Programs with a coin (name `none`) and one oracle (name `some none`), in time polynomial in the length of the input
and in a number `u`. The input stands at the beginning of `κ` words; the program is told `κ` and `u`. Queries and
answers are words of a fixed number `W` of bits: a query is the beginning of its word, the rest is zero. Each statement
says what `u` is; mostly it is a formula in the parameters that the program is given. -/

namespace QL

open Crypto

/-- The oracle and the coin. At the end `r` of a run, `r.side.log` lists the coin tosses and `r.side.base.log` the calls
of the oracle, as pairs (query, answer), the latest first. -/
abbrev oracleAndCoin (W : ℕ) : Arity (Adjoin (Adjoin Empty)) Empty := (Arity.empty.adjoin ⟨W, W, 1⟩).withCoin

/-- Programs with a coin and an oracle. -/
abbrev OracleProgram : Type 1 := Prog (Adjoin (Adjoin Empty)) Empty

namespace Common

variable {I : Type} [Enc I] {W : ℕ}

/-- The word `q` is the query `x`. -/
def IsQuery (q : BitVec W) (x : I) : Prop := (bitsOf x).length ≤ W ∧ q = word W (bitsOf x)

/-- The words in `log` are queries, and their list (the latest first) is in `E`. -/
def QueriesIn (E : List I → Prop) (log : List (BitVec W × BitVec W)) : Prop :=
  ∃ l, List.Forall₂ (fun e y => IsQuery e.1 y) log l ∧ E l

/-- A program with the exponents of its bounds: a power of `κ + u + 2` for the words of queries, answers and output,
and a power of `64 κ + u + 2` for the steps. -/
structure Bounded (Ω : Type) : Type 1 where
  prog : Prog Ω Empty
  (widthExponent timeExponent : ℕ)

/-- The number of bits of queries, answers and output. -/
def Bounded.width {Ω : Type} (P : Bounded Ω) (κ u : ℕ) : ℕ := 64 * (κ + u + 2) ^ P.widthExponent

/-- The bound for the steps. -/
def Bounded.time {Ω : Type} (P : Bounded Ω) (κ u : ℕ) : ℕ := (64 * κ + u + 2) ^ P.timeExponent

/-- Classical programs with a coin and an oracle. -/
abbrev PolyOracleProgram : Type 1 := Bounded (Adjoin (Adjoin Empty))

end Common

end QL

/-! ### Non-adaptive queries -/

namespace QL.Common

/-- The queries do not depend on the answers: two runs on `x`, with any two oracles, make the same queries if the coins
of one are the first coins of the other. (`side.log` lists the coins and `side.base.log` the queries, the latest first;
a run of weight zero does not occur.) -/
def PolyOracleProgram.IgnoresAnswers {Input : Type} [Enc Input] (P : PolyOracleProgram) (u : ℕ) (x : Input) : Prop :=
  ∀ κ input, Gives κ input x → ∀ O O' : Crypto.Oracle (oracleAndCoin (P.width κ u)),
    let runs (O : Crypto.Oracle _) := runsWith P.prog [κ, u] (P.time κ u) input O (P.width κ u)
    ∀ r ∈ runs O, ∀ r' ∈ runs O', r.weight ≠ 0 → r'.weight ≠ 0 →
      r.side.log.map (·.2) <:+ r'.side.log.map (·.2) → r.side.base.log.map (·.1) = r'.side.base.log.map (·.1)

end QL.Common

/-! ## Oracle laws

Oracles whose answers are drawn from laws that may depend on all that precedes. -/

namespace QL

open Crypto Filter Topology
open scoped ENNReal

section

variable {Ω : Type} {ar : Arity Ω Empty} {m : ℕ}

/-- The law of the answer of each oracle to a query, after given exchanges. -/
abbrev OracleLaw (ar : Arity Ω Empty) : Type :=
  Transcript ar → ∀ o, BitVec (ar.inLen o) → PMF (BitVec (ar.outLen o))

/-- The probability of the answers in a list of exchanges, the latest first. -/
noncomputable def OracleLaw.chance (K : OracleLaw ar) : Transcript ar → ℝ≥0∞
  | [] => 1
  | ⟨o, q, a⟩ :: t => K.chance t * K t o q a

/-- The coin returns a uniform word; the other oracles answer as `K` says. -/
noncomputable def OracleLaw.withCoin
    (K : Transcript ar.withCoin → ∀ o, BitVec (ar.inLen o) → PMF (BitVec (ar.outLen o))) : OracleLaw ar.withCoin
  | _, none, _ => PMF.uniformOfFintype Word
  | t, some o, q => K t o q

variable [DecidableEq Ω] (K : OracleLaw ar) (P : Prog Ω Empty) (ps : List ℕ) (T : ℕ) (input : List Word)

open Classical in
/-- The mean of `f` over the runs that halt within `T` steps, by the lists `t` of exchanges and their probabilities:
for a classical program each list fixes a run. It is `0` for other programs. -/
noncomputable def OracleLaw.mean (f : RunOutcome ar m → ℝ≥0∞) : ℝ≥0∞ :=
  if P.classical then ∑' t, K.chance t * ⨆ O, ((runsWith P ps T input O m).map fun r =>
    if r.side = t then .ofReal r.weight * f r else 0).sum else 0

open Classical in
/-- The probability of halting within `T` steps with an end in `A`. -/
noncomputable def OracleLaw.prob (A : RunOutcome ar m → Prop) : ℝ≥0∞ :=
  K.mean P ps T input fun r => if A r then 1 else 0

/-- The program halts with probability one. -/
def OracleLaw.Terminates : Prop := Tendsto (fun T => K.prob (m := 0) P ps T input ⊤) atTop (𝓝 1)

end

/-- The law of the answer of the oracle to a query after given exchanges. -/
abbrev AnswerLaw (W : ℕ) : Type := Transcript (oracleAndCoin W) → BitVec W → PMF (BitVec W)

variable {W : ℕ}

/-- The fair coin and the oracle `κ`. -/
noncomputable def AnswerLaw.law (κ : AnswerLaw W) : OracleLaw (oracleAndCoin W) := .withCoin fun | t, none => κ t

namespace Common

variable {I : Type} {O : I → Type}

/-- For each query, the laws that the answer may have (`none`: an answer that cannot be read). -/
abbrev OracleClass (I : Type) (O : I → Type) : Type := ∀ x, Set (PMF (Option (O x)))

/-- Every query has an answer: an oracle of `L` exists. -/
class OracleClass.Total (L : OracleClass I O) : Prop where
  nonempty : ∀ x, (L x).Nonempty

end Common

end QL

/-! ## Programs with oracles

Classical programs that ask a randomized oracle. An answer is read up to the width `W` of the words. -/

namespace QL.Common

open Crypto
open scoped ENNReal

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] {W : ℕ}

/-- The algorithm `D`, which always answers, as an oracle. -/
def asOracle {X Y : Type} (D : X → PMF Y) : OracleClass X fun _ => Y := fun x => {(D x).map some}

/-- After every history, the law of the answer to `x` is one of `L x`, as far as answers fit into `W` bits. -/
def Obeys (K : AnswerLaw W) (L : OracleClass I O) : Prop :=
  ∀ t q x, IsQuery q x → ∃ μ ∈ L x, ∀ y : O x, (bitsOf y).length ≤ W →
  (K t q).toOuterMeasure {a | Holds a y} = μ (some y)

section

variable (P : PolyOracleProgram) (u : ℕ) (x : α)

/-- Told `u` and given `x`, the classical algorithm `P` runs in time polynomial in `u` and the length of the input, for
every oracle. -/
abbrev PolyOracleProgram.Halts : Prop :=
  ∀ κ input, Gives κ input x → HaltsWith (oracleAndCoin (P.width κ u)) P.prog [κ, u] (P.time κ u) input

/-- The probability that `P`, told `u` and given `input`, halts in time with an end in `A` when the oracle is `K`. -/
noncomputable def PolyOracleProgram.prob {κ : ℕ} (input : List Word) (K : AnswerLaw (P.width κ u))
    (A : RunOutcome (oracleAndCoin (P.width κ u)) (P.width κ u) → Prop) : ℝ≥0∞ :=
  K.law.prob P.prog [κ, u] (P.time κ u) input A

/-- Told `u` and given `x`, with an oracle of `L`, `P` halts in time with the list of its queries in `E`, with
probability one. -/
def PolyOracleProgram.Asks (L : OracleClass I O) (E : List I → Prop) : Prop :=
  ∀ κ input, Gives κ input x → ∀ K : AnswerLaw (P.width κ u), Obeys K L →
    P.prob u input K (fun r => QueriesIn E r.side.base.log) = 1

/-- Told `u` and given `x`, with an oracle of `𝒦`, the law `μ` of the output of `P` (`none`: no output) satisfies
`Φ`. -/
def PolyOracleProgram.Outputs (𝒦 : ∀ {W}, AnswerLaw W → Prop) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∀ κ input, Gives κ input x → ∀ K : AnswerLaw (P.width κ u), 𝒦 K →
    ∃ μ, Φ μ ∧ ∀ y, P.prob u input K (Says ·.out y) = μ (some y)

/-- `P` halts in time. Each query has a law in `L`, so oracles of `L` exist if queries and answers are determined by
their trees; with each of them it makes at most `Q` queries, all `ok`, and the law of its output satisfies `Φ`. -/
structure PolyOracleProgram.Runs (L : OracleClass I O) (ok : I → Prop) (Q : ℕ∞) (Φ : PMF (Option γ) → Prop) : Prop where
  halts : P.Halts u x
  total : L.Total
  calls : P.Asks u x L fun l => l.length ≤ Q ∧ ∀ y ∈ l, ok y
  output : P.Outputs u x (Obeys · L) Φ

/-- With an oracle of `L`, the prices `p` of the queries add up to at most `Q`. -/
def PolyOracleProgram.Spends (L : OracleClass I O) (p : I → ℕ) (Q : ℕ) : Prop := P.Asks u x L fun l => (l.map p).sum ≤ Q

end

end QL.Common

/-! ## Queries and answers bit by bit

Such programs need not know how long an answer may be.

The oracle takes one machine word (64 bits) and returns one word; a word holds a bit or none (`Letter.bit`). The
program sends the string of its query, one bit a call. Then it calls with no bit, and each such call fetches the next
bit of the string of the answer; a reply without a bit ends the answer. The calls so far are a list of pairs (word
sent, word returned), the latest first. `L` gives for each query the laws that its answer may have. -/

namespace QL.Common.Letter

open Crypto

variable {I α : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α]

open Classical in
/-- The object whose string is `l`, if there is one; it is unique if objects are determined by their trees. -/
noncomputable def read (l : List Bool) : Option α := if h : ∃ y : α, bitsOf y = l then some h.choose else none

open Classical in
/-- The bit in a word. -/
noncomputable def bit (a : Word) : Option Bool :=
  if Holds a (some true) then some true else if Holds a (some false) then some false else none

/-- The bits that have been sent and fetched since the last message ended; the latest call is the first in the list. -/
noncomputable def pending : List (Word × Word) → List Bool × List Bool
  | [] => ([], [])
  | e :: log => (bit e.1).elim ((bit e.2).elim ([], []) fun b => ((pending log).1, (pending log).2 ++ [b]))
      fun b => ((pending log).1 ++ [b], [])

/-- Each answer to a query `x` has at most `u x` bits, and when it ends it is possible for a law in `L x`. -/
def AnswersFit (L : OracleClass I O) (u : I → ℕ) (log : List (Word × Word)) : Prop :=
  ∀ e earlier x, e :: earlier <:+ log → bit e.1 = none → (pending earlier).1 = bitsOf x →
    (bit e.2).elim (∃ μ ∈ L x, read (pending earlier).2 ∈ μ.support) fun _ => (pending earlier).2.length < u x

/-- Whenever a bit is fetched, the bits that have been sent spell a query that is `ok`. -/
def QueriesSpelled (ok : I → Prop) (log : List (Word × Word)) : Prop :=
  ∀ e earlier, e :: earlier <:+ log → bit e.1 = none → ∃ y, ok y ∧ (pending earlier).1 = bitsOf y

open Classical in
/-- The queries of a run: the bits that have been sent at each call that begins an answer, the latest first. -/
noncomputable def queriesMade : List (Word × Word) → List (List Bool)
  | [] => []
  | e :: log => (if bit e.1 = none ∧ (pending log).2 = [] then [(pending log).1] else []) ++ queriesMade log

end QL.Common.Letter

/-! ### Randomized oracles that answer bit by bit -/

namespace QL.Common.Letter

open Crypto
open scoped ENNReal

variable {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)]

/-- The probability that calls that fetch, after the exchanges `t`, return the given bits and then the end. -/
noncomputable def answerProbability (K : AnswerLaw 64) : Transcript (oracleAndCoin 64) → List Bool → ℝ≥0∞
  | t, [] => (K t (word 64 (bitsOf (none : Option Bool)))).toOuterMeasure {a | bit a = none}
  | t, b :: l => ∑' a, K t (word 64 (bitsOf (none : Option Bool))) a *
      if bit a = some b then answerProbability K (⟨some none, word 64 (bitsOf (none : Option Bool)), a⟩ :: t) l else 0

/-- In every history that can occur, the answers that have ended are possible for `L`, also where a caller breaks a
message off. After every history, the answer to `x` ends with probability one, and its law is one of `L x`. -/
def AnswersByLetters (K : AnswerLaw 64) (L : OracleClass I O) : Prop :=
  (∀ t, K.law.chance t ≠ 0 → ∃ u, AnswersFit L (fun _ => u) t.base.log) ∧ ∀ t x, pending t.base.log = (bitsOf x, []) →
    ∑' l, answerProbability K t l = 1 ∧ ∃ μ ∈ L x, ∀ y, answerProbability K t (bitsOf y) = μ (some y)

end QL.Common.Letter

/-! ## Solvers

Randomized functions without state as solvers; `none` is an answer that cannot be read. A test always answers: it is
a function `X → PMF Bool` (`Common/Probability`). -/

namespace QL.Common

/-- A randomized function: the law of the answer to each query. -/
abbrev RandomFunction (I : Type) (O : I → Type) : Type := ∀ x, PMF (Option (O x))

variable {I : Type} {O : I → Type}

/-- The probability that an answer with the law `μ` is a solution of `x`. -/
noncomputable def Search.wins (A : Search I O) (x : I) (μ : PMF (Option (O x))) : ℝ :=
  μ.prob {o | ∃ y ∈ o, A.IsSolution x y}

/-- `𝒪` answers every instance of `A` by a solution with probability at least `p` (a solver: `p = 2/3`). -/
def RandomFunction.Solves (𝒪 : RandomFunction I O) (A : Search I O) (p : ℝ) : Prop :=
  ∀ x, A.IsInstance x → p ≤ A.wins x (𝒪 x)

/-- Some oracle solves `A` with probability `p`, and `Φ` holds of every such oracle. -/
def Search.ForSolvers (A : Search I O) (p : ℝ) (Φ : RandomFunction I O → Prop) : Prop :=
  (∃ 𝒪 : RandomFunction I O, 𝒪.Solves A p) ∧ ∀ 𝒪 : RandomFunction I O, 𝒪.Solves A p → Φ 𝒪

/-- The success probability on random instances with the law `ν`. -/
noncomputable def RandomFunction.success (𝒪 : RandomFunction I O) (A : Search I O) (ν : PMF I) : ℝ :=
  (ν.bind fun x => (𝒪 x).map (⟨x, ·⟩ : _ → Σ x, Option (O x))).prob {z | ∃ y ∈ z.2, A.IsSolution z.1 y}

/-- The test that `𝒪` gives: an answer that cannot be read counts as `0`. -/
noncomputable def RandomFunction.test (𝒪 : RandomFunction I fun _ => Bool) (x : I) : PMF Bool :=
  (𝒪 x).map (·.getD false)

/-- The probability that `𝒪` returns the secret, for a secret of law `σ` and instances of law `ν s`. -/
noncomputable def RandomFunction.finds {I S : Type} (𝒪 : RandomFunction I fun _ => S) (σ : PMF S) (ν : S → PMF I) : ℝ :=
  (σ.bind fun s => ((ν s).bind 𝒪).map (s, ·)).prob {z | z.2 = some z.1}

end QL.Common

/-! ## Randomized functions as oracles; reductions between search problems -/

namespace QL.Common

variable {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)]

/-- The stateless oracle `𝒪`. -/
def RandomFunction.spec (𝒪 : RandomFunction I O) : OracleClass I O := fun x => {𝒪 x}

variable {I' : Type} {O' : I' → Type} [Enc I'] [∀ x, Enc (O' x)] {β : Type} [Enc β] in
/-- Given the parameters `a` and an instance of `A`, and any stateless oracle that solves `B` (probability `2/3`;
there is one), `P` solves `A` with probability at least `p`. -/
def PolyOracleProgram.Reduces (P : PolyOracleProgram) (u : ℕ) (a : β) (A : Search I O) (B : Search I' O')
    (p : ℝ) : Prop :=
  B.ForSolvers (2 / 3) fun 𝒪 => ∀ x, A.IsInstance x → P.Runs u (a, x) 𝒪.spec ⊤ ⊤ fun μ => p ≤ A.wins x μ

end QL.Common
```

</details>

<details>
<summary>PaperDefs/P01/Cases.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Cases.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Blocks
public import CryptoDefs.Foundations
public import CryptoDefs.Problem
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Map
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.DeriveFintype

/-! # Paper 1: cases of the main theorems, with numbers of fixed width

Eight short statements. Each names a problem, a time and a probability of success, and says that one quantum program
achieves them. The first four follow from printed theorems, and the text before each names the full statement. The
other four add Module-LWE with square matrices and make a paragraph of Section 12.5 concrete.

The file reads the machine and Mathlib only. It defines how numbers are written, then the problems and the schemes;
the statements stand at the end. Differences from the print: `docs/departures.md`. -/

@[expose] public section

/-! ## Numbers of fixed width

How the problems write matrices, and the words in which the statements speak of programs and times.

### Integer matrices in memory

An entry takes `κ` machine words (`64 κ` bits, two's complement, low word first), and entries stand row after row. An
element of `ℤ[X]/(Xⁿ + 1)` is its row of `n` coefficients. -/

namespace QL.Minimal

open Crypto

/-- The words of `M`; exact if every entry lies in `[-2^(64 κ - 1), 2^(64 κ - 1))`. -/
def write (κ : ℕ) {r c : ℕ} (M : Fin r → Fin c → ℤ) : List Word :=
  toWords (pack fun i : Fin (r * c) => BitVec.ofInt (wordBits * κ) (M i.divNat i.modNat))

/-- The matrix that `x` spells: entry `(i, j)` is block `c i + j`. -/
def read (κ : ℕ) {r c : ℕ} (x : BitVec (wordBits * κ * (r * c))) (i : Fin r) (j : Fin c) : ℤ :=
  (blocks x (finProdFinEquiv (i, j))).toInt

/-- The product in `ℤ[X]/(Xⁿ + 1)`; the index `t - i` is taken modulo `n`. -/
def negacyclic {n : ℕ} (f g : Fin n → ℤ) (t : Fin n) : ℤ :=
  ∑ i, if i ≤ t then f i * g (t - i) else -(f i * g (t - i))

/-- The product `A v` of a matrix with coefficients in `[0, q)` and a vector, over `ℤ[X]/(Xⁿ + 1)`. -/
def negacyclicMulVec {n q d k : ℕ} (A : Fin d → Fin k → Fin n → Fin q) (v : Fin k → Fin n → ℤ) (i : Fin d)
    (t : Fin n) : ℤ :=
  ∑ j, negacyclic (fun u => (A i j u : ℕ)) (v j) t

/-- The words of `q` and then of `A`, entry after entry, with `κ` words a number. -/
def writeModulusAndMatrix (κ : ℕ) {n q d k : ℕ} (A : Fin d → Fin k → Fin n → Fin q) : List Word :=
  write κ (fun _ _ : Fin 1 => q) ++ write κ fun (row : Fin (d * k)) t => (A row.divNat row.modNat t : ℕ)

end QL.Minimal

/-! ### Programs and times -/

namespace QL.Minimal

open Crypto

/-- A program of the machine with gates, measurements and coins, and no oracle. -/
abbrev QuantumProgram : Type 1 := Prog (Adjoin Empty) Empty

/-- «For all `n = 2^a` with `a` large enough». -/
def largePowersOfTwo : Filter ℕ := Filter.atTop.map (2 ^ ·)

/-- «For all `x` but at most this fraction of them». -/
def ForAllButFraction (fraction : ℝ) {α : Type} [Fintype α] (holds : α → Prop) : Prop :=
  Nat.card {x // ¬holds x} ≤ fraction * Fintype.card α

namespace QuantumProgram

variable (program : QuantumProgram) (problem : Problem Empty Empty) (told : List ℕ) (time : ℕ)

/-- Told these numbers, the program wins on every instance within `time` steps with probability at least `2/3`, over its
coins and its measurements. A run starts on no qubit, and a qubit costs a step when it is taken. -/
def SolvesEveryInstance : Prop := ∀ x, 2 / 3 ≤ problem.successProb program told time x

/-- The same on all instances but at most this fraction of them. -/
def SolvesAllInstancesButFraction [Fintype problem.Inst] (fraction : ℝ) : Prop :=
  ForAllButFraction fraction fun x => 2 / 3 ≤ problem.successProb program told time x

end QuantumProgram

end QL.Minimal

/-! ## The lattice problems

### Rotations of `ℤ^m`; vectors of norm one, from the Gram matrix alone -/

namespace QL.Minimal

open Crypto Matrix

/-- The number of bits of a square matrix with `entryWords` machine words an entry. -/
abbrev squareBits (rank entryWords : ℕ) : ℕ := wordBits * entryWords * (rank * rank)

/-- The square integer matrix that `x` spells. -/
abbrev squareMatrix {rank entryWords : ℕ} (x : BitVec (squareBits rank entryWords)) : Matrix (Fin rank) (Fin rank) ℤ :=
  of (read entryWords x)

open Classical in
/-- The lattice isomorphism problem for `ℤ^m`, `m = rank`: given `G = Bᵀ B` with `B ∈ GL_m(ℤ)`, find `U ∈ GL_m(ℤ)` with
`Uᵀ G U = 1`. An entry of `U` has `β ^ outputDegree` words, where `β` is the number of bits of `G`. -/
noncomputable def orthonormalBasisOfRotation (rank entryWords outputDegree : ℕ) : Problem Empty Empty where
  ar := .empty
  Inst := {G : BitVec (squareBits rank entryWords) // ∃ B, IsUnit B ∧ squareMatrix G = Bᵀ * B}
  input G := toWords G.1
  oracle _ := nofun
  outLen := squareBits rank (squareBits rank entryWords ^ outputDegree)
  score G _ U := winScore (IsUnit (squareMatrix U) ∧ (squareMatrix U)ᵀ * squareMatrix G.1 * squareMatrix U = 1)

/-- The Gram matrix `G` of a basis of an integral lattice; each entry fits in `entryWords` machine words. -/
structure GramMatrix (rank entryWords : ℕ) : Type where
  G : Matrix (Fin rank) (Fin rank) ℤ
  posDef : (G.map (↑) : Matrix (Fin rank) (Fin rank) ℚ).PosDef
  fits : ∀ i j, |G i j| < 2 ^ (wordBits * entryWords - 1)

/-- The number of bits in which a Gram matrix is written. -/
def gramMatrixBits (rank entryWords : ℕ) : ℕ := wordBits * entryWords * rank ^ 2

open Classical in
/-- The problem: given `G`, write `rank` vectors as the rows of `Y`, with `gramMatrixBits ^ outputDegree` words an
entry, among which every `v ∈ ℤ^rank` with `vᵀ G v = 1` occurs up to sign. -/
noncomputable def unitVectorsFromGramMatrix (rank entryWords outputDegree : ℕ) : Problem Empty Empty where
  ar := .empty
  Inst := GramMatrix rank entryWords
  input x := write entryWords x.G
  oracle _ := nofun
  outLen := wordBits * gramMatrixBits rank entryWords ^ outputDegree * (rank * rank)
  score x _ Y := winScore (∀ v, v ⬝ᵥ x.G *ᵥ v = 1 → ∃ i, read _ Y i = v ∨ read _ Y i = -v)

end QL.Minimal

/-! ### Module-SIS; search Module-LWE with square matrices and bounded coefficients -/

namespace QL.Minimal

open Crypto

/-- `y ≠ 0`, `A y = 0` modulo `q`, and the Euclidean norm of all coefficients of `y` is at most `bound`. -/
def IsShortKernelVector {n rows columns q : ℕ} (A : Fin rows → Fin columns → Fin n → Fin q) (bound : ℝ)
    (y : Fin columns → Fin n → ℤ) : Prop :=
  y ≠ 0 ∧ (∀ i t, (q : ℤ) ∣ negacyclicMulVec A y i t) ∧ √(∑ j, ∑ t, (y j t : ℝ) ^ 2) ≤ bound

open Classical in
/-- Module-SIS over `R_q = ℤ_q[X]/(Xⁿ + 1)`. Instance: a matrix `A` over `R_q`. Input: `q` and `A`, with `n` words a
number. The output, the rows of `y` with `n + columns n` words a number, wins if `y` is a short vector of the kernel. -/
noncomputable abbrev moduleSIS (n rows columns q : ℕ) (bound : ℝ) : Problem Empty Empty where
  ar := .empty
  Inst := Fin rows → Fin columns → Fin n → Fin q
  input := writeModulusAndMatrix n
  oracle := nofun
  outLen := wordBits * (n + columns * n) * (columns * n)
  score A _ y := winScore (IsShortKernelVector A bound (read (n + columns * n) y))

/-- The bound `columns · n · q^(rows / columns)`. -/
noncomputable def normBound (n rows columns q : ℕ) : ℝ := columns * n * (q : ℝ) ^ (rows / columns : ℝ)

/-- Vectors of `rank` elements of `ℤ[X]/(Xⁿ + 1)` with coefficients in `[-noise, noise]`. -/
abbrev BoundedVector (n rank noise : ℕ) : Type := Fin rank → Fin n → Finset.Icc (-noise : ℤ) noise

/-- Search Module-LWE at a square matrix `A` over `R_q = ℤ_q[X]/(Xⁿ + 1)`. Instance: `s` and `e` with coefficients in
`[-noise, noise]`. Input: `q`, `A` and `A s + e mod q`, each number in `n` words. The output wins if it is `s`. -/
noncomputable abbrev moduleLWE {n rank q : ℕ} (A : Fin rank → Fin rank → Fin n → Fin q) (noise : ℕ) :
    Problem Empty Empty where
  ar := .empty
  Inst := BoundedVector n rank noise × BoundedVector n rank noise
  input := fun (s, e) =>
    writeModulusAndMatrix n A ++ write n fun i t => (negacyclicMulVec A (s · ·) i t + e i t) % q
  oracle := nofun
  outLen := wordBits * n * (rank * n)
  score := fun (s, _) _ y => winScore (∀ j t, read n y j t = s j t)

end QL.Minimal

/-! ### Search Module-LWE of any rank -/

namespace QL.Minimal.ModuleLWEGeneral

open Crypto Real

/-- The machine words of one coefficient: room for `q` and a sign bit. -/
def width (q : ℕ) : ℕ := bitLen q / wordBits + 1

/-- Search Module-LWE of rank `d` with `m` samples. An instance is `A ∈ R_q^(m×d)` and a seed for each coefficient of
`s` and `e`; the coefficient is `χ` of its seed. The input is `q`, `A` and `A s + e mod q`. The output is `1 + d`
rows. The first row is a mark (ones, so that an answer differs from the zero word, «failure») and does not count; the
output wins if the other rows are `s`. -/
noncomputable abbrev problem (n d m q : ℕ) {Seed : Type} (χ : Seed → ℤ) : Problem Empty Empty where
  ar := .empty
  Inst := (Fin m → Fin d → Fin n → Fin q) × (Fin d → Fin n → Seed) × (Fin m → Fin n → Seed)
  input := fun (A, s, e) => writeModulusAndMatrix (width q) A ++
    write (width q) fun i t => (negacyclicMulVec A (fun j u => χ (s j u)) i t + χ (e i t)) % q
  oracle := nofun
  outLen := wordBits * width q * ((1 + d) * n)
  score := fun (_, s, _) _ y => winScore (∀ j t, read (width q) y (j.natAdd 1) t = χ (s j t))

/-- The degree `n = 2^a`, the rank `d`, the number `m` of samples, the modulus `q`, and the widths `σ` and `B σ`. -/
structure Parameters : Type where
  (a d m q : ℕ)
  (σ B : ℝ)

namespace Parameters

variable (x : Parameters)

/-- The degree. -/
abbrev n : ℕ := 2 ^ x.a

/-- The rank of the lattice over the ring. -/
abbrev k : ℕ := x.d + x.m

/-- The hypotheses of Theorem 9.1 on the numbers. -/
structure Admissible : Prop where
  prime : x.q.Prime
  rank : 1 ≤ x.d
  samples : 1 ≤ x.m
  bound : 1 ≤ x.B
  largeModulus : 2 * (10 * (log x.n + 2)) ^ x.k ≤ (x.q : ℝ) ^ ((x.d * x.m : ℝ) / x.k)
  smallNoise : 3 * x.σ * √(x.k * x.n) ≤ (x.q : ℝ) ^ ((x.m : ℝ) / x.k)

/-- `|χ| ≤ B σ` and `𝔼 χ² ≤ σ²` for a uniform seed. -/
structure IsSampler {Seed : Type} [Fintype Seed] [Nonempty Seed] (χ : Seed → ℤ) : Prop where
  bounded : ∀ w, |(χ w : ℝ)| ≤ x.B * x.σ
  moment : Ex (uniform Seed) (fun w => (χ w : ℝ) ^ 2) ≤ x.σ ^ 2

/-- The numbers that the program is told. -/
def told : List ℕ := [x.n, width x.q, x.d, x.m]

/-- `2^(C (k² log n + k⁴)²) β^C`, where `β` is the number of bits of the input. -/
def time (C : ℕ) : ℕ :=
  2 ^ (C * (x.k ^ 2 * x.a + x.k ^ 4) ^ 2) * (wordBits * width x.q * (1 + x.m * x.d * x.n + x.m * x.n)) ^ C

/-- The bound of Theorem 9.1 for the fraction of bad instances. -/
noncomputable def badFraction : ℝ := 13 * (3 / 2) ^ x.k * log (2 * x.q) * exp (-x.n / (10 * x.B ^ 4))

end Parameters

end QL.Minimal.ModuleLWEGeneral

/-! ## Schemes like K-PKE, the encryption scheme inside ML-KEM (Section 12.5)

Polynomials are rows of coefficients. The matrix `A` is uniform and is given in full, and the bits of the sampler are
uniform, as when the hash functions of FIPS 203 are random oracles. -/

namespace QL.Minimal.MLKEMLike

open Crypto

/-! ### Keys -/

/-- The numbers of a parameter set of FIPS 203 other than the degree `n` and the modulus `q`. In the families
`dv` is taken literally; `du` only bounds the rounding step of `u`: `q / 2^uBits ≤ 3329 / 2^du`. -/
structure ParameterSet : Type where
  (rank η₁ η₂ du dv : ℕ)

/-- ML-KEM-512, ML-KEM-768, ML-KEM-1024. -/
def parameterSets : List ParameterSet := [⟨2, 3, 2, 10, 4⟩, ⟨3, 2, 2, 10, 4⟩, ⟨4, 2, 2, 11, 5⟩]

/-- Two strings of `η` bits. -/
structure SamplerBits (η : ℕ) : Type where
  (first second : Fin η → Bool)
deriving Fintype

/-- The centered binomial sample: the ones in the first string minus the ones in the second. -/
def centeredBinomial {η : ℕ} (bits : SamplerBits η) : ℤ :=
  ∑ j, (bits.first j).toInt - ∑ j, (bits.second j).toInt

/-- The randomness of key generation: `A` over `R_q = ℤ_q[X]/(Xⁿ + 1)`, and bits for each coefficient of `s`, `e`. -/
structure KeyCoins (p : ParameterSet) (n q : ℕ) : Type where
  A : Fin p.rank → Fin p.rank → Fin n → Fin q
  (secretBits errorBits : Fin p.rank → Fin n → SamplerBits p.η₁)
deriving Fintype

namespace KeyCoins

variable {p : ParameterSet} {n q : ℕ} (key : KeyCoins p n q)

/-- The secret key. -/
abbrev s (i : Fin p.rank) (j : Fin n) : ℤ := centeredBinomial (key.secretBits i j)

/-- The error in the public key. -/
abbrev e (i : Fin p.rank) (j : Fin n) : ℤ := centeredBinomial (key.errorBits i j)

/-- `t = A s + e mod q`. -/
abbrev t (i : Fin p.rank) (j : Fin n) : ℤ := (negacyclicMulVec key.A key.s i j + key.e i j) % q

/-- The public key: `q`, `A` and `t`, each number in `n` words. -/
abbrev publicKey : List Word := writeModulusAndMatrix n key.A ++ write n key.t

end KeyCoins

/-- Key recovery. Input: the public key. The output wins if it is the secret key `s`. -/
noncomputable abbrev keyRecovery (p : ParameterSet) (n q : ℕ) : Problem Empty Empty where
  ar := .empty
  Inst := KeyCoins p n q
  input key := key.publicKey
  oracle := nofun
  outLen := wordBits * n * (p.rank * n)
  score key _ y := winScore (∀ i j, read n y i j = key.s i j)

/-! ### Ciphertexts -/

/-- `Compress_d` of FIPS 203: `⌈(2^d / q) x⌋ mod 2^d`, halves rounded up. -/
def compress (q d : ℕ) (x : ℤ) : ℤ := round (2 ^ d * x / q : ℚ) % 2 ^ d

/-- `Decompress_1` of FIPS 203: `0` or `⌈q / 2⌋`. -/
def decompressBit (q : ℕ) (bit : Bool) : ℤ := if bit then round (q / 2 : ℚ) else 0

/-- The randomness of encryption: bits for each coefficient of `y`, `e₁`, `e₂`. -/
structure EncryptionCoins (p : ParameterSet) (n : ℕ) : Type where
  yBits : Fin p.rank → Fin n → SamplerBits p.η₁
  e₁Bits : Fin p.rank → Fin n → SamplerBits p.η₂
  e₂Bits : Fin n → SamplerBits p.η₂
deriving Fintype

namespace EncryptionCoins

variable {p : ParameterSet} {n q : ℕ} (coins : EncryptionCoins p n) (key : KeyCoins p n q)

/-- The secret of the encryption. -/
abbrev y (i : Fin p.rank) (j : Fin n) : ℤ := centeredBinomial (coins.yBits i j)

/-- The error in `u`. -/
abbrev e₁ (i : Fin p.rank) (j : Fin n) : ℤ := centeredBinomial (coins.e₁Bits i j)

/-- The error in `v`. -/
abbrev e₂ (j : Fin n) : ℤ := centeredBinomial (coins.e₂Bits j)

/-- `u = Compress(Aᵀ y + e₁)`, to `uBits` bits. -/
abbrev u (uBits : ℕ) (i : Fin p.rank) (j : Fin n) : ℤ :=
  compress q uBits (negacyclicMulVec (fun i i' => key.A i' i) coins.y i j + coins.e₁ i j)

/-- `v = Compress(tᵀ y + e₂ + Decompress_1(message))`, to `d_v` bits. -/
abbrev v (message : BitVec n) (j : Fin n) : ℤ :=
  compress q p.dv (∑ i, negacyclic (key.t i) (coins.y i) j + coins.e₂ j + decompressBit q message[j])

end EncryptionCoins

/-- Message recovery. Input: the public key, the number `uBits` and the ciphertext `(u, v)`, each number in `n` words.
The output, `n` bits, wins if it is the message. -/
noncomputable abbrev messageRecovery (p : ParameterSet) (n q uBits : ℕ) (message : BitVec n) : Problem Empty Empty where
  ar := .empty
  Inst := KeyCoins p n q × EncryptionCoins p n
  input := fun (key, coins) => key.publicKey ++ write n (fun _ _ : Fin 1 => uBits) ++
    write n (coins.u key uBits) ++ write n fun _ : Fin 1 => coins.v key message
  oracle := nofun
  outLen := n
  score _ _ output := winScore (output = message)

end QL.Minimal.MLKEMLike

/-! ## The keys of schemes like ML-DSA (Section 12.5)

Polynomials are rows of coefficients. The matrix `A` is uniform and is given in full, and the coefficients of `s₁`,
`s₂` are uniform, as when the hash functions of FIPS 204 are random oracles. -/

namespace QL.Minimal.MLDSALike

open Crypto

/-- The numbers of a parameter set of FIPS 204 that key generation reads, other than `n` and `q`. -/
structure ParameterSet : Type where
  (rows columns η : ℕ)

/-- ML-DSA-44, ML-DSA-65, ML-DSA-87. -/
def parameterSets : List ParameterSet := [⟨4, 4, 2⟩, ⟨6, 5, 4⟩, ⟨8, 7, 2⟩]

/-- The randomness of key generation: `A` over `R_q = ℤ_q[X]/(Xⁿ + 1)`, and `η - s₁`, `η - s₂` with coefficients in
`[0, 2 η]`. -/
structure KeyCoins (p : ParameterSet) (n q : ℕ) : Type where
  A : Fin p.rows → Fin p.columns → Fin n → Fin q
  first : Fin p.columns → Fin n → Fin (2 * p.η + 1)
  second : Fin p.rows → Fin n → Fin (2 * p.η + 1)
deriving Fintype

namespace KeyCoins

variable {p : ParameterSet} {n q : ℕ} (key : KeyCoins p n q)

/-- The secret. -/
abbrev s₁ (i : Fin p.columns) (j : Fin n) : ℤ := p.η - (key.first i j : ℕ)

/-- The error. -/
abbrev s₂ (i : Fin p.rows) (j : Fin n) : ℤ := p.η - (key.second i j : ℕ)

/-- `t = A s₁ + s₂ mod q`. -/
abbrev t (i : Fin p.rows) (j : Fin n) : ℤ := (negacyclicMulVec key.A key.s₁ i j + key.s₂ i j) % q

/-- The high part of Power2Round: `t = 2^13 t₁ + t₀` with `-2^12 < t₀ ≤ 2^12`. -/
abbrev t₁ (i : Fin p.rows) (j : Fin n) : ℤ := (key.t i j + 2 ^ 12 - 1) / 2 ^ 13

end KeyCoins

/-- Key recovery. Input: the public key `q`, `A`, `t₁`, each number in `n` words. The output wins if it is `s₁`. -/
noncomputable abbrev keyRecovery (p : ParameterSet) (n q : ℕ) : Problem Empty Empty where
  ar := .empty
  Inst := KeyCoins p n q
  input key := writeModulusAndMatrix n key.A ++ write n key.t₁
  oracle := nofun
  outLen := wordBits * n * (p.columns * n)
  score key _ y := winScore (∀ i j, read n y i j = key.s₁ i j)

end QL.Minimal.MLDSALike

namespace QL.Minimal

open Crypto

/-! ## Main theorems, in short cases

### Integral lattices

Rotations of `ℤ^m`: a consequence of Theorem 1.1 (`Theorem_1_1` in `PartOne`). -/

/-- One quantum program finds an orthonormal basis of every rotation of `ℤ^m`, given by a Gram matrix of `β` bits, for
every rank `m`, in time `2^(O(log² m)) β^(O(1))`. -/
-- Main statement QL.Minimal.RotationTheorem is cataloged above.

/-! Vectors of norm one, from the Gram matrix alone: a consequence of Theorem 31.1 (`Theorem_31_1` in `PartFive`). -/

/-- One quantum program writes `rank` rows among which, up to sign, are all vectors of norm one, for every integral
lattice of every rank, in time `2^(O(log² rank))` times a polynomial in the length of the input. -/
-- Main statement QL.Minimal.UnitVectorsFromGramTheorem is cataloged above.

/-! ### Module-SIS and Module-LWE

Module-SIS: a consequence of Theorem D (a) (`Theorem_Da` in `PartTwo`). -/

/-- One quantum program, told the degree and the shape of the matrix, finds a nonzero kernel vector of norm at most
`normBound` for every matrix in time `2^(O(columns⁸ log² n))`, for all shapes with more columns than rows, all powers
of two `n ≥ 32` and all moduli `q ≤ 2ⁿ` above the bound (so that `(q, 0, …, 0)` is no solution). -/
-- Main statement QL.Minimal.ModuleSISTheorem is cataloged above.

/-! Search Module-LWE of any rank: a consequence of Theorem 9.1 (`Theorem_9_1` in `PartTwo`), for coefficients with one
common law. -/

namespace ModuleLWEGeneral

/-- One program and one constant `C` for all admissible numbers and samplers: the program halts on every input within
`time C` steps and qubits, and it finds `s` with probability at least `(1 - badFraction) / 2`, over a uniform instance
and its own coins and measurements. -/
-- Main statement QL.Minimal.ModuleLWEGeneral.AllRanksTheorem is cataloged above.

end ModuleLWEGeneral

/-! ## Further theorems

### Search Module-LWE with square matrices and bounded coefficients

By the algorithm of Theorem C (a) and Proposition 12.7. The sentence of the abstract is `Abstract_moduleLWE` in
`PartTwo`. -/

/-- One quantum program, told the degree and the shape of `A`, finds the secret for all matrices `A` but a fraction
`2^(-n / (240 rank))` and, at these, for every `s` and `e`, in time `2^(O(rank⁸ log² n))`, for all ranks, all powers of
two `n` that are large for the rank, all noise bounds and all moduli `11 rank noise² n ≤ q ≤ 2ⁿ`. -/
-- Main statement QL.Minimal.ModuleLWETheorem is cataloged above.

/-! ### Schemes like ML-KEM and ML-DSA (Section 12.5)

The parameter sets of the standards, carried to large degrees `n`: keys and messages in quantum time `2^(O(log² n))`.
The printed form is `Statement_parameterFamilies` in `PaperDetails.P01.PartTwo`. -/

namespace MLKEMLike

/-- One quantum program, told the degree and the rank, which determines the parameter set, finds the secret key for all
coins of key generation but a fraction `2^(-n / 2^17)`, in time `2^(O(log² n))`, for all parameter sets, all powers of
two `n ≥ 2^29` and all primes `13 n ≤ q ≤ 2ⁿ` (the standard has `3329 = 13 · 256 + 1`). -/
-- Main statement QL.Minimal.MLKEMLike.KeyRecoveryInFamiliesTheorem is cataloged above.

/-! For ciphertexts, `dv` is taken literally; `du` only bounds the rounding step of `u`:
`q / 2^uBits ≤ 3329 / 2^du`. The printed bounds for the rounding errors follow from this. -/

/-- One quantum program, told the degree and the rank, finds every message, each for all coins of key generation and
encryption but a fraction `2^(-n / 2^19)`, in time `2^(O(log² n))`, for all parameter sets, all powers of two
`n ≥ 2^30`, all primes `13 n ≤ q ≤ 2ⁿ` and all `uBits ≤ n` that compress `u` no more than the standard does. -/
-- Main statement QL.Minimal.MLKEMLike.MessageRecoveryInFamiliesTheorem is cataloged above.

end MLKEMLike

/-! For ML-DSA the output is `s₁`; `s₂ - t₀` follows from `s₁`, `A` and `t₁`. The printed condition on the second
moments of the rounding errors follows from `q ≥ 32736 n`. -/

namespace MLDSALike

/-- One quantum program, told the degree and the number of rows, which determines the parameter set, finds `s₁` for all
coins of key generation but a fraction `2^(-n / 2^15)`, in time `2^(O(log² n))`, for all parameter sets, all powers of
two `n ≥ 2^30` and all primes `32736 n ≤ q ≤ 2ⁿ` (the standard has `8380417 = 32736 · 256 + 1`). -/
-- Main statement QL.Minimal.MLDSALike.KeyRecoveryInFamiliesTheorem is cataloged above.

end MLDSALike

end QL.Minimal
```

</details>

<details>
<summary>PaperDefs/P01/Hermitian.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Hermitian.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Paper 1, Part 3: lattices over the ring of integers of a number field; polygons, Weyl modules, certificates

A lattice is a finitely generated submodule of `E^ι` with a metric at each place. A metric is given on all of `E^ι`;
only its restriction to the span of the module matters. Degrees and slopes have their meaning if all embeddings of `E`
have values in `𝕜`, slopes for nonzero modules. -/

@[expose] public section

namespace QL

open NumberField Module Matrix

/-! ## Places -/

section

/-- The embeddings of `E` in `𝕜`: the real places for `𝕜 = ℝ`, all complex embeddings for `𝕜 = ℂ`. -/
abbrev Place (E : Type) [Field E] (𝕜 : Type := ℝ) [RCLike 𝕜] := E →+* 𝕜

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] [NumberField E]

/-- `mean_v x_v` (Definition 10.3); a complex place occurs twice among the embeddings in `ℂ`. -/
noncomputable def mean (x : Place E 𝕜 → ℝ) : ℝ := (∑ v, x v) / finrank ℚ E

end

/-! ## Metrics; rank and degree -/

section

open scoped ComplexOrder

/-- A metric on `E^ι` (Definition 10.3 (a)): a positive definite matrix `G_v` at every place, invariant under
conjugation. The form is `h_v(x, y) = ȳᵀ G_v x`. -/
structure Metric (E : Type) [Field E] (ι : Type) (𝕜 : Type := ℝ) [RCLike 𝕜] where
  /-- the Gram matrix of `h_v` -/
  gram : Place E 𝕜 → Matrix ι ι 𝕜
  posDef : ∀ v, (gram v).PosDef
  gram_star : ∀ v, gram (star v) = (gram v)ᵀ

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι κ : Type}

/-- The metric `h` is defined over `E`, by the matrix `G` (Definition 15.4). -/
def Metric.Over (h : Metric E ι) (G : Matrix ι ι E) : Prop := ∀ v, h.gram v = G.map v

/-- The rank of a submodule of `E^ι`. -/
noncomputable def moduleRank (X : Submodule (𝓞 E) (ι → E)) : ℕ := finrank E (Submodule.span E (X : Set (ι → E)))

/-- The module `𝔞 x`. -/
noncomputable def idealLine (𝔞 : FractionalIdealOf E) (x : ι → E) : Submodule (𝓞 E) (ι → E) :=
  (𝔞 : Submodule (𝓞 E) E).map ((LinearMap.toSpanSingleton E (ι → E) x).restrictScalars (𝓞 E))

/-- `(𝔞_i, e_i)` is a pseudo-basis of `X`. -/
structure IsPseudoBasis (X : Submodule (𝓞 E) (ι → E)) (𝔞 : κ → FractionalIdealOf E) (e : κ → ι → E) : Prop where
  ne : ∀ i, 𝔞 i ≠ 0
  indep : LinearIndependent E e
  eq : X = ⨆ i, idealLine (𝔞 i) (e i)

namespace Metric

variable [Fintype ι] [Fintype κ] (h : Metric E ι 𝕜)

/-- The Gram determinant `det (h_v(e_i, e_l))`, a real number. -/
noncomputable def gramDeterminant [DecidableEq κ] (v : Place E 𝕜) (e : κ → ι → E) : ℝ :=
  RCLike.re (of fun i l => star (v ∘ e l) ⬝ᵥ h.gram v *ᵥ (v ∘ e i)).det

variable [NumberField E]

/-- The degree of a finitely generated submodule `X`: the right side of (10.2) for a pseudo-basis; the set has one
element. -/
noncomputable def degree (X : Submodule (𝓞 E) (ι → E)) : ℝ :=
  sInf {d | ∃ (r : ℕ) (𝔞 : Fin r → FractionalIdealOf E) (e : Fin r → ι → E), IsPseudoBasis X 𝔞 e ∧
    d = -(∑ i, Real.log (FractionalIdeal.absNorm (𝔞 i))) / finrank ℚ E -
      (mean fun v => Real.log (h.gramDeterminant v e)) / 2}

/-- The slope of `X` (Definition 10.4). -/
noncomputable def submoduleSlope (X : Submodule (𝓞 E) (ι → E)) : ℝ := h.degree X / moduleRank X

end Metric

end

/-! ## Lattices and saturated submodules -/

section

/-- Definition 10.3: a lattice over the ring of integers of a number field, in coordinates. -/
structure HermitianLattice (E : Type) [Field E] (ι : Type) (𝕜 : Type := ℝ) [RCLike 𝕜] where
  /-- the module -/
  carrierModule : Submodule (𝓞 E) (ι → E)
  finitelyGenerated : carrierModule.FG
  /-- the metric -/
  metric : Metric E ι 𝕜

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι : Type}

namespace HermitianLattice

variable (M : HermitianLattice E ι 𝕜)

/-- The rank. -/
noncomputable abbrev rank : ℕ := QL.moduleRank M.carrierModule

/-- The saturated submodules of `M` (Definition 10.3): `W = M ∩ W_E`. -/
abbrev SaturatedSubmodule : Type := {W // IsSaturated W M.carrierModule E}

end HermitianLattice

end

/-! ## Integral forms and their bounds -/

namespace HermitianLattice

variable {E : Type} [Field E] {ι : Type} [Fintype ι] (M : HermitianLattice E ι)

omit [Fintype ι] in
/-- The space `M_v` of Definition 10.3 at a real place. -/
def spaceAt (v : Place E) : Submodule ℝ (ι → ℝ) := .span ℝ ((v ∘ ·) '' M.carrierModule)

/-- Definition 15.8: a totally positive definite integral form on `M`. -/
structure IsIntegralForm (φ : Matrix ι ι E) : Prop where
  symm : φ.IsSymm
  val : ∀ x ∈ M.carrierModule, ∀ y ∈ M.carrierModule, IsIntegral ℤ (x ⬝ᵥ φ *ᵥ y)
  pos : ∀ v : Place E, ∀ x ∈ M.spaceAt v, x ≠ 0 → 0 < x ⬝ᵥ φ.map v *ᵥ x

/-- `F ≤ G` on `M_v`, for real forms. -/
def IsAtMostAt (v : Place E) (F G : Matrix ι ι ℝ) : Prop :=
  ∀ x ∈ M.spaceAt v, x ⬝ᵥ F *ᵥ x ≤ x ⬝ᵥ G *ᵥ x

/-- Definition 15.8: the operator norm `‖φ‖_h`, the least `x ≥ 0` with `φ ≤ x h` at every place. -/
noncomputable def formOperatorNorm (φ : Matrix ι ι E) : ℝ :=
  sInf {x | 0 ≤ x ∧ ∀ v : Place E, M.IsAtMostAt v (φ.map v) (x • M.metric.gram v)}

end HermitianLattice

end QL

/-! ## Polygons and the canonical filtration of a lattice; the fields `E_N` -/

namespace QL.P01

open NumberField Module Matrix

variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [Fintype ι] (M : HermitianLattice E ι 𝕜)

/-! ### The maximal slope, polygons, the canonical filtration -/

/-- `μ_max(M)`, the maximal slope of a nonzero saturated submodule; `-∞` for `M = 0`. -/
noncomputable def maxSlope : EReal := ⨆ W : M.SaturatedSubmodule, ⨆ _ : W.1 ≠ ⊥, (M.metric.submoduleSlope W.1 : EReal)

/-- Definition 10.12: the least function on `0, …, rk M` that is concave (its second differences are nonpositive) and
lies above the points `(rk W, deg W)`, `W ∈ 𝒲`, for sets `𝒲` that contain `0` and `M`. -/
noncomputable def polygonOf (𝒲 : Set M.SaturatedSubmodule) (g : ℕ) : ℝ :=
  sInf {y | ∃ u : ℕ → ℝ, (∀ j, j + 2 ≤ M.rank → u j + u (j + 2) ≤ 2 * u (j + 1)) ∧
    (∀ W ∈ 𝒲, M.metric.degree W.1 ≤ u (moduleRank W.1)) ∧ y = u g}

/-- Definition 10.9: the canonical polygon. -/
noncomputable abbrev canonicalPolygon : ℕ → ℝ := polygonOf M .univ

/-- Definition 10.9: `W` is a term of the canonical filtration. By (Characterization) of Corollary 10.8 the terms are
the saturated submodules whose points `(rk W, deg W)` are vertices of the canonical polygon. -/
def IsTerm (W : M.SaturatedSubmodule) : Prop :=
  let p := canonicalPolygon M; let g := moduleRank W.1
  M.metric.degree W.1 = p g ∧ (g = 0 ∨ g = M.rank ∨ p (g - 1) + p (g + 1) < 2 * p g)

/-! ### The fields `E_N` -/

/-- Definition 15.1: `E` is `ℚ(z + z⁻¹)` for a primitive `4N`-th root of unity `z`, with the basis `θ₀ = 1`,
`θ_j = z^j + z^(-j)`. -/
def IsCosineBasis {N : ℕ} (θ : Basis (Fin N) ℚ E) : Prop :=
  ∃ (σ : E →+* ℂ) (z : ℂ), IsPrimitiveRoot z (4 * N) ∧ ∀ j, σ (θ j) = if j.1 = 0 then 1 else z ^ j.1 + z⁻¹ ^ j.1

/-- The statement holds for the fields `E_N`, `N = 2^k`. Field and basis are unique up to an isomorphism, which keeps
coordinates. -/
def ForCosineFields
    (statement : ∀ (k : ℕ) (E : Type) [Field E] [NumberField E], Basis (Fin (2 ^ k)) ℚ E → Prop) : Prop :=
  ∀ k, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (θ : Basis (Fin (2 ^ k)) ℚ E), IsCosineBasis θ ∧ statement k E θ

end QL.P01

/-! ## Weyl modules (Definition 15.10) and certificates (Definition 15.13)

A shape is an antitone vector `ν : Fin δ → ℕ`; a lattice `U` of rank `δ` lies in `E^δ`. -/

namespace QL.P01

open Matrix Real NumberField Module Finset

variable {δ : ℕ} (ν : Fin δ → ℕ)

/-- The fundamental weight `ω_g = (1, …, 1, 0, …, 0)` with `g` ones. -/
def fundamentalWeight (δ g : ℕ) : Fin δ → ℕ := fun a => if (a : ℕ) < g then 1 else 0

/-- The number `a_g` of columns of length `g ≥ 1`. -/
def columnCount (g : ℕ) : ℕ := extendByZero ν (g - 1) - extendByZero ν g

/-- The lengths of the `ν₁` columns, in increasing order, that is, from right to left. -/
def columnLength (i : Fin (extendByZero ν 0)) : ℕ := #{a | (i.rev : ℕ) < ν a}

/-- The column-increasing tableaux of shape `ν` (Definition 20.1); they index the basis of `𝒯_ν`. -/
abbrev Tableau : Type := ∀ i, Set.powersetCard (Fin δ) (columnLength ν i)

/-- The entries of a column, in increasing order. -/
abbrev Tableau.column {ν : Fin δ → ℕ} (A : Tableau ν) (i) : Fin (columnLength ν i) ↪o Fin δ :=
  Set.powersetCard.ofFinEmbEquiv.symm (A i)

/-- `u(ν) = ∑ a_g u(g)`. -/
noncomputable def weightedSum (u : ℕ → ℝ) : ℝ := ∑ g ∈ Icc 1 δ, columnCount ν g * u g

/-- `𝖽(ν) = ∏_(a<b) (ν_a - ν_b + b - a)`. -/
def dimensionProduct : ℤ := ∏ a, ∏ b ∈ Ioi a, (ν a - ν b + b - a : ℤ)

/-- The tensor `⨂_i (x_(i,1) ∧ … ∧ x_(i,c_i))` in the basis of `𝒯_ν`; the vectors `x_(i,r)` are the rows of `x i`. -/
def wedgeTensor {R : Type} [CommRing R] (x : ∀ i, Matrix (Fin (columnLength ν i)) (Fin δ) R) : Tableau ν → R :=
  fun A => ∏ i, ((x i).submatrix id (A.column i)).det

/-- `V_ν(F)`, the span of the flag vectors `⨂_i (x_1 ∧ … ∧ x_(c_i))` for the bases `(x_a)` of `F^δ`. -/
def flagSpace (F : Type) [Field F] : Submodule F (Tableau ν → F) :=
  .span F {y | ∃ x : ℕ → Fin δ → F, LinearIndependent F (fun a : Fin δ => x a) ∧ y = wedgeTensor ν fun _ r => x r}

/-- The matrix by which `γ` acts on `𝒯_ν`: products of minors. -/
def tensorMatrix {R : Type} [CommRing R] (γ : Matrix (Fin δ) (Fin δ) R) : Matrix (Tableau ν) (Tableau ν) R :=
  of fun A B => ∏ i, (γ.submatrix (A.column i) (B.column i)).det

/-- Definition 20.7: the columns, each in increasing order, give rows that increase weakly from left to right. -/
def IsSemistandard {ν : Fin δ → ℕ} (A : Tableau ν) : Prop :=
  ∀ i j, i.1 + 1 = j.1 → ∀ k l, k.1 = l.1 → A.column j l ≤ A.column i k

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜]

/-- `L` is the Weyl module `L_ν(U) = 𝒯_ν(U) ∩ V_ν(E)`, with the induced metric. -/
def IsWeylModule (U : HermitianLattice E (Fin δ) 𝕜) (L : HermitianLattice E (Tableau ν) 𝕜) : Prop :=
  L.carrierModule = .span (𝓞 E) {y | ∃ x, (∀ i r, x i r ∈ U.carrierModule) ∧ y = wedgeTensor ν x} ⊓
    (flagSpace ν E).restrictScalars (𝓞 E) ∧ ∀ v, L.metric.gram v = tensorMatrix ν (U.metric.gram v)

/-- A chain of saturated submodules, one of rank `g` for every `g` with `a_g > 0`. -/
def IsChainFor {U : HermitianLattice E (Fin δ) 𝕜} (W : ℕ → U.SaturatedSubmodule) : Prop :=
  (∀ g, columnCount ν g ≠ 0 → moduleRank (W g).1 = g) ∧
    ∀ g g', columnCount ν g ≠ 0 → columnCount ν g' ≠ 0 → (W g).1 ≤ (W g').1 ∨ (W g').1 ≤ (W g).1

/-- Definition 15.13: the forms `φ_g`, `0 < g < δ`, are a certificate that `p_U ≤ p_𝒲 + η`, with exponent `m`. -/
def IsCertificate (U : HermitianLattice E (Fin δ)) (𝒲 : Set U.SaturatedSubmodule) (η : ℝ) (m : ℕ)
    (φ : ∀ g, Matrix (Tableau (m • fundamentalWeight δ g)) (Tableau (m • fundamentalWeight δ g)) E) : Prop :=
  2 ≤ δ ∧ 𝒲.Finite ∧ (∃ W ∈ 𝒲, W.1 = ⊥) ∧ (∃ W ∈ 𝒲, W.1 = U.carrierModule) ∧ 0 < η ∧ η ≤ 1 ∧ 1 ≤ m ∧
    ∀ g, 0 < g → g < δ → ∃ L, IsWeylModule _ U L ∧ L.IsIntegralForm (φ g) ∧
      ∀ v, L.IsAtMostAt v ((φ g).map v) (exp (2 * m * (polygonOf U 𝒲 g + η)) • L.metric.gram v)

end QL.P01
```

</details>

<details>
<summary>PaperDefs/P01/Notions.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Notions.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDefs.Common.Programs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Paper 1: lattices as inputs, programs and their outputs

Module lattices; what programs return, with and without a sampling oracle; integral lattices; lattices in `ℚ^r`. -/

@[expose] public section

/-! ## Module lattices

Module lattices as inputs (Definition 9.3), and numbers in the bounds of Part 2. -/

namespace QL.ModuleLattices

open Matrix Submodule

export Euclid (normalizedDet successiveMinimum smoothingParameter minNormalizedDet
    determinantSmoothing Semistable successiveNormalizedDet IsCanonicalList)

/-- Definition 9.3: a module lattice `(Λ, ζ)` of ring degree `n` and rank `k ≥ 1` in `ℝ^r`, with a basis `b`, its Gram
matrix `G`, and the matrix `Z` by which the isometry `ζ` of `Λ` with `ζⁿ = -1` acts on coordinates. -/
structure ModuleLattice : Type where
  (n k r : ℕ)
  b : Fin r → EuclideanSpace ℝ (Fin r)
  (G Z : Matrix (Fin r) (Fin r) ℚ)
  pow_two : ∃ a, n = 2 ^ a
  one_le : 1 ≤ k
  rank : r = k * n
  isGram : IsGram G b
  integral : ∀ i j, ∃ z : ℤ, Z i j = z
  isometry : Zᵀ * G * Z = G
  root : Z ^ n = -1

/-- How a module lattice is written: the two matrices, which determine `r` and `n` (`2 n` is the order of `Z`). -/
def ModuleLattice.data (Λ : ModuleLattice) : Matrix (Fin Λ.r) (Fin Λ.r) ℚ × Matrix (Fin Λ.r) (Fin Λ.r) ℚ := (Λ.G, Λ.Z)

/-! ### Numbers in the bounds of Theorems A to C -/

/-- `m_* = (2n)^(C k²) 2^(C k⁴)`, for an integer `C`. -/
def samplingRank (C n k : ℕ) : ℕ := (2 * n) ^ (C * k ^ 2) * 2 ^ (C * k ^ 4)

/-- `2^(C ln² m_*) β^C` for an input of `κ` words, `β = 64 κ` bits. -/
noncomputable def steps (C n k κ : ℕ) : ℝ := 2 ^ (C * Real.log (samplingRank C n k) ^ 2) * (64 * κ) ^ C

/-- Definition 11.7: `v_J = (J + 1)^((J + 1)/(2J)) / √J`. -/
noncomputable def decodingRatio (J : ℕ) : ℝ := ((J : ℝ) + 1) ^ (((J : ℝ) + 1) / (2 * J)) / √J

/-- The least integer `J ≥ 1` with `v_J < γ`. It exists for `γ > 1`; else the value is `0`. -/
noncomputable def leastListIndex (γ : ℝ) : ℕ := sInf {J | 1 ≤ J ∧ decodingRatio J < γ}

/-- `k_* = max {k + 1, 2J - 1}` -/
noncomputable def decodingRank (k : ℕ) (γ : ℝ) : ℕ := max (k + 1) (2 * leastListIndex γ - 1)

end QL.ModuleLattices

/-! ## Las Vegas programs, and the number of qubits of Definition A.8 -/

namespace QL

open Crypto Filter Topology

/-- Las Vegas (Definition A.8): `A` terminates with probability one, its output is always `good`, it makes at most `N`
steps on average and holds at most `s` qubits at one time. (`T` is the time at which the run is looked at; a branch
that has not halted has weight 0.) -/
structure LasVegasOn (A : Prog Empty Empty) (ps : List ℕ) (input : List Word) (N s : ℝ) {m : ℕ}
    (good : BitVec m → Prop) : Prop where
  terminates : Tendsto (fun T => outputWeight A ps T input fun _ : BitVec m => True) atTop (𝓝 1)
  correct : ∀ T, ∀ r ∈ runs A ps T input m, r.weight ≠ 0 → good r.out
  steps : ∀ T, Prog.haltedPayoff (fun r => r.cost) (runs A ps T input m) ≤ N
  qubits : QubitsOn A ps input s

namespace P01

/-- Given `x` in `κ` words, `P` halts with probability one, after at most `steps` steps on average and on at most
`qubits` qubits, and its output is always `good`. -/
def LasVegas {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (κ : ℕ) (x : α) (steps qubits : ℝ)
    (good : β → Prop) : Prop :=
  ∀ input, Gives κ input x → ∃ m, LasVegasOn P [κ] input steps qubits fun r : BitVec m => ∃ y, good y ∧ Says r y

/-! ### The number of qubits of a quantum algorithm -/

section

open Prog

/-- The branches after `fuel` transitions from `c`, each with the largest number of qubits of a circuit on it, if
`counted` qubits have been counted for the circuit that is under way. A circuit begins when the machine, holding no
qubit, takes some. Its qubits are all those that are taken until the next one begins, and one more for each measurement
(a step with two outcomes), since a measured qubit that is used again counts as a new one. -/
noncomputable def largestCircuit : (fuel : ℕ) → Cfg Empty Empty (Transcript Arity.empty) → (counted : ℕ) →
    List (Cfg Empty Empty (Transcript Arity.empty) × ℕ)
  | 0, c, counted => [(c, counted)]
  | fuel + 1, c, counted =>
    let outcomes := step Arity.empty nofun nofun c
    outcomes.flatMap fun next =>
      let taken := next.1.bank.W - c.bank.W
      if c.bank.W = 0 ∧ 0 < taken then (largestCircuit fuel next.1 taken).map fun b => (b.1, max counted b.2)
      else largestCircuit fuel next.1 (counted + taken + (outcomes.length - 1))

/-- Definition A.8, the number of qubits: given `x` in `κ` words, `P` executes circuits of at most `qubits` qubits, each
on fresh qubits, on every branch that halts with positive probability. A qubit that is taken and a measurement cost a
step each, so a bound for the steps of every execution (`Returns`) is a bound for this number. -/
def CircuitQubitsAtMost {α : Type} [Enc α] (P : Prog Empty Empty) (κ : ℕ) (x : α) (qubits : ℝ) : Prop :=
  ∀ input, Gives κ input x → ∀ fuel, ∀ b ∈ largestCircuit fuel (P.atStart [κ] input) 0,
    b.1.Final → b.1.bank.qs.trace ≠ 0 → b.2 ≤ qubits

end

/-- A Las Vegas program whose circuits have at most `qubits` qubits, too. -/
def LasVegasCounted {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (κ : ℕ) (x : α) (steps qubits : ℝ)
    (good : β → Prop) : Prop := CircuitQubitsAtMost P κ x qubits ∧ LasVegas P κ x steps qubits good

end P01

end QL

/-! ## Programs with zero error (Part 2) -/

namespace QL.P01

open Crypto

/-- Definition 9.8: given `x` in `κ` words and told `κ`, `P` halts within `N` steps on at most `N` qubits. Its result is
a `good` output or the zero word, which says «failure», and it is good with probability at least `1/2`. -/
def SolvesWithZeroError {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (κ : ℕ) (x : α) (N : ℝ)
    (good : β → Prop) : Prop :=
  ∀ input, Gives κ input x → ∃ m, Within P [κ] input N N fun probability : (BitVec m → Prop) → ℝ =>
    let Good r := ∃ y, good y ∧ Says r y
    probability (fun r => r = 0 ∨ Good r) = 1 ∧ 1 / 2 ≤ probability Good

end QL.P01

/-! ## What a program returns, and on how many qubits

A program is given its input as a string in `κ` machine words, `β = 64 κ` bits, and is told `κ`. It uses the gates
of the machine. The argument `qubits` below is the number that is held at one time (quantum space). The output is read
from the first bits of the result. -/

namespace QL.P01

open Crypto

/-- Given `x` in `κ` words, the quantum program `P` halts within `steps` steps on at most `qubits` qubits, and the
probabilities of the sets of outputs satisfy `Φ`. -/
def Returns {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (κ : ℕ) (x : α) (steps qubits : ℝ)
    (Φ : (Set β → ℝ) → Prop) : Prop :=
  ∀ input, Gives κ input x → ∃ m, Within P [κ] input steps qubits fun probability : (BitVec m → Prop) → ℝ =>
    Φ fun S => probability fun r => ∃ y ∈ S, Says r y

/-- The input `x'` is `x` with an advice string, which the bound does not count: `x` has fewer than `64 κ₀` bits, and
`x'` is padded by at most `κ₀` words. -/
def ReturnsWithAdvice {α α' β : Type} [Enc α] [Enc α'] [Enc β] (P : Prog Empty Empty) (x : α) (x' : α') (bound : ℕ → ℝ)
    (Φ : ℕ → (Set β → ℝ) → Prop) : Prop :=
  ∀ κ₀, bitSize x < 64 * κ₀ → ∀ κ ≤ κ₀ + bitSize x' / 64, Returns P κ x' (bound κ₀) (bound κ₀) (Φ κ₀)

/-- The output is always `ok`, and it is `good` with probability at least `1 - ε`. -/
def OneSided {β : Type} (ok good : β → Prop) (ε : ℚ) (probability : Set β → ℝ) : Prop :=
  probability {y | ok y} = 1 ∧ 1 - ε ≤ probability {y | good y}

end QL.P01

/-! ## Short certificates (Corollary 24.8, Remark 24.10) -/

namespace QL.P01

open Crypto

/-- The string has at most `(2kn)^(C k²) β^C` bits, `β` being the length of `x`, and `verify` accepts `x` and `Y` with
it. -/
def IsShortCertificate {α β : Type} [Enc α] [Enc β] (verify : Prog Empty Empty) (C k n : ℕ) (x : α) (Y : β)
    (string : List Bool) : Prop :=
  string.length ≤ (2 * k * n) ^ (C * k ^ 2) * bitSize x ^ C ∧ Maps verify C (x, Y, string) true

end QL.P01

/-! ## Classical programs with a sampling oracle (Parts 2 and 3) -/

namespace QL.P01

open Crypto Matrix Real Common

/-- Definition 9.5: the Gram matrix of an integral lattice `L`, a form `S`, a center `c`, and whether the error `ε` is
`1/8` (otherwise it is `1/4`). -/
structure SamplingInstance where
  rank : ℕ
  gram : Matrix (Fin rank) (Fin rank) ℤ
  form : Matrix (Fin rank) (Fin rank) ℚ
  center : Fin rank → ℚ
  eighth : Bool

instance : Enc SamplingInstance := ⟨fun I => enc (I.gram, I.form, I.center, I.eighth)⟩

namespace SamplingInstance

variable (I : SamplingInstance)

/-- The error `ε`. -/
def error : ℚ := if I.eighth then 1 / 8 else 1 / 4

/-- Definition 9.5: `L ≠ 0`, both forms are positive definite, and `Tr (S⁻¹ b) ≤ 1 / (4 ln (2/ε))`. -/
def IsValid : Prop :=
  1 ≤ I.rank ∧ (I.gram.map ((↑) : ℤ → ℝ)).PosDef ∧ (I.form.map ((↑) : ℚ → ℝ)).PosDef ∧
    ((I.form.map ((↑) : ℚ → ℝ))⁻¹ * I.gram.map ((↑) : ℤ → ℝ)).trace ≤ 1 / (4 * Real.log (2 / I.error))

/-- The discrete Gaussian on the dual of `L`: a vector `y`, given by the integers `y(e_i)`, has a probability
proportional to `exp (-π S⁻¹(y - c, y - c))`. -/
noncomputable def gaussian : Set (Fin I.rank → ℤ) → ℝ :=
  gaussianShare fun y => (fun i => (y i - I.center i : ℝ)) ⬝ᵥ (I.form.map ((↑) : ℚ → ℝ))⁻¹ *ᵥ fun i =>
    (y i - I.center i : ℝ)

end SamplingInstance

/-- The laws of the answers of Gaussian sampling oracles: within statistical distance `ε` of the discrete Gaussian; an
instance of `β` bits gets an answer of at most `β^c` bits. -/
def gaussianOracles (c : ℕ) : OracleClass SamplingInstance fun I => Fin I.rank → ℤ :=
  fun I => PMF.map some '' {μ | I.IsValid → Samples I.gaussian I.error μ.prob ∧
    ∀ y ∈ μ.support, bitSize y ≤ bitSize I ^ c}

open Letter

/-- A Gaussian sampling oracle with the constant `c`, bit by bit. The law of an answer may depend on all that precedes.
-/
def IsGaussianOracle (c : ℕ) (K : AnswerLaw 64) : Prop :=
  AnswersByLetters K (gaussianOracles c) ∧
    ∀ t, K.law.chance t ≠ 0 → AnswersFit (gaussianOracles c) (bitSize · ^ c) t.base.log

/-- Definition 9.7: given `x`, a classical randomized program with a sampling oracle with the constant `c`. A call costs
steps for all its bits. -/
structure WithSamplingOracle {α β : Type} [Enc α] [Enc β] (program : OracleProgram) (c : ℕ) (x : α)
    (good : β → Prop) (rank bits : ℕ) (steps : ℝ) : Prop where
  classical : program.classical
  /-- For every sampling oracle (an instance of `β` bits gets a vector of at most `β^c` bits), the calls are instances
  of rank at most `rank` and of at most `bits` bits, and the output is `good`. -/
  sure : ∃ m, ∀ 𝒪 T, ∀ r ∈ runsWith (ar := oracleAndCoin 64) program [(wordsOf x).length] T (wordsOf x) 𝒪 m,
    AnswersFit (fun I : SamplingInstance => .range (PMF.map (some : (Fin I.rank → ℤ) → _))) (bitSize · ^ c)
      r.side.base.log →
      QueriesSpelled (fun I : SamplingInstance => I.IsValid ∧ I.rank ≤ rank ∧ bitSize I ≤ bits) r.side.base.log ∧
        (r.halted → ∃ y, good y ∧ Says r.out y)
  /-- If the oracle is Gaussian, the program halts with probability one, after at most `steps` steps on average. An
  oracle after a history is again such an oracle, so the bound holds conditionally on all that precedes
  (`Statement_afterEveryHistory` in `PaperDetails`). -/
  steps : ∀ K, IsGaussianOracle c K → K.law.Terminates program [(wordsOf x).length] (wordsOf x) ∧
    ∀ T, (K.law.mean (m := 0) program [(wordsOf x).length] T (wordsOf x) fun r => r.cost) ≤ .ofReal steps

end QL.P01

/-! ## Integral lattices, their duals, Gaussians and summands (Definitions 1.2 and 1.3)

A lattice is `ℤ^m` with the form `b(x, y) = xᵀ G y`. An element `y` of the dual lattice is written as the integers
`b(y, e_i)`, where the paper mostly gives coordinates (`G` exchanges the two in polynomial time); a sublattice is
written as a list of generators. -/

namespace QL.P01

open Crypto Matrix Real

/-- A square matrix. -/
abbrev Square (m : ℕ) (R : Type := ℤ) : Type := Matrix (Fin m) (Fin m) R

variable {m : ℕ} (G : Square m)

/-- `G` is the Gram matrix of an integral lattice. -/
def IsGramMatrix : Prop := (G.map (↑) : Square m ℚ).PosDef

/-- `b(x, y) = xᵀ G y`, for rational vectors. -/
def form (x y : Fin m → ℚ) : ℚ := x ⬝ᵥ G.map (↑) *ᵥ y

/-- The element `y` of the dual lattice with `b(y, e_i) = n i`. -/
noncomputable def dualVector (n : Fin m → ℤ) : Fin m → ℚ := (G.map (↑))⁻¹ *ᵥ fun i => (n i : ℚ)

/-- The rows of `X` are a full-rank set in the dual lattice, of norm at most `12 m`. -/
def IsShortDualSet (X : Square m) : Prop :=
  X.det ≠ 0 ∧ ∀ i, form G (dualVector G (X i)) (dualVector G (X i)) ≤ (12 * m) ^ 2

/-- The squared distance of the lattice point `v` from `t`. -/
def squaredDistance (t : Fin m → ℚ) (v : Fin m → ℤ) : ℚ := form G ((fun i => (v i : ℚ)) - t) ((fun i => (v i : ℚ)) - t)

/-- Definition 1.3: the probability of `S` under the discrete Gaussian `D_{Λ♯,√Σ,c}` on the dual lattice. -/
noncomputable def gaussian (Sigma : Square m ℚ) (c : Fin m → ℚ) (S : Set (Fin m → ℤ)) : ℝ :=
  gaussianShare (fun n => (form G (dualVector G n - c) (Sigma⁻¹ *ᵥ (dualVector G n - c)) : ℚ)) S

/-- `Σ` is positive definite and symmetric for `b`, and `(Tr Σ⁻¹)^(1/2) + (a ‖Σ⁻¹‖)^(1/2) ≤ w`; the norm is the largest
eigenvalue. -/
def IsWide (Sigma : Square m ℚ) (a w : ℝ) : Prop :=
  let inverse := (Sigma.map (↑) : Square m ℝ)⁻¹
  (G.map Int.cast * Sigma).PosDef ∧ √inverse.trace + √(a * sSup (spectrum ℝ inverse)) ≤ w

/-- The condition (Width). -/
def IsWideEnough (Sigma : Square m ℚ) (ε : ℚ) : Prop := IsWide G Sigma (4 * log (8 / ε)) √(2 * π)

/-- `L` is its own dual: every linear map `L → ℤ` is the inner product with a vector of `L`. -/
def IsUnimodular (L : Submodule ℤ (Fin m → ℤ)) : Prop := ∀ f : L →ₗ[ℤ] ℤ, ∃ u ∈ L, ∀ v : L, f v = v ⬝ᵥ G *ᵥ u

/-- The lists generate pairwise orthogonal unimodular summands. -/
def AreUnimodularSummands (l : List (List (Fin m → ℤ))) : Prop :=
  (∀ g ∈ l, G.toBilin'.IsSummand (.span ℤ {v | v ∈ g}) ⊤ ∧ IsUnimodular G (.span ℤ {v | v ∈ g})) ∧
    l.Pairwise fun g g' => ∀ u ∈ g, ∀ v ∈ g', u ⬝ᵥ G *ᵥ v = 0

/-- The lists generate exactly the indecomposable unimodular summands. -/
def AreAllUnimodularSummands (l : List (List (Fin m → ℤ))) : Prop :=
  ∀ L, (∃ g ∈ l, .span ℤ {v | v ∈ g} = L) ↔
    G.toBilin'.IsSummand L ⊤ ∧ IsUnimodular G L ∧ G.toBilin'.IsIndecomposable L

/-- (1.1): `T(m, β) = m^(4 log m + 4 log log 4m) β^C` for `β = 64 κ`. Each theorem has its own `C`; the largest serves
all. -/
noncomputable def runningTime (C m κ : ℕ) : ℝ :=
  (m : ℝ) ^ (4 * logb 2 m + 4 * logb 2 (logb 2 (4 * m))) * (64 * κ : ℕ) ^ C

/-- A Gaussian sampler with the bound `T m κ₀`, for widths that are `wide`. `A₀` computes an advice string `χ` of
polynomial length from the Gram matrix, namely a set as in Theorem 1.4 (a). Given any such `χ`, `A₁` returns a sample of
polynomial length; so the bound holds conditionally on `χ` and on all earlier executions. The time does not count `χ`.
-/
def IsSampler (A₀ A₁ : Prog Empty Empty) (T : ℕ → ℕ → ℝ) (C : ℕ) (wide : ∀ {m}, Square m → Square m ℚ → ℚ → Prop) :
    Prop :=
  ∀ m ≥ 1, ∀ G : Square m, IsGramMatrix G →
    (∀ κ, LasVegas A₀ κ G (T m κ) (T m κ) fun χ => IsShortDualSet G χ ∧ bitSize χ ≤ (64 * κ) ^ C) ∧
    ∀ χ ε Sigma c, IsShortDualSet G χ → 0 < ε → ε ≤ 1 / 2 → wide G Sigma ε →
      ReturnsWithAdvice A₁ (G, ε, Sigma, c) (G, χ, ε, Sigma, c) (T m) fun κ₀ probability =>
        Samples (gaussian G Sigma c) ε probability ∧ probability {y | bitSize y ≤ (64 * κ₀) ^ C} = 1

end QL.P01

/-! ## Lattices in `ℚ^r`, full-rank sets, orthogonal summands (Part 5)

A lattice of rank `r` is `ℤ^r ⊆ ℚ^r` with a rational Gram matrix; other lattices in its space are subgroups of
`ℚ^r`. -/

namespace QL.P01

open Matrix

variable {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Lattices and isometries -/

/-- The same matrix over `ℚ`. -/
abbrev rational (M : Square r) : Square r ℚ := M.map (↑)

/-- A subgroup of `ℚ^r`. -/
abbrev Sublattice (r : ℕ) : Type := Submodule ℤ (Fin r → ℚ)

/-- The subgroup that these integer vectors generate. -/
def generated (vectors : Set (Fin r → ℤ)) : Sublattice r := .span ℤ ((fun v i => (v i : ℚ)) '' vectors)

/-- All vectors of `P` are orthogonal to all vectors of `P'`. -/
def Orthogonal (G : Matrix ι ι ℚ) (P P' : Submodule ℤ (ι → ℚ)) : Prop := P' ≤ G.toBilin'.perp P

/-- `g L` -/
def image (g : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) : Submodule ℤ (ι → ℚ) := linearImage g.mulVecLin L

/-- `g` maps `L` with the form `G` isometrically onto `L'` with the form `G'`. -/
def IsIsometry (G : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) (G' : Matrix ι ι ℚ) (L' : Submodule ℤ (ι → ℚ))
    (g : Matrix ι ι ℚ) : Prop :=
  gᵀ * G' * g = G ∧ image g L = L'

/-- The rank modulo two: `dim (N + 2L)/2L` for `L = ℤ^r` and the sublattice `N` with the basis `B` (rows). -/
noncomputable def rankModTwo (B : Square r) : ℕ := (B.map (↑) : Square r (ZMod 2)).rank

/-! ### Full-rank sets -/

/-- The rows of `V` are a full-rank set in `L`, of squared Gram-Schmidt norm at most `bound`: each row is within this
squared distance of the span of the rows before it. -/
def IsFullRankSet (G : Square r ℚ) (L : Sublattice r) (V : Square r ℚ) (bound : ℚ) : Prop :=
  (∀ i, V i ∈ L) ∧ V.det ≠ 0 ∧ ∀ i, ∃ u ∈ Submodule.span ℚ (V '' Set.Iio i), (V i - u) ⬝ᵥ G *ᵥ (V i - u) ≤ bound

/-- The same in the dual lattice, for the vectors `y` that the rows of `X` give by the integers `b(y, e_i)`. -/
def IsDualFullRankSet {m : ℕ} (G X : Square m) (bound : ℚ) : Prop :=
  IsFullRankSet (rational G) ((rational G).toBilin'.dualSubmodule ℤ^m) (of fun i => dualVector G (X i)) bound

/-! ### Orthogonal summands as outputs -/

/-- For a matrix `U` and, for each column, the number of its block: `U ∈ GL_r(ℤ)`, and `Uᵀ G U` is block diagonal. -/
def AreBlocks (G : Square r ℚ) : Square r × (Fin r → ℕ) → Prop := fun (U, block) =>
  IsUnit U ∧ Monotone block ∧ ∀ i j, block i ≠ block j → ((rational U)ᵀ * G * rational U) i j = 0

/-- The blocks are the indecomposable orthogonal summands and, if `G = Bᵀ B` with `B ∈ GL_r(ℤ)`, then `Uᵀ G U = 1` and
`B U` is a signed permutation matrix. -/
def AreIndecomposableBlocks (G : Square r ℚ) : Square r × (Fin r → ℕ) → Prop := fun (U, block) =>
  (∀ Q, G.toBilin'.IsSummand Q ℤ^r ∧ G.toBilin'.IsIndecomposable Q ↔
    ∃ i, Q = generated (U.col '' {j | block j = block i})) ∧
  ∀ B : Square r, IsUnit B → G = rational (Bᵀ * B) → (rational U)ᵀ * G * rational U = 1 ∧
    ∃ (σ : Equiv.Perm (Fin r)) (sign : Fin r → ℤˣ), ∀ i j, (B * U) i j = if i = σ j then (sign j : ℤ) else 0

/-- The output always has the first property, and the second with probability at least `1 - ε`. -/
def BlocksOf (G : Square r ℚ) (ε : ℚ) : (Set (Square r × (Fin r → ℕ)) → ℝ) → Prop :=
  OneSided (AreBlocks G) (AreIndecomposableBlocks G) ε

/-- The output is a list of sublattices, each given by generators: pairwise orthogonal summands of `ℤ^r` that lie in
`N`, and with probability at least `1 - ε` all the indecomposable ones. -/
def SummandsIn (G : Square r ℚ) (N : Sublattice r) (ε : ℚ) : (Set (List (List (Fin r → ℤ))) → ℝ) → Prop :=
  let found (y : List (List (Fin r → ℤ))) := y.map fun vectors => generated {v | v ∈ vectors}
  OneSided (ε := ε)
    (fun y => (∀ Q ∈ found y, G.toBilin'.IsSummand Q ℤ^r ∧ Q ≤ N) ∧ (found y).Pairwise (Orthogonal G))
    fun y => ∀ Q, Q ∈ found y ↔ G.toBilin'.IsSummand Q ℤ^r ∧ G.toBilin'.IsIndecomposable Q ∧ Q ≤ N

end QL.P01
```

</details>

<details>
<summary>PaperDefs/P01/PartFive.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFive.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.PartFour
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Trace.Basic

/-! # Paper 1, Part 5 (Sections 31 to 42): orthogonal decompositions and isometries

**What the paper proves.** On lattices of rank `m`, quantum programs compute the following with probability at least
`1 - ε`, in `m^(O(log m))` steps times a polynomial in the length of the input.
* Theorems 31.1 and 31.2 (b). The indecomposable orthogonal summands of a lattice with a rational Gram matrix, which
  solves search LIP for `ℤ^m`, and those that lie in a given sublattice.
* Abstract and Theorem 31.5. A linear isometry, if there is one, between integral lattices that are modules of rank
  `u ≤ log m` over a power-of-two cyclotomic ring. For every `u`, with a further factor `2^(u(u+1)/2)`, all linear
  isometries, as cosets of a `2`-group.
* Corollary 39.8. For a connected CM-order `A` and a lattice that is `A`-linearly isometric to `A^u` with the standard
  form, such an isometry.
* Theorem 31.7 and abstract. Generators of the normal `2`-subgroup `P(X♯, X)` of the automorphism group of an integral
  lattice `X`, and all isometries from `X` if this group spans the endomorphisms, as it does for Barnes-Wall lattices
  of rank `4^j` in one scaling; hence all isometries from these lattices in any scaling, which solves search LIP for
  them.

Further bounds and consequences.
* Theorems 31.2 (a) and 31.4. Given full-rank sets, the summands in a sublattice and generators of the `2`-groups
  `O(L; 𝔮)`, in polynomial quantum space and in a time that depends on the Gram-Schmidt norms.
* Theorems 38.3, 38.5 and Corollary 38.4. New bounds for the problems of Parts 1 and 4 on integral lattices and on
  ideals, which are asymptotically smaller on inputs of polynomial length (Table 31.1).
* Section 31.4. The bounds `2^(cn)` for search and distinguishing LIP at polynomial gap fail for certain
  families. How two conjectures of Ducas and van Woerden imply these bounds is stated in `PaperDetails`.
* Theorem 40.3, which contains 31.5: isometries that commute with an endomorphism `π` as in Definition 40.1.
  Proposition 42.1, Corollaries 42.4 and 42.6 (a): applications of the decomposition.

**What is assumed.** Nothing. Sets of gates as in Definition A.8 and Barnes-Wall lattices as in 31.7 (c) exist
(`ElementaryGatesExist` in `PartFour`, `BarnesWallLatticesExist`).

**How to read.** The input is given in `κ` machine words, `β = 64 κ`, and the program is told `κ`. Programs use the
steps and the gates of the machine, and quantum space is the number of qubits held at one time; the circuit in 38.3 (c)
is over any set of gates as in Definition A.8. Each statement has its own exponent `C`. Gram-Schmidt norms enter by
upper bounds for their squares. In 38.3 dual vectors `y` are written as the integers `b(y, e_i)`.

**Where things are.** The definitions stand below, in `Notions`, `PartFour` and `Common`. The steps of the proofs
(32.16, 33.2, 33.7, 34.3, 35.3, 36.3, 36.5, 37.13, 37.14, 38.1, 38.2, 39.3, 39.6, 41.3, 41.6, A.1), Remark 42.2,
Corollary 42.6 (b), all families of Section 31.4 and side sentences are in `PaperDetails/P01/PartFive`. Differences
from the print: `docs/departures.md`. -/

@[expose] public section

/-! ## Genus, gap, lower bounds for LIP, Construction A (Sections 31.4 and 42.3) -/

namespace QL.P01

open Crypto Matrix Real

variable {r : ℕ}

/-- `S` and `S'` are Gram matrices of one lattice over the subring `R` of the field `K`. -/
def EquivalentOver (R K : Type) [CommRing R] [Field K] [Algebra R K] (S S' : Square r ℚ) : Prop :=
  ∃ U : Matrix (Fin r) (Fin r) R, IsUnit U ∧ (U.map (algebraMap R K))ᵀ * S'.map (↑) * U.map (algebraMap R K) = S.map (↑)

/-- The genus: the classes over `ℚ` and over `ℤ_p` for all primes `p`. -/
def SameGenus (S S' : Square r ℚ) : Prop :=
  EquivalentOver ℚ ℚ S S' ∧ ∀ (p : ℕ) [Fact p.Prime], EquivalentOver ℤ_[p] ℚ_[p] S S'

/-- For the lattice with the Gram matrix `S`: the ratio of the Gaussian heuristic, the radius of a ball of volume
`√(det S)`, to the length of a shortest nonzero vector. -/
noncomputable def heuristicRatio (S : Square r ℚ) : ℝ :=
  (√S.det / MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) 1)) ^ (1 / r : ℝ) /
    sInf {l | ∃ x : Fin r → ℤ, x ≠ 0 ∧ l = √((fun i => (x i : ℚ)) ⬝ᵥ S *ᵥ (fun i => (x i : ℚ)) : ℚ)}

/-- Definition 42.5: the gap to the Gaussian heuristic, the larger of the ratios for the lattice and for its dual, which
has the Gram matrix `S⁻¹`. -/
noncomputable def gap (S : Square r ℚ) : ℝ := max (heuristicRatio S) (heuristicRatio S⁻¹)

open Filter in
/-- Integral lattices of growing rank `n i`, of polynomial bit length and polynomial gap. -/
def IsFamily (n : ℕ → ℕ) (Q : ∀ i, Square (n i) ℚ) : Prop :=
  StrictMono n ∧ (∀ i, (Q i).PosDef ∧ ∀ j k, ∃ z : ℤ, Q i j k = z) ∧
    ∃ a : ℕ, ∀ᶠ i in atTop, bitSize (Q i) ≤ n i ^ a ∧ gap (Q i) ≤ n i ^ a

/-- On `x` in at most `words` words the program returns a `good` output with probability `2/3`, within `t` steps and
qubits. -/
def SolvesOnShort {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (words : ℕ) (x : α) (t : ℝ) (good : β → Prop) :
    Prop :=
  ∀ κ ≤ words, Returns P κ x t t fun probability => 2 / 3 ≤ probability {y | good y}

open Filter in
/-- The program solves search LIP for almost all members within `2^(f n)` steps on all inputs of at most `n^a` words. -/
def Searches (P : Prog Empty Empty) (n : ℕ → ℕ) (Q : ∀ i, Square (n i) ℚ) (a : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ Q', EquivalentOver ℤ ℚ Q' (Q i) → SolvesOnShort P (n i ^ a) (Q i, Q') (2 ^ f (n i))
    fun U : Square (n i) => IsUnit U ∧ (rational U)ᵀ * Q i * rational U = Q'

open Filter in
/-- The same for distinguishing LIP: to say whether `Q'` belongs to the first of the two classes. -/
def Distinguishes (P : Prog Empty Empty) (n : ℕ → ℕ) (Q : ∀ i, Fin 2 → Square (n i) ℚ) (a : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ b Q', EquivalentOver ℤ ℚ Q' (Q i b) →
    SolvesOnShort P (n i ^ a) (Q i, Q') (2 ^ f (n i)) (· = decide (b = 0))

/-- The Gram matrices of `g Λ ⊥ (g + 1) Λ` and `Λ ⊥ g (g + 1) Λ`, where `Λ` has the Gram matrix `S`. -/
def scalePair {m : ℕ} (S : Square m ℚ) (g : ℕ) (b : Fin 2) : Square (m + m) ℚ :=
  let sum (a a' : ℕ) := fromBlocks ((a : ℚ) ^ 2 • S) 0 0 ((a' : ℚ) ^ 2 • S)
  (![sum g (g + 1), sum 1 (g * (g + 1))] b).reindex finSumFinEquiv finSumFinEquiv

variable {n : ℕ}

/-- Definition 42.5: the code `C ⊆ (ℤ/q)^n` has trivial hull, `C ∩ C^⊥ = 0`. -/
def HasTrivialHull {q : ℕ} (C : AddSubgroup (Fin n → ZMod q)) : Prop := ∀ y ∈ C, (∀ x ∈ C, x ⬝ᵥ y = 0) → y = 0

/-- Definition 42.5: `S` is a Gram matrix of the Construction A lattice `C + q ℤ^n`. -/
def IsConstructionA {q : ℕ} (C : AddSubgroup (Fin n → ZMod q)) (S : Square n ℚ) : Prop :=
  ∃ B : Square n, (∀ x, x ∈ Submodule.span ℤ (.range B) ↔ (fun i => (x i : ZMod q)) ∈ C) ∧ S = rational (B * Bᵀ)

end QL.P01

/-! ## Groups of isometries, Barnes-Wall lattices, lattices with an endomorphism `π` -/

namespace QL.P01

open Crypto Matrix Real

variable {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Isometries as outputs -/

/-- `H` is a finite `2`-group. -/
def IsFiniteTwoGroup (H : Set (GL (Fin r) ℚ)) : Prop := ∃ K : Subgroup (GL (Fin r) ℚ), H = K ∧ Finite K ∧ IsPGroup 2 K

/-- The matrices in `l` are elements of `H`. -/
def AreElementsOf (H : Set (GL (Fin r) ℚ)) (l : List (Square r ℚ)) : Prop := ∀ g ∈ l, ∃ h ∈ H, h.1 = g

/-- The group that the invertible matrices in `l` generate. -/
def generatedGroup (l : List (Square r ℚ)) : Set (GL (Fin r) ℚ) := Subgroup.closure {h : GL (Fin r) ℚ | h.1 ∈ l}

/-- The output lists elements of `H`, which generate `H` with probability at least `1 - ε`. -/
def GeneratorsOf (H : Set (GL (Fin r) ℚ)) (ε : ℚ) : (Set (List (Square r ℚ)) → ℝ) → Prop :=
  OneSided (AreElementsOf H) (generatedGroup · = H) ε

/-- The `α` generate a finite `2`-group `P`, and every member of `Φ` is `φ_i a` for exactly one `i` and `a ∈ P`. -/
def AreCosets (Φ : Square r ℚ → Prop) (φ α : List (Square r ℚ)) : Prop :=
  let P := generatedGroup α
  IsFiniteTwoGroup P ∧ ∀ g, Φ g → ∃! p : Fin φ.length × P, g = φ[p.1] * p.2.1.1

/-- Two lists `φ` and `α` are put out as one, the members of `φ` marked as right and those of `α` as left. -/
def TwoLists (Φ : List (Square r ℚ) → List (Square r ℚ) → Prop) (l : List (Square r ℚ ⊕ Square r ℚ)) : Prop :=
  Φ (l.filterMap Sum.getRight?) (l.filterMap Sum.getLeft?)

/-- The output lists members of `Φ`, and with probability at least `1 - ε` all of them. -/
def AllOf (Φ : Square r ℚ → Prop) (ε : ℚ) : (Set (List (Square r ℚ)) → ℝ) → Prop :=
  OneSided (∀ g ∈ ·, Φ g) (∀ g, g ∈ · ↔ Φ g) ε

/-- The output is a member of `Φ` or «none», and elements of `H`; with probability at least `1 - ε`, «none» is returned
only if `Φ` is empty, and the elements generate `H`. -/
def OneAndGenerators (Φ : Square r ℚ → Prop) (H : Set (GL (Fin r) ℚ)) (ε : ℚ) :
    (Set (Option (Square r ℚ) × List (Square r ℚ)) → ℝ) → Prop :=
  OneSided (fun y => (∀ φ ∈ y.1, Φ φ) ∧ AreElementsOf H y.2)
    (fun y => (y.1 = none → ∀ φ, ¬Φ φ) ∧ generatedGroup y.2 = H) ε

/-! ### Pairs of nested lattices `N ⊆ L`, endomorphism structures, the groups `O(L; 𝔮)` -/

/-- Definition 31.3: `𝔫 = Hom(L, N)`, the matrices that map `L` into `N`. -/
def homs (L N : Submodule ℤ (ι → ℚ)) : Submodule ℤ (Matrix ι ι ℚ) where
  carrier := {X | ∀ y ∈ L, X *ᵥ y ∈ N}
  zero_mem' y _ := by simp
  add_mem' ha hb y hy := by rw [add_mulVec]; exact N.add_mem (ha y hy) (hb y hy)
  smul_mem' c _ ha y hy := smul_mulVec c _ y ▸ N.smul_mem c (ha y hy)

/-- Definition 31.3: an endomorphism structure `Ω = (Ω_i)_i` is a list of finite sets of matrices; Theorem 31.4 asks
that none is empty. -/
abbrev EndomorphismStructure (r : ℕ) : Type := List (Finset (Square r ℚ))

/-- Definition 31.3: the ring `𝔯 = 𝔫_Ω` of the `X ∈ 𝔫` that commute with each `ω` for which `{ω}` is one of the
`Ω_i`. -/
def operatorRing (L N : Sublattice r) (Ω : EndomorphismStructure r) : Submodule ℤ (Square r ℚ) :=
  homs L N ⊓ (Subalgebra.centralizer ℤ {ω | {ω} ∈ Ω}).toSubmodule

/-- Definition 31.3: `O(L; 𝔮)`, the isometries `h` of `L` with `h Ω_i = Ω_i h` for all `i` and `h - 1 ∈ 𝔮`. -/
def isometryGroup (G : Square r ℚ) (L : Sublattice r) (Ω : EndomorphismStructure r) (𝔮 : Submodule ℤ (Square r ℚ)) :
    Set (GL (Fin r) ℚ) :=
  {h | IsIsometry G L G L h.1 ∧ (∀ A ∈ Ω, (h.1 * ·) '' (A : Set _) = (· * h.1) '' A) ∧ h.1 - 1 ∈ 𝔮}

/-! ### The groups `P(L, X)`; Barnes-Wall lattices -/

open scoped Pointwise in
/-- Definition 31.6: `P(L, X)`, the isometries `h` of `L` with `(h - 1) L ⊆ X` and `(h - 1) X ⊆ 2 L`. -/
def twoStepGroup (G : Matrix ι ι ℚ) (L X : Submodule ℤ (ι → ℚ)) : Set (GL ι ℚ) :=
  {h | IsIsometry G L G L h.1 ∧ h.1 - 1 ∈ homs L X ⊓ homs X ((2 : ℤ) • L)}

/-- `P(X♯, X)` for `X = ℤ^r`. -/
def dualTwoStepGroup (G : Square r ℚ) : Set (GL (Fin r) ℚ) := twoStepGroup G (G.toBilin'.dualSubmodule ℤ^r) ℤ^r

/-- The elements of `H` span all matrices. -/
def SpansMatrices (H : Set (GL ι ℚ)) : Prop := Submodule.span ℚ (Units.val '' H) = ⊤

/-- Definition 41.4: the `l`-th tensor power `M` of the module over `ℤ[√2]` that `(√2, 0)` and `(1, 1)` generate. -/
def balancedBarnesWall (l : ℕ) : Submodule (ℤ√2) ((Fin l → Fin 2) → ℤ√2) :=
  .span _ {z | ∃ x : Fin l → Fin 2 → ℤ√2, (∀ j, x j ∈ Submodule.span (ℤ√2) {![.sqrtd, 0], ![1, 1]}) ∧
    z = fun u => ∏ j, x j (u j)}

/-- Definition 41.4: the Barnes-Wall lattices `L_l = M ∩ ℚ^n` (`s = 1`) and `L'_l = {x | √2 x ∈ M}` (`s = √2`);
their vectors have integer entries, as `M ⊆ ℤ[√2]^n`. -/
def barnesWall (l : ℕ) (s : ℤ√2) : Set ((Fin l → Fin 2) → ℤ) := {z | (fun u => s * z u) ∈ balancedBarnesWall l}

/-- `Q` is a Gram matrix of a Barnes-Wall lattice of rank `4^j ≥ 4`, in any scaling: a positive multiple of the Gram
matrix of a basis of `L_(2j)` or `L'_(2j)`. -/
def IsScaledBarnesWall (Q : Square r ℚ) : Prop := ∃ j ≥ 1, r = 4 ^ j ∧
  ∃ (s : ℤ√2) (b : Fin r → (Fin (2 * j) → Fin 2) → ℤ) (scale : ℚ), (s = 1 ∨ s = .sqrtd) ∧ LinearIndependent ℤ b ∧
    ↑(spannedLattice b) = barnesWall (2 * j) s ∧ 0 < scale ∧ ∀ i k, Q i k = scale * (b i ⬝ᵥ b k : ℤ)

/-- The discriminant group `X♯/X = ℤ^r/G ℤ^r` is isomorphic to `𝔽₂^(r/2)`. -/
def HasBinaryDiscriminant (G : Square r) : Prop :=
  Nonempty (((Fin r → ℤ) ⧸ Submodule.span ℤ (.range G)) ≃+ (Fin (r / 2) → ZMod 2))

/-! ### Linear isometries; the endomorphism `π` -/

/-- `g` is an isometry of `ℤ^r` with `G` onto `ℤ^r` with `G'` that carries the operator `Z` to `Z'`. -/
def IsLinearIsometry (G Z G' Z' : Square r) (g : Square r ℚ) : Prop :=
  IsIsometry (rational G) ℤ^r (rational G') ℤ^r g ∧ g * rational Z = rational Z' * g

section

open scoped Pointwise

/-- Definition 40.1: an integral lattice `Λ = ℤ^r` with the Gram matrix `G` and an endomorphism `π` with the matrix `Z`,
`2Λ ⊆ πΛ` and `π^e Λ ⊆ 2Λ`; `Λ/πΛ` has `2^u` elements. -/
def IsPiPair (G Z : Square r) (e u : ℕ) : Prop :=
  let Λ := ℤ^r
  IsGramMatrix G ∧ 1 ≤ e ∧ (2 : ℤ) • Λ ≤ image (rational Z) Λ ∧ image (rational Z ^ e) Λ ≤ (2 : ℤ) • Λ ∧
    (image (rational Z) Λ).toAddSubgroup.relIndex Λ.toAddSubgroup = 2 ^ u

/-- The sublattices that the rows of the matrices generate. -/
def flagOf (V : List (Square r)) : List (Sublattice r) := V.map fun B => generated (.range B)

/-- Definition 40.1: a complete flag `Λ = V_0 ⊃ ⋯ ⊃ V_u = πΛ` of `Λ/πΛ`; each member has index `2` in the one before. -/
def IsCompleteFlag (Z : Square r) (u : ℕ) (V : List (Sublattice r)) : Prop :=
  V.length = u + 1 ∧ V.getD 0 ⊥ = ℤ^r ∧ V.getD u ⊥ = image (rational Z) ℤ^r ∧ ∀ i < u,
    V.getD (i + 1) ⊥ ≤ V.getD i ⊥ ∧ (V.getD (i + 1) ⊥).toAddSubgroup.relIndex (V.getD i ⊥).toAddSubgroup = 2

/-- The hypotheses of Theorem 40.3 on two such lattices of rank `r`, a flag and `ε`. -/
def ArePiInputs (G Z G' Z' : Square r) (e u : ℕ) (V : List (Square r)) (ε : ℚ) : Prop :=
  IsPiPair G Z e u ∧ IsPiPair G' Z' e u ∧ e ≤ r ∧ IsCompleteFlag Z u (flagOf V) ∧ 0 < ε ∧ ε ≤ 1 / 2

/-- `D`, the rank of the ring of the endomorphisms of `Λ ⊥ Λ'` that commute with `π ⊕ π'`. -/
noncomputable def commutantRank (Z Z' : Square r) : ℕ :=
  Module.finrank ℤ (Subalgebra.centralizer ℤ {(fromBlocks Z 0 0 Z' : Matrix _ _ ℤ)})

/-- `W = D^(2 log m) ∏_(j < ⌈log (2 u e)⌉) min(D, 2^(j+2) u)` -/
noncomputable def flagFactor (D m u e : ℕ) : ℝ :=
  (D : ℝ) ^ (2 * logb 2 m) * (∏ j ∈ Finset.range (Nat.clog 2 (2 * u * e)), min D (2 ^ (j + 2) * u) : ℕ)

/-- The group `P` of the isometries that commute with `π` and map each member of the flag onto itself. -/
def flagGroup (G Z : Square r) (V : List (Sublattice r)) : Set (GL (Fin r) ℚ) :=
  {α | IsLinearIsometry G Z G Z α.1 ∧ ∀ W ∈ V, image α.1 W = W}

/-- The group `P₁` of the isometries that commute with `π` and induce the identity on `Λ/πΛ`. -/
def residueGroup (G Z : Square r) : Set (GL (Fin r) ℚ) :=
  {α | IsLinearIsometry G Z G Z α.1 ∧ ∀ x ∈ ℤ^r, α.1 *ᵥ x - x ∈ image (rational Z) ℤ^r}

end

end QL.P01

/-! ## The bounds `T_k` and `T_(k,R)` for the number of steps -/

namespace QL.P01

open Real

/-- (31.1): `T_k(m, β) = (k m)^(2 log m) β^C` for `k ≥ 1` and `β = 64 κ`; `T_0 = β^C` is written out. Each theorem has
its own `C`; the largest serves all. -/
noncomputable def sharperTime (C k m κ : ℕ) : ℝ := ((k * m : ℕ) : ℝ) ^ (2 * logb 2 m) * (64 * κ : ℕ) ^ C

/-- `T_(k,R) = (k m)^(log R) β^C` with `R = max(R₁², min(1/τ, 10 m))`; for `R₁ = 12 m` and `τ = 0` the smaller bound
`T_k(m, β)` of the last sentence of Theorem 38.3. Here `k - 1` is the rank of the Gram matrix modulo two. -/
noncomputable def radiusTime {m : ℕ} (G : Square m) (C : ℕ) (R₁sq τ : ℚ) (κ : ℕ) : ℝ :=
  if R₁sq = (12 * m) ^ 2 ∧ τ = 0 then sharperTime C (rankModTwo G + 1) m κ else
    let R : ℚ := max R₁sq (if τ = 0 then 10 * m else min (1 / τ) (10 * m))
    (((rankModTwo G + 1) * m : ℕ) : ℝ) ^ logb 2 R * (64 * κ : ℕ) ^ C

end QL.P01

namespace QL.P01

open Crypto Matrix Real
open scoped Pointwise

/-! ## Main theorems -/

/-- Theorem 31.1: orthogonal decomposition. The output is a matrix `U ∈ GL_m(ℤ)` with `Uᵀ G U` block diagonal and the
number of the block of each column. With probability at least `1 - ε` the blocks are the indecomposable summands and, if
`G = Bᵀ B` with `B ∈ GL_m(ℤ)`, then `Uᵀ G U = 1` and `B U` is a signed permutation matrix. -/
-- Main statement QL.P01.Theorem_31_1 is cataloged above.

/-- Theorem 31.2 (a): the indecomposable orthogonal summands of `L` that lie in `N`, given full-rank sets in `L` and in
`N♯` whose Gram-Schmidt norms `R₁`, `R₂` have squares at most `R₁sq`, `R₂sq`; `R = max(1, R₁ R₂)`. -/
-- Main statement QL.P01.Theorem_31_2a is cataloged above.

/-- Theorem 31.2 (b): the same without the full-rank sets. -/
-- Main statement QL.P01.Theorem_31_2b is cataloged above.

/-- Theorem 31.4: `O(L; 𝔮)` is a finite `2`-group (35.3 (c)); generators, given full-rank sets as in 31.2 (a) and
generators (printed: a basis) of a subgroup `𝔮` of `𝔯` with (31.2); the sets `Ω_i` are given as lists. -/
-- Main statement QL.P01.Theorem_31_4 is cataloged above.

/-- Theorem 31.5: for integral lattices of rank `m = u e`, `e = 2^a`, on which a root of unity of order `2 e` acts by
`Z` and `Z'`, linear isometries `φ_i : Λ → Λ'` and `α_j : Λ → Λ` that describe all linear isometries. -/
-- Main statement QL.P01.Theorem_31_5 is cataloged above.

/-- Abstract (module-LIP), and the first paragraph of Section 31: for modules of rank `u ≤ log m` as in Theorem 31.5, a
linear isometry or `none`, in `m^(O(log m)) β^C` steps; with probability at least `1 - ε`, `none` only if there is no
linear isometry. -/
-- Main statement QL.P01.Abstract_moduleIsometries is cataloged above.

/-- Corollary 39.8. Let `A` be a connected CM-order with the basis `b` and the conjugation `bar`, acting by `ρ` on the
lattice `ℤ^m` with the Gram matrix `G`. If this is isometric to `A^u` with the form `∑ Tr(x_i ȳ_i)`: the matrix `Φ` of
an `A`-linear isometry in the basis `b`, with probability at least `1 - ε`, in `T_u(m, β)` steps and quantum space
`T_1(m, β)`. -/
-- Main statement QL.P01.Corollary_39_8 is cataloged above.

/-- Theorem 31.7 (a): `P(X♯, X)` is a `2`-subgroup of `O(X)` that isometries carry along (so it is normal);
generators. -/
-- Main statement QL.P01.Theorem_31_7a is cataloged above.

/-- Theorem 31.7 (b): if `P(X♯, X)` spans the endomorphisms, all isometries `X → X'` (none unless the ranks agree). -/
-- Main statement QL.P01.Theorem_31_7b is cataloged above.

/-- Theorem 31.7 (c): the hypothesis of (b) holds for Barnes-Wall lattices of rank `n = 4^j ≥ 4` with
`X♯/X ≅ 𝔽₂^(n/2)`. -/
-- Main statement QL.P01.Theorem_31_7c is cataloged above.

/-- For each rank `4^j ≥ 4` there is a lattice as in 31.7 (c) (Lemma 41.5). -/
-- Main statement QL.P01.BarnesWallLatticesExist is cataloged above.

/-- Abstract, and the text after Theorem 31.7: all isometries `X → X'`, hence search LIP, for Barnes-Wall lattices `X`
of rank `4^j` in any scaling, within the bounds of Theorem 31.7 (b). -/
-- Main statement QL.P01.Abstract_barnesWall is cataloged above.

/-- Theorem 38.3 (a): short dual vectors and a dual basis of Gram-Schmidt norm at most `12 m`. -/
-- Main statement QL.P01.Theorem_38_3a is cataloged above.

/-- The hypotheses of Theorem 38.3 (b) to (d). -/
def IsDualInput {m : ℕ} (G X : Square m) (R₁sq ε : ℚ) : Prop :=
  IsGramMatrix G ∧ 1 ≤ R₁sq ∧ R₁sq ≤ (12 * m) ^ 2 ∧ IsDualFullRankSet G X R₁sq ∧ 0 < ε ∧ ε ≤ 1 / 2

/-- Theorem 38.3 (b): all lattice points within distance `1 - τ` of `t`, in polynomial quantum space. -/
-- Main statement QL.P01.Theorem_38_3b is cataloged above.

/-- The hypotheses of Theorem 38.3 (c), with (Width for radius `1 - τ`). -/
def IsRadiusInput {m : ℕ} (G X : Square m) (R₁sq ε τ : ℚ) (Sigma : Square m ℚ) : Prop :=
  IsDualInput G X R₁sq ε ∧ 0 ≤ τ ∧ τ ≤ 1 / 2 ∧ HasWidthForRadius G Sigma ε (1 - τ)

/-- Theorem 38.3 (c): a sample of the discrete Gaussian on the dual lattice. And, over every set of gates as in
Definition A.8, a unitary circuit that prepares the Gaussian state. -/
-- Main statement QL.P01.Theorem_38_3c is cataloged above.

/-- Theorem 38.3 (d): the indecomposable unimodular summands, in `(k m)^(log R₁²) β^C` steps (for `R₁ = 12 m` in
`T_k(m, β)` steps, which is less) and in polynomial quantum space. -/
-- Main statement QL.P01.Theorem_38_3d is cataloged above.

/-- Corollary 38.4: the Gaussian sampler with the bound `T₁`, under (Width for radius `1/√2`). As in Corollary 1.5,
the advice string is a set of short dual vectors. -/
-- Main statement QL.P01.Corollary_38_4 is cataloged above.

/-- Theorem 38.5, for a number field `K` of degree `n` that is Galois over a totally real subfield and has `k` complex
conjugations; `Z = k + ln 2n`. Las Vegas programs compute (a) an integral form on an ideal `𝔪` that lies between
`a ‖x‖²/3` and `a ‖x‖²` for a number `a ≤ C n Z Nm(𝔪)^(-2/n)`, (b) `n` independent elements of an ideal `I` of norm at
most `C n Z^(1/2) rd_K λ₁(I)`, (c) for an ideal of a subfield, as many as its degree, with its root discriminant in
the bound, and (d) an advice string, from which `I₁` samples discrete Gaussians on `I`. They take `k^(log n) T₁(n, β)`
steps on average, `I₁` always at most `T₁(n, β)` steps, and the quantum space is `T₁(n, β)`, which also bounds
the number of qubits of Definition A.8. -/
-- Main statement QL.P01.Theorem_38_5 is cataloged above.

/-- Section 31.4, second half: the bound for search LIP fails for `ℤ^n`, that for distinguishing
LIP for `2ℤ^m ⊥ 3ℤ^m` and `ℤ^m ⊥ 6ℤ^m`, each by one program for all `c` and all bounds `n^a` for the length of the
input. -/
-- Main statement QL.P01.Abstract_lowerBoundsFail is cataloged above.

/-! ## Further theorems -/

open Filter in
/-- Table 31.1: if `β` is bounded by a fixed polynomial in `m`, then `T_k(m, β) < T(m, β)` for `1 ≤ k ≤ m + 1` and all
large `m`, whatever the two exponents of `β` are. -/
-- Main statement QL.P01.Statement_smallerBounds is cataloged above.

/-- Theorem 40.3 (a): `P` is a `2`-group; generators of `P`, and an isometry that commutes with `π`, `π'` and maps the
flag `(V_i)` onto a given flag `(V'_i)`, or «none». -/
-- Main statement QL.P01.Theorem_40_3a is cataloged above.

/-- Theorem 40.3 (b): isometries `φ_i` that map the flag to distinct flags, and elements of `P`; with probability at
least `1 - ε` these generate `P`, and every isometry that commutes with `π`, `π'` is `φ_i α` for exactly one `i` and
`α ∈ P`. -/
-- Main statement QL.P01.Theorem_40_3b is cataloged above.

/-- Theorem 40.3 (c): `P₁` is a `2`-group; generators of `P₁`, and an isometry that commutes with `π`, `π'` and induces
a given isomorphism `Λ/πΛ → Λ'/π'Λ'`, or «none». The isomorphism is given by a matrix `Θ` that induces it. -/
-- Main statement QL.P01.Theorem_40_3c is cataloged above.

/-- Proposition 42.1: for `G₁ = Uᵀ G₂ U` and `c ≥ 3`, the form `b` is integral on `𝖬 = {(u, w) | w ≡ U u mod c}`, and
`𝖬` is the orthogonal sum of the graph of `U`, with the form `G₁`, and of the `(-(c - 1) z, U z)`, with the form
`(c - 1) G₁`. -/
-- Main statement QL.P01.Proposition_42_1 is cataloged above.

/-- Corollary 42.4: the output of Theorem 31.1 for an integer Gram matrix, in polynomial quantum space, if the
Gram-Schmidt norm of the standard basis is at most `√g`. -/
-- Main statement QL.P01.Corollary_42_4 is cataloged above.

/-- Corollary 42.6 (a): for the Construction A lattice `L` of a code with trivial hull, an isometry `L → L'` or `none`;
with probability at least `1 - ε`, `none` only if there is no isometry. The program is given `q`, not the code. -/
-- Main statement QL.P01.Corollary_42_6a is cataloged above.

end QL.P01
```

</details>

<details>
<summary>PaperDefs/P01/PartFour.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartFour.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDefs.P01.Notions
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! # Paper 1, Part 4 (Sections 26 to 30): list decoding up to absolute distance one; short vectors in ideals

**What the paper proves.** Let `T(m, β) = m^(4 log m + 4 log log 4m) β^C`, which is quasi-polynomial in `m` and
polynomial in the length `β` of the input.
* Theorem 26.1. Given `m` independent dual vectors of norm at most `12 m` of an integral lattice of rank `m`, quantum
  programs list all lattice points within distance one of a target, with probability `1 - ε`, and sample discrete
  Gaussians on the dual lattice within `ε` under (Width for radius `1`), in `T(m, β)` steps.
* Theorem 26.3. For a number field of degree `n` that is Galois over a totally real subfield and has `k` complex
  conjugations, Las Vegas quantum programs compute, in `k^(log n) T(n, β)` steps on average, an integral form on a
  fractional ideal within a factor 3 of a small multiple of the squared canonical norm, and `n` independent elements
  within the factor `C n (k + ln 2n)^(1/2) rd_K` of the first minimum.
* Abstract. This approximates SVP and SIVP on ideals within `n^O(1) rd_K`.
* Propositions 30.5 and 30.6. Short vectors in ideals of subfields, and discrete Gaussian samples on ideals.

**What is assumed.** Nothing. Sets of gates as in Definition A.8 exist (`ElementaryGatesExist`).

**How to read.** The input is given in `κ` machine words, `β = 64 κ`, and the program is told `κ`. Programs use the
steps and the gates of the machine; the circuit in 26.1 (b) is over any set of gates as in Definition A.8. Each
statement has its own exponent of `β`. A bound for the qubits is for the number held at one time and, in
`LasVegasCounted`, for the number of Definition A.8. Dual vectors `y` are written as the integers `b(y, e_i)`, and sets
as lists without repetition.

**Where things are.** The definitions stand below, in `Notions` (with `T`, as `runningTime`) and in `Common`
(Definition A.8 in `Circuits`; the canonical norm, the first minimum and the bases of ideals in `Lattices`). Remark
26.4, the side sentences and the row on ideals of Table 1 in detail (`Abstract_ideals_detailed`) are in
`PaperDetails/P01/PartFour`. Differences from the print: `docs/departures.md`. -/

@[expose] public section

/-! ## What list decoding and Gaussian sampling return (Theorems 26.1 and 38.3) -/

namespace QL.P01

open Crypto Matrix Real

section

variable {m : ℕ} (G : Square m)

/-- The output is a set of lattice points within distance `ϱ` of `t`, and with probability at least `1 - ε` it holds all
of them. -/
def PointsWithin (t : Fin m → ℚ) (ϱ ε : ℚ) : (Set (List (Fin m → ℤ)) → ℝ) → Prop :=
  OneSided (fun l => l.Nodup ∧ ∀ v ∈ l, squaredDistance G t v ≤ ϱ ^ 2)
    (fun l => ∀ v, v ∈ l ↔ squaredDistance G t v ≤ ϱ ^ 2) ε

/-- The condition (Width for radius `ϱ`). -/
def HasWidthForRadius (Sigma : Square m ℚ) (ε : ℚ) (ϱ : ℝ) : Prop :=
  IsWide G Sigma (28 * log (2 / ε)) (ϱ * √(8 * π))

end

/-- Given `x` in `κ` words, the classical program `W` writes within `bound` steps a unitary circuit of at most `bound`
gates on at most `bound` qubits that maps `|0⟩` to within `ε` of `∑ p(y)^(1/2) |y⟩ ⊗ |0⟩`, without a global phase. The
low qubits hold `y`, with `words ≤ β^C` words for each integer, and there are `further` ancillas. `W` writes both
numbers before the gates. -/
def WritesPreparation {α : Type} [Enc α] {m : ℕ} (gates : GateSet) (W : Prog Empty Empty) (C κ : ℕ) (x : α)
    (bound : ℝ) (p : (Fin m → ℤ) → ℝ) (ε : ℝ) : Prop :=
  ∀ input, Gives κ input x →
    ∃ (further words steps : ℕ) (circuit : List (Placed (further + wordBits * words * m) gates.Gate)),
      steps ≤ bound ∧ words ≤ (64 * κ) ^ C ∧ Prints W [κ] input steps (further, words, circuit) ∧
        circuit.length ≤ bound ∧ (further + wordBits * words * m : ℕ) ≤ bound ∧ Prepares circuit p ε

end QL.P01

/-! ## The four problems on ideals (Theorems 26.3 and 38.5, Propositions 30.5 and 30.6)

For a number field: `FractionalIdealOf K` are the fractional ideals, `canonicalNorm` is the norm of the canonical
embedding, `firstMinimum` is `λ₁`, and `element o x` is the element with the coordinates `x` in the basis `o`. -/

/-- Definition 26.2. The complex conjugations: the automorphisms `c` with `σ(c(x)) = conj σ(x)` for all `x`, for some
embedding `σ`. -/
def QL.NumberFields.Conjugation (K : Type) [Field K] [NumberField K] : Type :=
  {c : K ≃ₐ[ℚ] K // ∃ σ : K →+* ℂ, ∀ x, σ (c x) = starRingEnd ℂ (σ x)}

namespace QL.P01

open Crypto Matrix Real NumberField Module NumberFields FractionalIdeal

/-! ### The input and the bounds -/

/-- Definition 26.2: a number field of degree `n` that is Galois over a totally real subfield is given by a basis of its
ring of integers, the multiplication table (`table i` is the matrix of multiplication by `basis i`), and the matrices of
its `k` complex conjugations. -/
structure GivenField (K : Type) [Field K] [NumberField K] (n k : ℕ) : Type where
  galois : ∃ F : IntermediateField ℚ K, IsTotallyReal F ∧ IsGalois F K
  basis : Basis (Fin n) ℤ (𝓞 K)
  conjugation : Fin k ≃ Conjugation K
  table : Fin n → Square n
  matrices : Fin k → Square n
  mul : ∀ i j, basis i * basis j = ∑ l, table i l j • basis l
  conj : ∀ a j, (conjugation a).1 (basis j) = ∑ l, matrices a l j • (basis l : K)

variable {K : Type} [Field K] [NumberField K] {n k : ℕ} (F : GivenField K n k)

/-- The input: the field and the `rest`. -/
def GivenField.input {α : Type} (rest : α) := ((F.table, F.matrices), rest)

/-- The elements of `K` whose coordinates are the rows of `B`. -/
noncomputable def GivenField.rows {r : ℕ} (B : Matrix (Fin r) (Fin n) ℚ) (i : Fin r) : K := element F.basis (B i)

/-- The combination of these elements with the integer coefficients `z`. -/
noncomputable def GivenField.combination {r : ℕ} (B : Matrix (Fin r) (Fin n) ℚ) (z : Fin r → ℤ) : K :=
  ∑ j, z j • F.rows B j

/-- The probability of `S` under the discrete Gaussian `D_(I,s,u)`; elements of `I` are written in the basis `B`. -/
noncomputable def GivenField.gaussian (B : Square n ℚ) (widthSquared : ℚ) (u : K) (S : Set (Fin n → ℤ)) : ℝ :=
  gaussianShare (fun z => canonicalNorm (F.combination B z - u) ^ 2 / widthSquared) S

/-! ### The problems

`C` is the absolute constant in the bounds for the outputs, and `Z = k + ln 2n`. The Las Vegas programs take
`k^(log n) T(n, β)` steps on average and `T(n, β)` qubits. -/

variable (C : ℝ) (T : (n κ : ℕ) → ℝ) (P : Prog Empty Empty)

/-- For an ideal `𝔪`, `P` computes elements `θ_c = c(θ_c)` and a number `a > 0` such that
`b(x, y) = ∑_c Tr(θ_c x c(y))` is symmetric and integral on `𝔪`, `a ‖x‖²/3 ≤ b(x, x) ≤ a ‖x‖²` and
`a ≤ C n Z Nm(𝔪)^(-2/n)`, where `Z = k + ln 2n`. -/
def FindsForms : Prop := ∀ (K : Type) [Field K] [NumberField K] n k (F : GivenField K n k) (B : Square n ℚ)
  (𝔪 : FractionalIdealOf K), IsIdealBasis 𝔪 (F.rows B) → ∀ κ,
    LasVegasCounted P κ (F.input B) (k ^ logb 2 n * T n κ) (T n κ) fun y : (Fin k → Fin n → ℚ) × ℚ =>
      let θ := F.rows y.1
      let b (x x' : K) : ℚ := ∑ c, Algebra.trace ℚ K (θ c * x * (F.conjugation c).1 x')
      let a := y.2
      (∀ c, (F.conjugation c).1 (θ c) = θ c) ∧ 0 < a ∧ (∀ x x', b x x' = b x' x) ∧
        (∀ x ∈ 𝔪, ∀ x' ∈ 𝔪, ∃ z : ℤ, b x x' = z) ∧
        (∀ x, a / 3 * canonicalNorm x ^ 2 ≤ b x x ∧ b x x ≤ a * canonicalNorm x ^ 2) ∧
        a ≤ C * n * (k + log (2 * n)) * (absNorm 𝔪 : ℝ) ^ (-2 / n : ℝ)

/-- For an ideal `I`, `P` computes `n` independent elements, by their coordinates in the given basis of `I`, with
`‖y_i‖ ≤ C n^(3/2) Z^(1/2) rd_K Nm(I)^(1/n) ≤ C n Z^(1/2) rd_K λ₁(I)`; the second inequality speaks of `I` only. -/
def FindsShortVectors : Prop := ∀ (K : Type) [Field K] [NumberField K] n k (F : GivenField K n k) (B : Square n ℚ)
  (I : FractionalIdealOf K), IsIdealBasis I (F.rows B) → ∀ κ,
    LasVegasCounted P κ (F.input B) (k ^ logb 2 n * T n κ) (T n κ) fun Y : Square n =>
      let bound := C * (n : ℝ) ^ (3 / 2 : ℝ) * √(k + log (2 * n)) * rootDiscr K * (absNorm I : ℝ) ^ (1 / n : ℝ)
      (LinearIndependent ℚ fun i => F.combination B (Y i)) ∧ (∀ i, canonicalNorm (F.combination B (Y i)) ≤ bound) ∧
        bound ≤ C * n * √(k + log (2 * n)) * rootDiscr K * firstMinimum I

/-- For an ideal `I` of a subfield `E` (printed: `F`), with the basis `A` over `ℚ`, `P` computes independent elements,
as many as the degree of `E`, with `‖y_i‖ ≤ C n Z^(1/2) rd_E λ₁(I)` in the norm of `E`. -/
def FindsShortVectorsInSubfields : Prop := ∀ (K : Type) [Field K] [NumberField K] n k (F : GivenField K n k)
  (E : IntermediateField ℚ K) (A B : Matrix (Fin (finrank ℚ E)) (Fin n) ℚ) (I : FractionalIdealOf E),
    Submodule.span ℚ (Set.range (F.rows A)) = E.toSubmodule →
    (∃ b : Fin _ → E, IsIdealBasis I b ∧ F.rows B = (↑) ∘ b) → ∀ κ,
      LasVegasCounted P κ (F.input (A, B)) (k ^ logb 2 n * T n κ) (T n κ) fun Y : Square (finrank ℚ E) =>
        ∃ y : Fin (finrank ℚ E) → E, (∀ i, (y i : K) = F.combination B (Y i)) ∧ LinearIndependent ℚ y ∧
          ∀ i, canonicalNorm (y i) ≤ C * n * √(k + log (2 * n)) * rootDiscr E * firstMinimum I

/-- For an ideal `I` and `ε`, the Las Vegas program `I₀` computes an advice string `χ`, whose length is polynomial of
degree `e`. Given an output `χ` of `I₀`, a point `u` and `s² ≥ C n Z (n + ln(1/ε)) rd_K² Nm(I)^(2/n)`, the program `I₁`
returns a sample within `2 ε` of `D_(I,s,u)`; this holds for every such `χ`, so conditionally on `χ` and on all earlier
executions. It takes at most `T(n, β)` steps, where `β` does not count `χ`. -/
def SamplesFromIdeals (I₀ I₁ : Prog Empty Empty) : Prop := ∃ e, ∀ (K : Type) [Field K] [NumberField K] n k
  (F : GivenField K n k) (B : Square n ℚ) (I : FractionalIdealOf K) (ε : ℚ),
  IsIdealBasis I (F.rows B) → 0 < ε → ε ≤ 1 / 2 → ∀ κ,
    LasVegasCounted I₀ κ (F.input (B, ε)) (k ^ logb 2 n * T n κ) (T n κ) fun χ : BinaryTree =>
      bitSize χ ≤ (64 * κ) ^ e ∧ ∀ (widthSquared : ℚ) (u : Fin n → ℚ),
        C * n * (k + log (2 * n)) * (n + log (1 / ε)) * rootDiscr K ^ 2 * (absNorm I : ℝ) ^ (2 / n : ℝ) ≤ widthSquared →
          ReturnsWithAdvice I₁ (F.input (B, ε, widthSquared, u)) (F.input (B, ε, widthSquared, u, χ)) (T n) fun _ =>
            Samples (F.gaussian B widthSquared (element F.basis u)) (2 * ε)

end QL.P01

namespace QL.P01

open Crypto Matrix Real NumberField NumberFields

/-! ## Main theorems -/

/-- Theorem 26.1 (a). `G` is the Gram matrix and the rows of `X` are the short dual vectors. The output is always a set
of lattice points within distance one of `t`, and with probability at least `1 - ε` it holds all of them. -/
-- Main statement QL.P01.Theorem_26_1a is cataloged above.

/-- The hypotheses of Theorem 26.1 (b), with (Width for radius `1`). -/
def IsRadiusOneInput {m : ℕ} (G X : Square m) (ε : ℚ) (Sigma : Square m ℚ) : Prop :=
  IsGramMatrix G ∧ IsShortDualSet G X ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ HasWidthForRadius G Sigma ε 1

/-- Theorem 26.1 (b): a sample within `ε` of the discrete Gaussian on the dual lattice; and, over every set of gates as
in Definition A.8, a unitary circuit of size `T(m, β)` that prepares the Gaussian state within `ε`. So that the circuit
holds no advice, the classical program `W` writes it from the input in `T(m, β)` steps. An entry of a sample has at most
`β^C'` words (Convention A.9: registers have polynomially many qubits). -/
-- Main statement QL.P01.Theorem_26_1b is cataloged above.

/-- There is a set of gates as in Definition A.8. -/
-- Main statement QL.P01.ElementaryGatesExist is cataloged above.

/-- Theorem 26.3. With `Z = k + ln 2n`, Las Vegas quantum programs compute (a) an integral form `b` on an ideal `𝔪` and
a number `a ≤ C n Z Nm(𝔪)^(-2/n)` with `a ‖x‖²/3 ≤ b(x, x) ≤ a ‖x‖²`, and (b) `n` independent elements of an ideal `I`
with `‖y_i‖ ≤ C n^(3/2) Z^(1/2) rd_K Nm(I)^(1/n) ≤ C n Z^(1/2) rd_K λ₁(I)`, in `k^(log n) T(n, β)` steps on average and
on `T(n, β)` qubits. As `λ₁ ≤ λ_n`, (b) solves SVP and SIVP with the factor `C n Z^(1/2) rd_K` (Table 1). `C'` is the
exponent of `β` in `T`. -/
-- Main statement QL.P01.Theorem_26_3 is cataloged above.

/-- Abstract: SVP and SIVP on ideals within a factor `n^O(1) rd_K`, here `C n² rd_K`, in quasi-polynomial time, here
`n^(log n) T(n, β)` steps on average, with at most `T(n, β)` qubits held at one time. The `n` elements of `I` are
independent, and their norms are within this factor of `λ₁(I)`; as `λ₁ ≤ λ_n`, this is SVP and SIVP. -/
-- Main statement QL.P01.Abstract_ideals is cataloged above.

/-! ## Further theorems -/

/-- Proposition 30.5: for an ideal `I` of a subfield `E`, as many independent elements as the degree of `E`, with
`‖y_i‖ ≤ C n Z^(1/2) rd_E λ₁(I)`; steps and qubits as in Theorem 26.3. -/
-- Main statement QL.P01.Proposition_30_5 is cataloged above.

/-- Proposition 30.6: Gaussian samples from ideals. `I₀` computes an advice string, with steps and qubits as in
Theorem 26.3. Given this and `s² ≥ C n Z (n + ln(1/ε)) rd_K² Nm(I)^(2/n)`, `I₁` returns a sample within `2 ε` of
`D_(I,s,u)`, always in `T(n, β)` steps and on `T(n, β)` qubits, where `β` does not count the advice string. -/
-- Main statement QL.P01.Proposition_30_6 is cataloged above.

end QL.P01
```

</details>

<details>
<summary>PaperDefs/P01/PartThree.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartThree.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Hermitian
public import PaperDefs.P01.Notions

/-! # Paper 1, Part 3 (Sections 14 to 25): computation of the canonical filtration; slopes of Weyl modules

**What the paper proves.** Let `𝓞_N` be the ring of integers of the maximal real subfield `E_N` of the `4N`-th
cyclotomic field, `N` a power of two.
* Theorem 14.1: a classical algorithm with a sampling oracle finds terms of the canonical filtration of a lattice `U`
  of rank `δ` over `𝓞_N` whose polygon is within `3η/16` of the canonical polygon `p_U`, with a certificate, and an
  integral form `F` on `U` with `(3/(10δ)) a h ≤ F ≤ (1/δ) a h` and `ln a ≤ 2 μ_max(U) + 4 ln Θ₀(N) + C δ²`, in
  `2^(C log² 2N) (m_* β)^C` steps on average, where `m_* = ⌈(2N/η)^(C δ²) 2^(C δ⁴)⌉`.
* Theorem 25.1: let `ν` have `a_g` columns of length `g`, `p_U(ν) = ∑ a_g p_U(g)` and
  `𝖽(ν) = ∏_(a<b) (ν_a - ν_b + b - a)`. Over any number field the maximal slope of the Weyl module `L_ν(U)` satisfies
  `∑ a_g deg W_g ≤ μ_max(L_ν(U)) ≤ p_U(ν) + (ln 𝖽(ν))/2`; over `𝓞_N` the least `ln ‖φ‖_T` of an integral form lies
  between `2 μ_max(L_ν(U))` and `2 p_U(ν) + ln (4 N³ r³ 𝖽(ν))`, where `r` is the rank.
* Certificates are sound (Corollary 15.14) and exist for the canonical filtration (Corollary 25.17).
* Remark 24.10: Theorem A and Corollary 24.8 hold for these lattices. Theorem A and Corollaries 24.8 and 24.9, which
  this part proves for module lattices, stand in `PartTwo`.

**What is assumed.** Nothing. The programs work with every sampling oracle; their steps are bounded for the Gaussian
ones, which exist if the constant `c` of the oracle is at least `5` (`GaussianOraclesExist` in `PartTwo`).

**How to read.** A lattice of rank `δ` lies in `E^δ`; without a third argument, `HermitianLattice E ι` has
metrics at the real places, which are all places of `E_N`. Statements over `E_N` are made for one copy of the field
with its basis, which is unique up to isomorphism (`ForCosineFields`). The terms of the canonical filtration are
defined by the vertices of the polygon (`IsTerm`). Forms on a Weyl module are matrices on the whole of `𝒯_ν`, read on
the module. Maximal slopes are extended reals. Lean's `log` is `ln`. Time is counted in steps of the machine, and a call
of the oracle costs steps for all its bits. Inputs, calls and answers are measured by the lengths of their strings
(`bitSize`).

**Where things are.** `Hermitian` has lattices over number fields, polygons, the fields `E_N`, Weyl modules and
certificates; `Notions` has their strings and sampling oracles; below, how inputs and outputs are written. In
`PaperDetails/P01/PartThree`: Theorems 15.12, 17.16, 20.16, 21.2, 22.4 and 24.5 and Propositions 16.6, 21.14 and
23.5, which are steps of the proofs, with their constructions; the example of Remark 24.10; `IsTerm` by semistable
quotients. Differences from the print: `docs/departures.md`. -/

@[expose] public section

/-! ## Inputs and outputs of the programs of Theorem 14.1 and Remark 24.10

An element of `E_N` is written by its coordinates in the basis `θ` (Definition C.2). -/

namespace QL.P01

open Matrix Real NumberField Module

/-! ### How lattices, submodules and forms are written -/

/-- A lattice `⨁ 𝔞_i e_i` of rank `δ` as it is written: for each ideal `𝔞_i` a number `d` and a basis of `d 𝔞_i`, and
the Gram matrix of the metric. -/
abbrev WrittenLattice (N δ : ℕ) : Type :=
  (Fin δ → ℕ × Matrix (Fin N) (Fin N) ℤ) × Matrix (Fin δ) (Fin δ) (Fin N → ℚ)

variable {N δ : ℕ} {E : Type} [Field E] [NumberField E] (θ : Basis (Fin N) ℚ E) (x : WrittenLattice N δ)

/-- The `j`-th vector of the written `ℤ`-basis of `𝔞_i`. -/
noncomputable def idealVector (i : Fin δ) (j : Fin N) : E := θ.equivFun.symm fun t => (x.1 i).2 j t / (x.1 i).1

/-- Definition C.2: `x` is the encoding of `U`; each `d` is least with `d 𝔞_i ⊆ 𝓞`, and the bases are in Hermite normal
form. -/
def IsEncodingOf (U : HermitianLattice E (Fin δ)) : Prop :=
  (∀ i, IsHNF (x.1 i).2 ∧
    IsLeast {d : ℕ | 1 ≤ d ∧ ∀ j, IsIntegral ℤ (d * idealVector θ x i j)} (x.1 i).1) ∧
    (∀ y, y ∈ U.carrierModule ↔ ∀ i, y i ∈ Submodule.span ℤ (Set.range (idealVector θ x i))) ∧
    U.metric.Over (x.2.map θ.equivFun.symm)

/-- The vector whose coordinates in the written `ℤ`-basis of the lattice form the list `row`; missing entries count as
`0`, and entries after the first `δ N` are not read. -/
noncomputable def rowVector (row : List ℤ) (i : Fin δ) : E := ∑ j : Fin N, row.getD (i * N + j) 0 • idealVector θ x i j

/-- The vectors with these coordinates generate `W` over `ℤ`. -/
def Generate {U : HermitianLattice E (Fin δ)} (rows : List (List ℤ)) (W : U.SaturatedSubmodule) : Prop :=
  W.1.restrictScalars ℤ = .span ℤ {y | y ∈ rows.map (rowVector θ x)}

/-- The rows of a matrix with `n` columns in Hermite normal form. -/
def AreHNFRows (n : ℕ) (rows : List (List ℤ)) : Prop :=
  ∃ (r : ℕ) (H : Matrix (Fin r) (Fin n) ℤ), IsHNF H ∧ rows = List.ofFn fun i => List.ofFn (H i)

/-- The semistandard tableaux of shape `ν`; their coordinates determine a vector of `V_ν` (Lemma 20.10). -/
abbrev SemistandardTableau (ν : Fin δ → ℕ) : Type := {A : Tableau ν // IsSemistandard A}

noncomputable instance {ν : Fin δ → ℕ} : Enc (SemistandardTableau ν) := inferInstance

open Classical in
/-- The form `∑ φ_(Q,Q') x_Q y_Q'` in the coordinates at the semistandard tableaux, as a form on `𝒯_ν`
(Definition C.7). -/
noncomputable def onTableaux {ν : Fin δ → ℕ} (φ : Matrix (SemistandardTableau ν) (SemistandardTableau ν) E) :
    Matrix (Tableau ν) (Tableau ν) E :=
  of fun A B => if h : IsSemistandard A ∧ IsSemistandard B then φ ⟨A, h.1⟩ ⟨B, h.2⟩ else 0

/-! ### The output in Theorem 14.1 -/

/-- What the algorithm returns: a chain `𝒲`, an exponent `m`, forms `φ_g` on the `L_(m ω_g)`, a form `F`, a number
`a`. The rows of `φ_g` are listed in an order of the program's choice, each with its tableau. -/
structure Approximation (N δ : ℕ) where
  chain : List (List (List ℤ))
  exponent : ℕ
  forms : ∀ g : {g : Fin δ // 0 < g.1}, Matrix (SemistandardTableau (exponent • fundamentalWeight δ g.1))
    (SemistandardTableau (exponent • fundamentalWeight δ g.1)) (Fin N → ℚ)
  form : Matrix (Fin δ) (Fin δ) (Fin N → ℚ)
  scale : ℚ
  order : ∀ g : {g : Fin δ // 0 < g.1}, Enumeration (SemistandardTableau (exponent • fundamentalWeight δ g.1))

noncomputable instance : Enc (Approximation N δ) :=
  ⟨fun o => letI := o.order; enc (o.chain, o.exponent, o.forms, o.form, o.scale)⟩

/-- The number `Θ₀(N) = 17 N ln^(1/2)(2 N²)` of Theorem 14.1 (c). -/
noncomputable def roundingFactor (N : ℝ) : ℝ := 17 * N * √(log (2 * N ^ 2))

/-- Theorem 14.1 (a) to (c), where `𝒲` is the chain that the output writes. -/
structure Approximates (U : HermitianLattice E (Fin δ)) (η : ℚ) (C : ℕ) (o : Approximation N δ)
    (𝒲 : List U.SaturatedSubmodule) : Prop where
  /-- (a) the members of `𝒲` are written by their HNF bases (Definition C.2) -/
  written : List.Forall₂ (fun rows W => AreHNFRows (δ * N) rows ∧ Generate θ x rows W) o.chain 𝒲
  /-- (a) they increase strictly -/
  chain : 𝒲.Pairwise (·.1 < ·.1)
  /-- (a) they are terms of the canonical filtration -/
  terms : ∀ W ∈ 𝒲, IsTerm U W
  /-- (a) a term of rank `g` with `μ_g - μ_(g+1) > 3η/8` is among them, where `μ_g = p_U(g) - p_U(g - 1)` -/
  gaps : ∀ W, IsTerm U W → W.1 ≠ ⊥ → W.1 ≠ U.carrierModule → let p := canonicalPolygon U; let g := moduleRank W.1
    3 / 8 * η < p g - p (g - 1) - (p (g + 1) - p g) → W ∈ 𝒲
  /-- (b) `δ² ≤ m ≤ m♯` -/
  exponent : δ ^ 2 ≤ o.exponent ∧ o.exponent ≤ ⌈C * δ ^ 2 * log (2 * δ * N / η) / η⌉₊
  /-- (b) the forms `φ_g` certify that `p_U ≤ p_𝒲 + 3η/16` -/
  certificate : ∃ φ, IsCertificate U {W | W ∈ 𝒲} (3 / 16 * η) o.exponent φ ∧
    ∀ g, φ g.1 = onTableaux ((o.forms g).map θ.equivFun.symm)
  /-- (c) `F` is an integral form with `(3/(10δ)) a h ≤ F ≤ (1/δ) a h` -/
  form : U.IsIntegralForm (o.form.map θ.equivFun.symm) ∧ ∀ v,
    U.IsAtMostAt v ((3 / (10 * δ) * o.scale : ℝ) • U.metric.gram v) ((o.form.map θ.equivFun.symm).map v) ∧
    U.IsAtMostAt v ((o.form.map θ.equivFun.symm).map v) ((1 / δ * o.scale : ℝ) • U.metric.gram v)
  /-- (c) `ln a ≤ 2 p_𝒲(1) + 4 ln Θ₀(N) + C δ²` -/
  scale : log o.scale ≤ 2 * polygonOf U {W | W ∈ 𝒲} 1 + 4 * log (roundingFactor N) + C * δ ^ 2
  /-- (c) `p_𝒲(1) ≤ μ_max(U)` -/
  slope : polygonOf U {W | W ∈ 𝒲} 1 ≤ maxSlope U

/-- The number `m_* = ⌈(2N/η)^(C δ²) 2^(C δ⁴)⌉`. -/
noncomputable def rankBound (C N δ : ℕ) (η : ℚ) : ℕ := ⌈(2 * N / η : ℝ) ^ (C * δ ^ 2) * 2 ^ (C * δ ^ 4)⌉₊

/-! ### The output in Remark 24.10 -/

/-- The chain `Y` of sublattices, each given by generators over `ℤ` in coordinates, is the canonical filtration of `U`:
its members are saturated submodules, they increase, and they are the terms. -/
def IsFiltrationOver (U : HermitianLattice E (Fin δ)) (Y : List (List (List ℤ))) : Prop :=
  ∃ 𝒲 : List U.SaturatedSubmodule, List.Forall₂ (Generate θ x) Y 𝒲 ∧ 𝒲.Pairwise (·.1 < ·.1) ∧ ∀ W, W ∈ 𝒲 ↔ IsTerm U W

end QL.P01

namespace QL.P01

open Crypto Matrix Real

/-! ## Main theorems -/

/-- Theorem 14.1. One classical program with a sampling oracle is given a lattice `U` of rank `δ ≥ 2` over `𝓞_N` whose
metric is defined over `E_N`, and `0 < η ≤ 1`, in `β` bits; let `m_* = ⌈(2N/η)^(C δ²) 2^(C δ⁴)⌉`
(`rankBound`). For every sampling oracle, every execution that ends returns (`Approximates`) (a) a chain `𝒲` of
terms of the canonical filtration that contains every term at which the slope falls by more than `3η/8`, (b) a
certificate that `p_U ≤ p_𝒲 + 3η/16` (which says that `0` and `U` belong to `𝒲`), and (c) an integral form on `U` that
is nearly a multiple of the metric. (d) The calls have rank at most `m_*` and at most `(m_* β)^C` bits. (e) The
program takes at most `2^(C log² 2N) (m_* β)^C` steps on average if the oracle is Gaussian. The constant `C` may depend
on the constant `c` of the oracle. -/
-- Main statement QL.P01.Theorem_14_1 is cataloged above.

/-- Theorem 25.1 (a). For a lattice `U` of rank `δ` over any number field, a shape `ν ≠ 0` and a chain `W` for `ν`:
`∑ a_g deg W_g ≤ μ_max(L_ν(U)) ≤ p_U(ν) + (ln 𝖽(ν)) / 2`. The metrics stand at all complex embeddings; a totally real
field with real forms is the case of real entries (over the real places: `Theorem_25_1a_detailed` in `PaperDetails`). -/
-- Main statement QL.P01.Theorem_25_1a is cataloged above.

/-- Theorem 25.1 (b). Over `E_N`, `N = 2^k`, the minimum `t` of `ln ‖φ‖_T` over the integral forms `φ` on `L_ν(U)` has
`2 ∑ a_g deg W_g ≤ 2 μ_max(L_ν(U)) ≤ t ≤ 2 p_U(ν) + ln (4 N³ r³ 𝖽(ν))`, where `r` is the rank of `L_ν(U)`. -/
-- Main statement QL.P01.Theorem_25_1b is cataloged above.

/-! ## Further theorems -/

/-- Corollary 15.14 (soundness). A certificate that `p_U ≤ p_𝒲 + η` proves `p_𝒲 ≤ p_U ≤ p_𝒲 + η`. -/
-- Main statement QL.P01.Corollary_15_14 is cataloged above.

/-- Remark 24.10, first sentence. Theorem A and Corollary 24.8 hold for the lattices of rank `δ` over `𝓞_N` whose
metrics are defined over `E_N`, with `N` and `δ` in place of `n` and `k`. Theorem A (b): `verify` rejects every chain of
sublattices other than the canonical filtration. Corollary 24.8: the canonical filtration, its terms given by any
generators, has a certificate. Theorem A (a), (c): `find` returns the canonical filtration, by HNF bases, and a
certificate. The constant `C₀` of `verify` and of the certificate does not depend on the constant `c` of the oracle
(Remark 24.7). -/
-- Main statement QL.P01.Remark_24_10a is cataloged above.

/-- Corollary 25.17. Over `E_N`, `N = 2^k`, let `δ ≥ 2`, `0 < η ≤ 1`, and let `𝒲` consist of the terms of the canonical
filtration of `U`. For every `m ≥ 1` with `3 ln 2N + (5/4) δ² ln (m + δ) ≤ 2 η m`, and for every
`m ≥ 3 δ² ln (2 δ N / η) / η`, there is a certificate that `p_U ≤ p_𝒲 + η` with the exponent `m`. -/
-- Main statement QL.P01.Corollary_25_17 is cataloged above.

end QL.P01
```

</details>

<details>
<summary>PaperDefs/P01/PartTwo.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/PartTwo.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Notions
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.UniformOn
public import Mathlib.RingTheory.Ideal.Operations

/-! # Paper 1, Part 2 (Sections 9 to 13, with Corollaries 24.8 and 24.9): module lattices over `R = ℤ[x]/(xⁿ + 1)`

**What the paper proves.** For module lattices of rank `k` over `R`, in a time that is quasi-polynomial in `n` for
`k ≤ log^O(1) n`:
* Theorem A, Corollary 9.9: the canonical filtration with a certificate, by a classical program with a sampling oracle
  and hence by a quantum program. Corollaries 24.8, 24.9: short certificates exist, and semistability is in NP ∩ coNP
  for bounded rank.
* Theorem B: list decoding up to `nd_min/γ`, SIVP and CVP within `O(k n)`, Gaussian samples of width `ς_ε(r) η_det`.
* Theorems 9.1 and C: search Module-LWE on random instances.
* Theorem D: Module-SIS, and the densest rank-one submodule in rank two, which in an NTRU lattice contains a short key.
* `Abstract_allNoiseRates`, from Proposition 13.5: for large `n`, the worst-case problem that [LS15] reduces to
  Module-LWE, at every noise rate at which polynomially many samples determine the secret.

**What is assumed.** Nothing. The printed hypothesis (Sampler) holds by Corollary 1.5.

**How to read.** A module lattice `Λ` of ring degree `n`, rank `k` and rank `r = k n` over `ℤ` is written as the
Gram matrix of a basis `Λ.b` and the matrix of `ζ` (`Λ.data`); points are written as their coordinates
(`rationalPoint`, `latticePoint`). The input of a quantum program has `κ` words, `β = 64 κ` bits, and `steps C n k κ` is
`2^(C ln² m_*) β^C` with `m_* = (2n)^(C k²) 2^(C k⁴)`; for programs with an oracle and for certificates, `β` counts the
bits (`bitSize`). In `SolvesWithZeroError` the output is right or, with probability at most `1/2`, «failure».
`decodingRatio J` is `v_J`, `successiveNormalizedDet X j` is `nd_j(X)`, and `determinantSmoothing` is `η_det`, the
maximum of `nd` over the quotients (`Equation_11_1` in `PaperDetails`). Time is counted in steps of the machine; the
bounds for the steps also bound the qubits, and a call of an oracle costs steps for all its bits. A filtration with a
certificate is written by HNF bases; other returned sublattices are given by generators.

**Where things are.** The definitions stand below, in `Notions` and in `Common`. `PaperDetails/P01/PartTwo` has
Theorems 10.7 and 11.14, Corollary 13.8 and other steps of the proofs, Remark 9.2, the parameter families of
Section 12.5, and the forms `X_detailed`, which name the algorithms. Differences from the print: `docs/departures.md`.
-/

@[expose] public section

/-! ## Factors in the bounds; lists of points, canonical filtrations and submodules in coordinates -/

namespace QL.P01

open Crypto Matrix Real ModuleLattices

/-! ### Factors and bounds -/

/-- The number `ς_ε(r)` of Definition 11.7. -/
noncomputable def widthFactor (ε : ℝ) (r : ℕ) : ℝ := (√r + √(14 * log (2 / ε))) / √(2 * π)

/-- The number `Φ_r` of Definition 11.7. -/
noncomputable def approximationFactor (r : ℕ) : ℝ := (√r + 7) ^ 2 / (2 * π)

/-- The number `Φ^∞_r` of Theorem D. -/
noncomputable def supremumFactor (r : ℕ) : ℝ := (√r + 7) * √(log (16 * r)) / π

/-- `2^(c log^c n) β^c` for `n = 2^a` and an input of `κ` words: quasi-polynomial in `n`, polynomial in `β`. -/
noncomputable def quasiPolynomial (c a κ : ℕ) : ℝ := 2 ^ (c * a ^ c) * (64 * κ) ^ c

/-! ### Lists of points -/

/-- The list holds `r` linearly independent vectors of `Λ`. -/
def SpansFully (Λ : ModuleLattice) (list : List (Fin Λ.r → ℤ)) : Prop :=
  list.length = Λ.r ∧ LinearIndependent ℝ fun j : Fin list.length => latticePoint Λ.b list[j]

/-- `list` is the list of all `x ∈ Λ` with `‖t - x‖ ≤ ϱ`. -/
def ListsNear (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (ϱ : ℝ) (list : List (Fin Λ.r → ℤ)) : Prop :=
  list.Nodup ∧ ∀ x, x ∈ list ↔ ‖rationalPoint Λ.b t - latticePoint Λ.b x‖ ≤ ϱ

/-! ### Canonical filtrations and their certificates -/

/-- The chain `Y` of sublattices, each given by generators in coordinates, is the canonical filtration of `Λ`. -/
def IsFiltrationOf (Λ : ModuleLattice) (Y : List (List (Fin Λ.r → ℤ))) : Prop :=
  IsCanonicalList (spannedLattice Λ.b) (Y.map (sublattice Λ.b))

/-- The same, and each term is written as its basis in Hermite normal form. -/
def IsWrittenFiltration (Λ : ModuleLattice) (Y : List (List (Fin Λ.r → ℤ))) : Prop :=
  (∀ W ∈ Y, IsHNF (.of W.get)) ∧ IsFiltrationOf Λ Y

/-- `verify` is a deterministic polynomial-time program that rejects, with every string, every chain `Y` other than the
canonical filtration (Theorem A (b)). -/
def IsSoundVerifier (verify : Prog Empty Empty) (C : ℕ) : Prop :=
  PolyTime verify C ∧
    ∀ (Λ : ModuleLattice) Y (string : List Bool), ¬IsFiltrationOf Λ Y → Maps verify C (Λ.data, Y, string) false

/-- The string is a short certificate for `Λ` and `Y`. -/
abbrev IsCertificateFor (verify : Prog Empty Empty) (C : ℕ) (Λ : ModuleLattice) (Y : List (List (Fin Λ.r → ℤ))) :
    List Bool → Prop := IsShortCertificate verify C Λ.k Λ.n Λ.data Y

/-! ### Submodules of rank one -/

/-- `L` is a submodule of `Λ` of rank one over `R`, that is of rank `n` over `ℤ`. -/
def IsRankOneSubmodule (Λ : ModuleLattice) (L : Submodule ℤ (EuclideanSpace ℝ (Fin Λ.r))) : Prop :=
  L ≤ spannedLattice Λ.b ∧
    (∀ x, rationalPoint Λ.b x ∈ L ↔ rationalPoint Λ.b (Λ.Z *ᵥ x) ∈ L) ∧ latticeRank L = Λ.n

/-- The same, and `L` is saturated. -/
def IsSaturatedRankOne (Λ : ModuleLattice) (L : Submodule ℤ (EuclideanSpace ℝ (Fin Λ.r))) : Prop :=
  IsRankOneSubmodule Λ L ∧ IsSaturated L (spannedLattice Λ.b)

end QL.P01

/-! ## Classical programs with a filtration oracle

A call of the oracle exchanges one word. The program sends the string of a query bit by bit, then fetches the string of
the answer bit by bit; `bit` is the bit that a word holds, if any, and `pending log` are the bits sent and fetched since
the last answer ended. -/

namespace QL.P01

open Crypto Matrix Real Common Letter ModuleLattices

/-- The filtration oracle on strings: the answer to a module lattice is its canonical filtration. There is such an
oracle (`FiltrationOraclesExist`). -/
def IsFiltrationOracle (answer : List Bool → List Bool) : Prop :=
  ∀ X : ModuleLattice, ∃ Y, answer (bitsOf X.data) = bitsOf Y ∧ IsWrittenFiltration X Y

/-- After the calls `log`, a call that fetches gets the next bit of the answer to the string that has been sent, and no
bit after the last one; a call that sends gets no bit. -/
noncomputable def nextLetter (answer : List Bool → List Bool) (log : List (BitVec 64 × BitVec 64)) (q : BitVec 64) :
    BitVec 64 :=
  word 64 (bitsOf ((bit q).elim (answer (pending log).1)[(pending log).2.length]? fun _ => none))

/-- Definition 9.10. Given `x` and a filtration oracle, the classical program `P` halts within `steps` steps: the list
`run.side.log` of its calls of the coin is empty, the first `m` bits `run.out` of its output say a `good` value, and the
list `run.side.base.log` of its calls of the oracle holds queries that are module lattices whose list is `allowed`. -/
def WithFiltrationOracle {α β : Type} [Enc α] [Enc β] (P : OracleProgram) (x : α) (steps : ℝ)
    (allowed : List ModuleLattice → Prop) (good : β → Prop) : Prop :=
  P.classical ∧ ∀ answer, IsFiltrationOracle answer → ∃ m, ∀ N : ℕ, steps ≤ N →
    ∀ 𝒪 : Oracle (oracleAndCoin 64), (∀ t q, 𝒪 (some none) t q = nextLetter answer t.base.log q) →
      ∀ run ∈ runsWith P [(wordsOf x).length] N (wordsOf x) 𝒪 m, run.halted ∧ run.side.log = [] ∧
        (∃ y, good y ∧ Says run.out y) ∧
          ∃ queries, allowed queries ∧ queriesMade run.side.base.log = queries.map (bitsOf ·.data)

/-- The queries of Theorem 11.14 (b): at most one of each ring degree; of ring degree `n` and rank `k + 1`, or of ring
degree `n / 2^h`, `1 ≤ h ≤ log n`, and rank at most `2 J - 1`; each of at most `bits` bits. -/
def AreDecodingQueries (n k J bits : ℕ) (queries : List ModuleLattice) : Prop :=
  (queries.map (·.n)).Nodup ∧ ∀ X ∈ queries, bitSize X.data ≤ bits ∧
    (X.n = n ∧ X.k = k + 1 ∨ ∃ h, 1 ≤ h ∧ h ≤ n.log2 ∧ X.n = n / 2 ^ h ∧ X.k ≤ 2 * J - 1)

end QL.P01

/-! ## Module-LWE, NTRU lattices, and the problem M-SLWE of [LS15] (Sections 9, 12 and 13)

`R = ℤ[X]/(Xⁿ + 1)`, `n = 2^a`. -/

namespace QL.P01

open Crypto Matrix Real

/-! ### Instances, and the hypotheses of Theorems 9.1 and C -/

namespace ModuleLWE

open MeasureTheory ProbabilityTheory Negacyclic
open ModuleLattices (decodingRatio leastListIndex decodingRank steps)

/-- All sets of elements of `R/qR` are measurable. -/
scoped instance {n q : ℕ} : MeasurableSpace (NegacyclicMod n q) := ⊤

/-- Pairs `(s, e) ∈ R^d × R^m`. -/
abbrev Solution (d m n : ℕ) : Type := (Fin d → Negacyclic ℤ n) × (Fin m → Negacyclic ℤ n)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

section
variable {d m n q : ℕ} [NeZero n]

/-- `A s + e` modulo `q`. -/
noncomputable def sample (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (p : Solution d m n) :
    Fin m → NegacyclicMod n q :=
  A *ᵥ reduceVector q p.1 + reduceVector q p.2

/-- The `(d + m) n` coefficients of `(s, e)`. -/
noncomputable def Solution.coefficient (p : Solution d m n) (i : (Fin d ⊕ Fin m) × Fin n) : ℤ :=
  (Sum.elim p.1 p.2 i.1).coefficients i.2

/-- The point `(ω s, e)`; its norm is `‖(s, e)‖_ω`. -/
noncomputable def Solution.point (ω : ℝ) (p : Solution d m n) : EuclideanSpace ℝ ((Fin d ⊕ Fin m) × Fin n) :=
  .toLp 2 fun i => Sum.elim (fun _ => ω) (fun _ => 1) i.1 * p.coefficient i

/-- The output is the list of all solutions `(s, e)` of `u = A s + e` with `‖(s, e)‖_ω ≤ ϱ`, or generators `(x, y)`,
`y ≡ A x`, of a sublattice `W ≠ 0` of `Λ_A^ω` with `nd W ≤ c`. -/
def Decodes (ω : ℝ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (u : Fin m → NegacyclicMod n q) (ϱ c : ℝ) :
    List (Solution d m n) ⊕ List (Solution d m n) → Prop :=
  Sum.elim (fun l => l.Nodup ∧ ∀ p, p ∈ l ↔ u = sample A p ∧ ‖p.point ω‖ ≤ ϱ) fun l =>
    (∀ p ∈ l, reduceVector q p.2 = A *ᵥ reduceVector q p.1) ∧ (∃ p ∈ l, p ≠ 0) ∧
      Euclid.normalizedDet (Submodule.span ℤ (Solution.point ω '' {p | p ∈ l})) ≤ c

/-- The coefficients of `p = (s, e)` are independent random variables. -/
def HasIndependentCoefficients (p : Ω → Solution d m n) : Prop :=
  (∀ i, AEMeasurable (fun ω => (p ω).coefficient i) μ) ∧ iIndepFun (fun i ω => (p ω).coefficient i) μ

end

/-- `θ_q`, whose `n`-th power is the number of ideals of `R` that divide `q`. -/
noncomputable def idealCountRoot (n q : ℕ) : ℝ :=
  (Nat.card {𝔞 : Ideal (Negacyclic ℤ n) // 𝔞 ∣ Ideal.span {(q : Negacyclic ℤ n)}} : ℝ) ^ (n : ℝ)⁻¹

/-- `𝔼 x² ≤ σ²` -/
def SecondMoment (x : Ω → ℤ) (σ : ℝ) : Prop :=
  Integrable (fun ω => (x ω : ℝ) ^ 2) μ ∧ ∫ ω, (x ω : ℝ) ^ 2 ∂μ ≤ σ ^ 2

/-- The numbers in Theorem C: `n = 2^a`, the ranks, `q`, `γ₀`, `η` and `ω²`. -/
structure Numbers : Type where
  (a d m q : ℕ) (γ₀ η ωsq : ℚ)

namespace Numbers

variable (x : Numbers)

/-- The degree. -/
abbrev n : ℕ := 2 ^ x.a
/-- `k = d + m` -/
abbrev k : ℕ := x.d + x.m
/-- The scaling factor. -/
noncomputable abbrev ω : ℝ := √x.ωsq

/-- The ranges of the numbers. -/
def Valid : Prop := 1 ≤ x.d ∧ 1 ≤ x.m ∧ 2 ≤ x.q ∧ 1 < x.γ₀ ∧ 0 < x.η ∧ x.η ≤ 1 ∧ 1 ≤ x.ωsq

/-- `P`, given `q`, `γ₀`, `η`, `ω²`, `A` and `u` in any number `κ` of words that hold them, `β = 64 κ`, returns a
`good` output with zero error within `2^(C ln² m_*) β^C` steps; `m_*` is formed for the rank
`k_* = max {k + 1, 2J - 1}`, where `J` is the least integer with `v_J < γ₀`. -/
def Computes (P : Prog Empty Empty) (C : ℕ) (A : Matrix (Fin x.m) (Fin x.d) (NegacyclicMod x.n x.q))
    (u : Fin x.m → NegacyclicMod x.n x.q)
    (good : List (Solution x.d x.m x.n) ⊕ List (Solution x.d x.m x.n) → Prop) : Prop :=
  ∀ κ, SolvesWithZeroError P κ (x.q, x.γ₀, x.η, x.ωsq, A, u) (steps C x.n (decodingRank x.k x.γ₀) κ) good

/-- `σ = σ_s^(d/k) σ_e^(m/k)` -/
noncomputable def meanWidth (σs σe : ℝ) : ℝ := σs ^ ((x.d : ℝ) / x.k) * σe ^ ((x.m : ℝ) / x.k)

/-- The hypotheses on the widths `σ_s`, `σ_e = ω σ_s` and the number `B₀`. -/
structure HasSmallRatio (σs σe B₀ : ℝ) : Prop where
  pos : 0 < σs
  ratio : σe / σs = x.ω
  one_le : 1 ≤ B₀
  /-- (Small ratio) -/
  small : x.meanWidth σs σe / x.q ≤ (x.q : ℝ) ^ (-(x.d : ℝ) / x.k) / (2 ^ (x.η : ℝ) * x.γ₀ * √(x.k * x.n))

/-- (Large modulus): `θ_q t₀^k ≤ (q/ω)^(dm/k)` for `t₀ = 10 (ln n + 2)` -/
def HasLargeModulus : Prop :=
  idealCountRoot x.n x.q * (10 * (log x.n + 2)) ^ x.k ≤ (x.q / x.ω) ^ ((x.d * x.m : ℝ) / x.k)

/-- A list of at most `(1 + 2/v_J)^(J-1)` members that contains `p`; for `γ₀ > 2` it consists of `p` alone. -/
def IsShortList (p : Solution x.d x.m x.n) (y : List (Solution x.d x.m x.n) ⊕ List (Solution x.d x.m x.n)) : Prop :=
  ∃ l, y = .inl l ∧ p ∈ l ∧ (2 < x.γ₀ → l = [p]) ∧
    l.length ≤ (1 + 2 / decodingRatio (leastListIndex x.γ₀)) ^ (leastListIndex x.γ₀ - 1)

/-- The first term of the bounds for the probability. -/
noncomputable def badMatrices : ℝ := 12 * (3 / 2) ^ x.k * log (2 * x.q) * exp (-(x.η * x.n) / 5)

variable (σs σe B₀ : ℝ) (A : Ω → Matrix (Fin x.m) (Fin x.d) (NegacyclicMod x.n x.q)) (p : Ω → Solution x.d x.m x.n)

/-- The hypotheses of Theorem C on `A` and `p = (s, e)`. -/
structure Sampled : Prop where
  uniform : HasLaw A (uniformOn Set.univ) μ
  independent : HasIndependentCoefficients μ p
  secret : ∀ i t, SecondMoment μ (fun ω => (p ω).coefficient (.inl i, t)) σs
  error : ∀ i t, SecondMoment μ (fun ω => (p ω).coefficient (.inr i, t)) σe

/-- The hypotheses of Theorem C (c) on `n`, `q`, `A`, `p = (s, e')` and the rounding `χ`; `z.2` is a uniform residue. -/
structure SampledForRounding (χ : ZMod x.q → ℤ) : Prop where
  degree : 2 ≤ x.n
  prime : x.q.Prime
  uniform : HasLaw A (uniformOn Set.univ) μ
  independent : HasIndependentCoefficients μ p
  apart : IndepFun A (fun ω => (p ω).coefficient) μ
  secret : ∀ i t, SecondMoment μ (fun ω => (p ω).coefficient (.inl i, t)) σs
  secret_le : ∀ i t, ∀ᵐ ω ∂μ, |((p ω).coefficient (.inl i, t) : ℝ)| ≤ B₀ * σs
  small : B₀ * σs ≤ √(x.q / x.n)
  error : ∀ i t, SecondMoment (μ.prod (uniformOn Set.univ))
    (fun z : Ω × Fin x.q => (p z.1).coefficient (.inr i, t) + χ (z.2 : ℕ)) σe
  error_le : ∀ i t, ∀ᵐ z : Ω × Fin x.q ∂μ.prod (uniformOn Set.univ),
    |(((p z.1).coefficient (.inr i, t) + χ (z.2 : ℕ) : ℤ) : ℝ)| ≤ B₀ * σe

/-- The bound for the probability in (a) and (b); the last term is `p₀`. -/
noncomputable def failure : ℝ :=
  x.badMatrices + exp (-x.η ^ 2 * (x.k * x.n) / B₀ ^ 4) + μ.real {ω |
    (∃ i t, B₀ * σs < |((p ω).coefficient (.inl i, t) : ℝ)|) ∨ ∃ i t, B₀ * σe < |((p ω).coefficient (.inr i, t) : ℝ)|}

/-- The bound for the probability in (c). -/
noncomputable def failureRounded : ℝ :=
  x.badMatrices + 2 * exp (-x.η ^ 2 * (x.k * x.n) / (2 * B₀ ^ 4)) + μ.real {ω | (p ω).1 = 0}

/-- `e^(-η/3) λ_q ≤ γ₀ ϱ ≤ e^(-η/4) λ_q` for `λ_q = ω^(d/k) q^(m/k)`, the normalized determinant of `Λ_A^ω`. -/
def IsRadius (ϱ : ℝ) : Prop :=
  let scale := x.ω ^ ((x.d : ℝ) / x.k) * (x.q : ℝ) ^ ((x.m : ℝ) / x.k)
  exp (-x.η / 3) * scale ≤ x.γ₀ * ϱ ∧ x.γ₀ * ϱ ≤ exp (-x.η / 4) * scale

end Numbers

end ModuleLWE

/-! ### NTRU lattices -/

/-- The pair `(u, v)` as the point of its `2 n` coefficients, as above for `d = m = 1` and `ω = 1`: `M_h` is `Λ_A^1` for
`A = (h)`. -/
noncomputable def pairPoint {n : ℕ} [NeZero n] (u v : Negacyclic ℤ n) : EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) × Fin n) :=
  ModuleLWE.Solution.point 1 (fun _ => u, fun _ => v)

/-- Definition 13.7: the NTRU lattice `M_h = {(u, v) ∈ R² : v ≡ u h mod q}`. -/
noncomputable def ntruLattice {n q : ℕ} [NeZero n] (h : NegacyclicMod n q) :
    Submodule ℤ (EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) × Fin n)) :=
  .span ℤ {x | ∃ u v, x = pairPoint u v ∧ Negacyclic.reduceCoefficients q v = Negacyclic.reduceCoefficients q u * h}

/-- The saturated rank-one submodule of `M_h` that contains `(f, g) ≠ 0`: the `(u, v) ∈ M_h` with `u g = v f`. -/
noncomputable def ntruSubmodule {n q : ℕ} [NeZero n] (h : NegacyclicMod n q) (f g : Negacyclic ℤ n) :
    Submodule ℤ (EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) × Fin n)) :=
  .span ℤ {x ∈ ntruLattice h | ∃ u v, x = pairPoint u v ∧ u * g = v * f}

/-! ### M-SLWE (Definition 13.4) -/

open Filter MeasureTheory ProbabilityTheory

/-- `f(n) = ω(√(ln n))`, where `n` ranges over the powers of two. -/
def GrowsFasterThanRootLog (f : ℕ → ℝ) : Prop := Tendsto (fun a : ℕ => f (2 ^ a) / √(log (2 ^ a : ℕ))) atTop atTop

/-- `K_ℝ / R^∨`, in coefficients: `R^∨ = (1/n) R`. -/
abbrev Torus (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) ⧸ ((Euclid.integerLattice (Fin n)).comap (LinearMap.lsmul ℤ _ n)).toAddSubgroup

/-- The image of `x ∈ K_ℝ` under the embedding that maps `ζ` to `exp (π i (2 j + 1) / n)`. -/
noncomputable def embedding {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℂ :=
  ∑ i : Fin n, x i * Complex.exp (π * Complex.I * (2 * j + 1) / n) ^ (i : ℕ)

/-- The elliptical Gaussian distribution with the widths `r j` in the canonical embedding, modulo `R^∨`. -/
noncomputable def elliptical {n : ℕ} (r : Fin n → ℝ) : Measure (Torus n) :=
  ((volume.withDensity fun x => .ofReal (∏ j, exp (-π * ‖embedding x j‖ ^ 2 / r j ^ 2)))[|Set.univ]).map
    QuotientAddGroup.mk

/-- The law of a sample `(a, (1/q) ∑ aᵢ sᵢ + e)` of M-SLWE: `a` is uniform in `(R/q)^d` and `e` has the law `ψ`. The
secret `s ∈ (R^∨ / q R^∨)^d` is written as `n s ∈ (R/q)^d`. -/
noncomputable def sampleLaw {n q d : ℕ} [NeZero n] (s : Fin d → Fin n → ZMod q) (ψ : Measure (Torus n)) :
    Measure ((Fin d → Fin n → ZMod q) × Torus n) :=
  ((uniformOn Set.univ).prod ψ).map fun (a, e) => (a, QuotientAddGroup.mk
    (.toLp 2 fun j => ((∑ i, Negacyclic.ofCoefficients (a i) * Negacyclic.ofCoefficients (s i)).coefficients j).val /
      (q * n : ℝ)) + e)

/-- Some randomized map `𝒜`, of any running time, finds every secret from at most `M` samples with probability at least
`p`, for all elliptical Gaussians of widths at most `α` (conjugate embeddings `j`, `n - 1 - j` have one width). -/
def SamplesDetermineSecret (n q d : ℕ) [NeZero n] (α : ℝ) (M : ℕ) (p : ℝ) : Prop :=
  ∃ m ≤ M, ∃ 𝒜 : ProbabilityTheory.Kernel (Fin m → (Fin d → Fin n → ZMod q) × Torus n) (Fin d → Fin n → ZMod q),
    IsMarkovKernel 𝒜 ∧ ∀ (s : Fin d → Fin n → ZMod q) (r : Fin n → ℝ), (∀ j, 0 < r j ∧ r j ≤ α ∧ r j.rev = r j) →
      p ≤ (𝒜 ∘ₘ Measure.pi fun _ : Fin m => sampleLaw s (elliptical r)).real {s}

end QL.P01

namespace QL.P01

open Crypto Matrix Real ModuleLattices

/-! ## Main theorems

### The canonical filtration -/

/-- What Theorem A says of its programs. (b) The polynomial-time program `verify` accepts no other chain. (a), (c) The
classical program `find` returns the canonical filtration and a certificate for every sampling oracle, calls it on
instances of rank at most `m_*` and of at most `(m_* β)^C` bits, and takes at most `2^(C ln² 2n) (m_* β)^C` steps on
average if the oracle is Gaussian. Only `C` depends on the constant `c_s`; the constant `C₀` of the certificate does not
(Remark 24.7). -/
def MeetsTheoremA (find : OracleProgram) (verify : Prog Empty Empty) (C₀ : ℕ) : Prop :=
  IsSoundVerifier verify C₀ ∧ ∀ cs, ∃ C : ℕ, ∀ Λ : ModuleLattice,
    let β := bitSize Λ.data
    let m := samplingRank C Λ.n Λ.k
    WithSamplingOracle find cs Λ.data
      (fun (Y, string) => IsWrittenFiltration Λ Y ∧ IsCertificateFor verify C₀ Λ Y string) m ((m * β) ^ C)
      (2 ^ (C * log (2 * Λ.n) ^ 2) * (m * β) ^ C)

/-- Theorem A: computation and certification of the canonical filtration, given a sampling oracle. -/
-- Main statement QL.P01.Theorem_A is cataloged above.

/-- For `c ≥ 5` there are Gaussian sampling oracles (proof of Corollary 24.8). -/
-- Main statement QL.P01.GaussianOraclesExist is cataloged above.

/-- Corollary 9.9: a quantum program computes the canonical filtration and a certificate with zero error, within
`2^(C ln² m_*) β^C` steps and qubits; the polynomial-time program `verify` accepts no other chain. -/
-- Main statement QL.P01.Corollary_9_9 is cataloged above.

/-- Corollary 24.8. The canonical filtration of every module lattice, its terms given by any generators, has a string of
at most `(2kn)^(C k²) β^C` bits that the program `verify` of Theorem A accepts. -/
-- Main statement QL.P01.Corollary_24_8 is cataloged above.

/-- Corollary 24.9. For module lattices of rank at most `k₀`, the set of the semistable ones is in NP ∩ coNP, and so is
the set of triples `(Λ, j, λ²)` with `1 ≤ j ≤ r`, `λ² > 0` and `nd_j(Λ) ≤ λ`. -/
-- Main statement QL.P01.Corollary_24_9 is cataloged above.

/-! ### Decoding, SIVP, CVP, Gaussian samples -/

/-- Theorem B (a): list decoding up to the distance `nd_min(Λ)/γ`. The output is `ϱ²` and the list of all `x ∈ Λ` with
`‖t - x‖ ≤ ϱ`. -/
-- Main statement QL.P01.Theorem_Ba is cataloged above.

/-- What Theorem B (b) says of `P`: it computes independent vectors with `‖y_j‖ ≤ Φ_r nd_j(Λ) ≤ Φ_r λ_j(Λ)`. -/
def MeetsTheoremBb (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (Λ : ModuleLattice) κ,
    SolvesWithZeroError P κ Λ.data (steps C Λ.n (Λ.k + 1) κ) fun list =>
      SpansFully Λ list ∧ ∀ j : Fin list.length,
        ‖latticePoint Λ.b list[j]‖ ≤ approximationFactor Λ.r * successiveNormalizedDet (spannedLattice Λ.b) (j + 1) ∧
        approximationFactor Λ.r * successiveNormalizedDet (spannedLattice Λ.b) (j + 1) ≤
          approximationFactor Λ.r * successiveMinimum (spannedLattice Λ.b) (j + 1)

/-- Theorem B (b): approximate SIVP. -/
-- Main statement QL.P01.Theorem_Bb is cataloged above.

/-- Theorem B (c): approximate CVP. The output is the point `y` and the number `L²`. -/
-- Main statement QL.P01.Theorem_Bc is cataloged above.

/-- What Theorem B (d) says of `P`: it returns a sample within statistical distance `ε` of the discrete Gaussian
`D_{Λ,ς,c}`, for `ς ≥ ς_ε(r) η_det(Λ)`; the width `ς` is given by its square. -/
def MeetsTheoremBd (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (Λ : ModuleLattice) (c : Fin Λ.r → ℚ) (ε widthSq : ℚ) κ, 0 < ε → ε ≤ 1 / 2 → 0 < widthSq →
    widthFactor ε Λ.r * determinantSmoothing (spannedLattice Λ.b) ≤ √widthSq →
      Returns P κ (Λ.data, c, ε, widthSq) (steps C Λ.n (Λ.k + 1) κ) (steps C Λ.n (Λ.k + 1) κ)
        (Samples (gaussianShare fun x => ‖latticePoint Λ.b x - rationalPoint Λ.b c‖ ^ 2 / widthSq) ε)

/-- Theorem B (d): Gaussian samples. -/
-- Main statement QL.P01.Theorem_Bd is cataloged above.

/-! ### Module-LWE -/

open Filter MeasureTheory ProbabilityTheory ModuleLWE

/-- Theorem 9.1: one quantum program solves search Module-LWE with short secret. It is given `q`, `A` and `A s + e` in
`κ` words, so `β = 64 κ`. The bounds for the steps and for «failure» hold on every input. Under the two inequalities,
every output other than «failure» is `p = (s, e)`, except with the printed probability over `A`, `s`, `e`. -/
-- Main statement QL.P01.Theorem_9_1 is cataloged above.

/-- Theorem C, the assertions on the program: one quantum program `P` decodes Module-LWE with zero error within
`2^(C ln² m_*) β^C` steps (`Numbers.Computes`). The radius `ϱ` depends on `d`, `m`, `q`, `ω`, `γ₀`, `η` only. On every
instance, whatever the modulus (the text after the theorem), `P` returns the list of all solutions of norm at most `ϱ`,
or generators `(x, y)`, `y ≡ A x`, of a sublattice `W ≠ 0` of `Λ_A^ω` with `nd W ≤ γ₀ ϱ`. Under (Large modulus) and
(Small ratio), `P` returns a list of at most `(1 + 2/v_J)^(J-1)` members with the solution, for `γ₀ > 2` the
solution alone, except with the printed probability: (a) on random instances; (b) on the matrix `A' = -A A₁⁻¹` and the
vector `u' = u + A' u₁` that come from samples `u₁ = A₁ s₀ + s`, `u = A s₀ + e`, conditionally on an invertible `A₁`,
where the secret `s₀` may depend on the other choices; (c) on rounded samples, where for `v = A s + e'` the error is
`e' + χ(v)` and the sample is `v + χ(v)`. -/
-- Main statement QL.P01.Theorem_C is cataloged above.

/-- Theorem C (b), the assertions on `A₁`: if it is invertible, then `s₀ = A₁⁻¹ (u₁ - s)`; a uniform `A₁` is invertible
with probability at least `1/2` for an odd prime `q`, and at least `1/(8 ln^(1/2) 2q)` for every `q ≥ 2`. -/
-- Main statement QL.P01.Theorem_C_invertible is cataloged above.

/-! ### Module-SIS and rank two -/

/-- Theorem D (a). For `1 ≤ d < k`, `q ≥ 2` and every matrix `A` over `R/q`, a quantum algorithm computes with zero
error a vector `y ≠ 0` of `R^k` with `A y = 0` modulo `q`, `‖y‖ ≤ Φ_(kn) q^(d/k)` and `‖y‖_∞ ≤ Φ^∞_(kn) q^(d/k)`.
(On coefficient vectors this is the problem `ModuleSIS` of paper 2.) -/
-- Main statement QL.P01.Theorem_Da is cataloged above.

/-- What Theorem D (b) says of its programs. For a module lattice `M` of rank two, the quantum program `P` returns with
zero error a chain of HNF bases and a certificate; the polynomial-time program `verify` accepts no chain but the
canonical filtration. The chain is `0 ⊊ L ⊊ M` with the unique saturated rank-one submodule `L` with `nd L < nd M`, if
there is one. Otherwise it is `0 ⊊ M`, so the string certifies that `M` is semistable. -/
def MeetsTheoremDb (P verify : Prog Empty Empty) (C : ℕ) : Prop :=
  IsSoundVerifier verify C ∧ ∀ (Λ : ModuleLattice) κ, Λ.k = 2 →
    let M := spannedLattice Λ.b
    SolvesWithZeroError P κ Λ.data (steps C Λ.n 2 κ) fun ((chain : List (List (Fin Λ.r → ℤ))), string) =>
      (∀ W ∈ chain, IsHNF (.of W.get)) ∧ IsCertificateFor verify C Λ chain string ∧
      ((∃ L, chain.map (sublattice Λ.b) = [⊥, L, M] ∧
        ∀ L', IsSaturatedRankOne Λ L' ∧ normalizedDet L' < normalizedDet M ↔ L' = L) ∨
        chain.map (sublattice Λ.b) = [⊥, M] ∧ ∀ L', IsSaturatedRankOne Λ L' → normalizedDet M ≤ normalizedDet L')

/-- Theorem D (b): the densest rank-one submodule in rank two. -/
-- Main statement QL.P01.Theorem_Db is cataloged above.

/-- The text after Theorem D, on NTRU lattices. Let `L` be the saturated rank-one submodule of `M_h` that contains
`(f, g) ≠ 0` (a secret key, for instance), and `nd L < √q`. The program of Theorem D (b) returns `L` on every module
lattice `Λ` that writes `M_h`, up to an isometry `φ`; and a quantum program that is given `q` and `h` computes
generators of `L` with zero error. -/
-- Main statement QL.P01.Theorem_D_NTRU is cataloged above.

/-! ### The sentences of the abstract on ranks `k ≤ log^O(1) n`

The ring degree is `n = 2^a ≥ 2`, so `a = log n`; for every `b` one constant `c` serves all ranks `k ≤ a^b`. -/

/-- Abstract: the canonical filtration, and SIVP and CVP within factors `O(k n)`. -/
-- Main statement QL.P01.Abstract_smallRanks is cataloged above.

/-- Abstract: for all large `n`, Mod-GIVP with the factor `γ = √(8 N d) f(n) / α` of Proposition 13.5, for
every noise rate `α` at which `n^e` samples determine the secret with probability `n^(-e')`. -/
-- Main statement QL.P01.Abstract_allNoiseRates is cataloged above.

/-- Abstract: in rank two, the densest rank-one submodule `L`, if it is denser than the lattice, as the middle term of a
chain. In an NTRU lattice `M_h` with a key of norm below `√q`, the submodule `L` of the key is the middle term of the
canonical filtration, and `nd L < √q = nd M_h`; so the program of `Theorem_D_NTRU` computes it. -/
-- Main statement QL.P01.Abstract_densestSubmodule is cataloged above.

/-- Abstract, Module-LWE: for all large `n`, rank `d` and `d` samples, independent coefficients in
`[-σ, σ]`, `σ ≥ 1`, and primes `q` with `K d σ² n ≤ q ≤ 2^n`, the output is `p = (s, e)` or «failure», except with
probability `exp(-n/20)` over the instance. -/
-- Main statement QL.P01.Abstract_moduleLWE is cataloged above.

/-- Abstract, Module-SIS: a solution within a factor `O(√(k n))` of the bound `√(k n) q^(d/k)` in
Minkowski's first theorem, for all moduli `q ≥ 2`. -/
-- Main statement QL.P01.Abstract_moduleSIS is cataloged above.

/-! ## Further theorems -/

open Euclid in
/-- Theorem 10.1. Every Euclidean lattice `X` has exactly one chain of primitive sublattices with semistable quotients
of increasing normalized determinants. Isometries of `X` preserve its terms. The chain is the canonical filtration. For
a module lattice of rank `k`, the terms are submodules and `s ≤ k`. -/
-- Main statement QL.P01.Theorem_10_1 is cataloged above.

open Euclid in
/-- Corollary 11.4 (c), for a Euclidean lattice `X` of rank `r ≥ 1`: `nd_j ≤ λ_j`, `λ_1 ≤ √r nd_1` and
`(2/3) nd_r ≤ η_(1/2)`. -/
-- Main statement QL.P01.Corollary_11_4c is cataloged above.

/-- There is a filtration oracle; the two statements below hold for every such oracle. -/
-- Main statement QL.P01.FiltrationOraclesExist is cataloged above.

/-- The existence form of Theorem 11.14, which `PaperDetails` states of Construction 11.13: list decoding reduces to
the canonical filtration. Given `(Λ, t, ϱ², J)` in `β` bits, a deterministic program with a filtration oracle returns
the list of all `x ∈ Λ` with `‖t - x‖ ≤ ϱ`, or a sublattice `W ≠ 0` with `nd(W) ≤ v_J ϱ`; if `v_J ϱ < nd_min(Λ)`, it
returns the list, which has at most `(1 + 2/v_J)^(J-1)` members. It takes at most `2^((J+1)²) β^C` steps and asks at
most one query of each ring degree, of rank `k + 1` or at most `2J - 1`. -/
-- Main statement QL.P01.Statement_listDecoding is cataloged above.

/-- Corollary 12.2: Module-LWE reduces to the canonical filtration. Given `(q, A, u, ω², J, ϱ²)`, a deterministic
program with a filtration oracle returns the list of all solutions `(s, e)` with `‖(ω s, e)‖ ≤ ϱ`, or generators of a
sublattice `W ≠ 0` of `Λ_A^ω = {(ω x, y) : y ≡ A x}` with `nd(W) ≤ v_J ϱ`. The steps and the queries are bounded as in
Theorem 11.14, for `k = d + m`. -/
-- Main statement QL.P01.Corollary_12_2 is cataloged above.

/-- Proposition 13.5 (a), for `Λ` of rank `d = Λ.k` and `N = n d = Λ.r ≥ 9`; `F` is the value `f(n)`, and
`γ = √(8 N d) f(n) / α`. If `α ≤ f(n)/√n`, then `γ ≥ √8 N ≥ (3/2) Φ_N`, and a quantum program solves Mod-GIVP within the
steps of Theorem B (b): it computes `N` linearly independent vectors of norm at most `γ η_ε(Λ)`. Here `ε` is any number
in `(0, 1/2]`; the other printed hypotheses on `f`, `α` and `q` are not needed. -/
-- Main statement QL.P01.Proposition_13_5a is cataloged above.

/-- Proposition 13.5 (b). If `α > f(n)/√n`, the spherical Gaussian of width `α` is within negligible statistical
distance of the uniform distribution on `K_ℝ / R^∨`, and no algorithm solves M-SLWE from `n^e` samples with probability
`n^(-c)`. -/
-- Main statement QL.P01.Proposition_13_5b is cataloged above.

end QL.P01
```

</details>

<details>
<summary>PaperDefs/P02.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDefs.Common.Circuits
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Paper 2: Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP

**What the paper proves.** Worst-case search problems on lattices of rank `n` reduce to average-case and to decision
problems. Most reductions find vectors that approximate the filtration by minima (Definition 1.2); such vectors solve
SVP, SIVP, SMP and SAP within the same factor. Here `δ` bounds the success probability or the advantage from below. The
reductions succeed with probability `1 - 2^(-n)` (17.5: `2/3`), in time polynomial in the length of the input and in the
numbers, such as `1/δ`, that each statement names.

* Theorem A, classical, with an oracle for `SIS_(n,m,q,β)`, `q ≥ C β √(n log n)`: vectors such that every sublattice
  `L' ≠ 0` lies in the span of those of norm at most `C β √n η_ε(L')`, hence the filtration within
  `C β √(n log (n m / δ))`; and CVP in rank `n - 1` within `C β √(n log (n m β / δ))`.
* Theorem B, classical, in the same rank, for `δ ≥ 2^(2-n)`: SIVP within `C √n g` from Hermite-SVP within `g` for a
  random lattice or its dual, with `O(n²/δ)` non-adaptive queries; the filtration within `C n^(3/2) √(log n) γ²` from
  `SIVP_γ`, and within `C n^(3/2) √(log (n / δ)) g²` from Hermite-SVP for a random lattice.
* Theorem C, quantum, with a circuit for search or decision `LWE_(k,m,q,α)`, `α q ≥ 2 √n`, `n ≤ k`: vectors as in
  Theorem A with `(C n / α) η_ε(L')`, hence the filtration within `C n √(log (n m ln (2/α) / δ)) / α`.
* Corollary 18.2, quantum, with a circuit for `GapSVP_γ` in rank `m + 1`, for `m ≥ max {n, 50}`, `γ ≤ 1.1^m` and
  `(7 γ m^(3/2))^(n/m) ≤ 0.2 √m`: the filtration within `O(n √(m log m) γ)`; for `γ ≤ n^c` the rank is `O_c(n)` and the
  factor `O_c(n^(3/2) √(log n) γ)`.
* Further on SIS: for suitable `m = O(n log n)` and `q, β ≤ poly(n)` it is equivalent to SVP, SIVP, SMP, SAP and CVP, up
  to polynomial factors and an increase of the rank (9.1); Theorem A (a) holds for Module-SIS (10.2); every modulus
  `q > β` gives the factor `C β √(n log (n m β_∞ / δ) / (1 - β²/q²))` (11.1), also for collisions of Ajtai's function
  (11.2).
* Further on random lattices: they are within `2^(-4n)` of Haar-random ones (13.5), for which Theorem B (a) holds as
  well (16.6); SIVP within `C n γ` from `SIVP_γ` on them (16.4); the filtration within `C √(n log (n / δ)) g g'` from
  primal-dual pairs (17.2); CVP within `C γ⁴ n^(7/2) log n` from `SIVP_γ` in rank `n + 1` (17.5).
* Further on LWE, for `n ≥ C' ln (n m ln (2/α) / δ)`: a sublattice between the terms of the smoothing filtration at `s`
  and at `C' √n s / α` (18.1), classically if `q ≥ 2^(n/2)` (23.1 (a)).

The statements `Abstract_…` give the consequences that the abstract announces.

**What is assumed.** Nothing. The quantum statements hold for every standard gate set; such sets exist
(`StandardGatesExist`).

**Conventions.** Lattices are given by rational bases and `β` by the integer `β²`. An oracle is a randomized function
without state. Each program is fixed before the sizes and inputs, the gate set before the quantum algorithms. The
equivalence after Corollary 9.1 is stated as its two directions: the problems reduce to SIS by `Abstract_SIS` and
Theorem A (b), and SIS reduces to each by Corollary 9.1 (c); `Corollary_9_1_parameters` gives numbers for which both
apply.

**Where things are.** The definitions stand below and in `Common`. `PaperDetails/P02` has the steps of the proofs
(Theorems 4.5, 6.6, 8.3, 14.4 and 19.6, Corollary 4.6, Proposition 16.1), Proposition 23.1 (b), remarks and the forms
`X_detailed`. For the differences from the printed text see `docs/departures.md`. -/

@[expose] public section

/-! ## The successive minima problem, the subspace avoiding problem and Hermite-SVP, in rank `n` -/

namespace QL.P02

open Common
open Euclid (successiveMinimum)

variable (n : ℕ) (γ : ℝ)

/-- `SMP_γ`, the successive minima problem: linearly independent vectors with `‖v_i‖ ≤ γ λ_i`. -/
def SMP : Search (RatMatrix n n) fun _ => Fin n → RatVector n :=
  ⟨HasIndependentColumns, fun B v => AreIndependentLatticeVectors B v ∧
    ∀ i, ‖toSpace (v i)‖ ≤ γ * successiveMinimum (latticeOf B) (i + 1)⟩

/-- `SAP_γ`, the subspace avoiding problem: a lattice vector outside a subspace, given by generators, that is shortest
up to the factor `γ`. -/
def SAP : Search (RatMatrix n n × List (RatVector n)) fun _ => RatVector n :=
  let S (l : List (RatVector n)) : Set (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (toSpace '' {v | v ∈ l})
  ⟨fun x => HasIndependentColumns x.1 ∧ ¬(latticeOf x.1 : Set _) ⊆ S x.2,
    fun x v => toSpace v ∈ (latticeOf x.1 : Set _) \ S x.2 ∧
    ∀ y ∈ (latticeOf x.1 : Set _) \ S x.2, ‖toSpace v‖ ≤ γ * ‖y‖⟩

/-- Hermite-SVP: a nonzero vector of norm at most `γ nd(L) = γ det(L)^(1/n)`. For `n ≥ 1`. -/
def HSVP : Search (RatMatrix n n) fun _ => RatVector n :=
  ⟨HasIndependentColumns, fun B v => toSpace v ∈ latticeOf B ∧ v ≠ 0 ∧
    ‖toSpace v‖ ≤ γ * Euclid.normalizedDet (latticeOf B)⟩

end QL.P02

/-! ## The vectors that Theorems A and C find, and the smoothing filtration (Section 3) -/

namespace QL.P02

open Common
open Euclid (dual smoothingParameter)

/-- A solution of `MinimaFiltration` (Definition 1.2) such that every sublattice `L' ≠ 0` lies in the span of the
vectors of norm at most `c η_ε(L')`. -/
def AllSublattices (n : ℕ) (γ c ε : ℝ) : Search (RatMatrix n n) fun _ => Fin n → RatVector n :=
  ⟨HasIndependentColumns, fun B v => (MinimaFiltration n γ).IsSolution B v ∧
    ∀ L' ≤ latticeOf B, L' ≠ ⊥ → ∀ x ∈ L',
      x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) (c * smoothingParameter ε L')⟩

/-- Definition 3.1: `Λ` is smooth at `s`, relative to `ε`, if `ρ_(1/s)(W) ≤ (1 + ε)^(rk W)` for every sublattice `W` of
its dual. -/
def _root_.QL.Euclid.IsSmooth {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ε s : ℝ) (Λ : Submodule ℤ F) :
    Prop :=
  ∀ W ≤ dual Λ, gaussianMass s⁻¹ (W : Set F) ≤ (1 + ε) ^ latticeRank W

/-- Definition 3.4: the largest sublattice of `L` that is smooth at `s`, the term `L_(s)` of the smoothing
filtration. -/
noncomputable def smoothTerm {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ε : ℝ) (L : Submodule ℤ F)
    (s : ℝ) : Submodule ℤ F :=
  sSup {Λ | Λ ≤ L ∧ Euclid.IsSmooth ε s Λ}

/-- Definition 3.8: independent lattice vectors such that, for all `s > 0`, the term `L_(s)` lies in the span of those
of norm at most `γ s`. -/
def SmoothingFiltration (n : ℕ) (ε γ : ℝ) : Search (RatMatrix n n) fun _ => Fin n → RatVector n :=
  ⟨HasIndependentColumns, fun B v => AreIndependentLatticeVectors B v ∧
    ∀ s > 0, ∀ x ∈ smoothTerm ε (latticeOf B) s,
    x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) (γ * s)⟩

/-- The members of a list as points. -/
noncomputable def points {n : ℕ} (B : List (RatVector n)) : Fin B.length → EuclideanSpace ℝ (Fin n) :=
  fun i => toSpace B[i]

/-- Given a basis of `L` and a rational `s > 0`, a basis `U` of a primitive sublattice of `L` that lies between `L_(s)`
and `L_(γ s)`. -/
def BasisBetween (n : ℕ) (ε γ : ℝ) : Search (RatMatrix n n × ℚ) fun _ => List (RatVector n) :=
  ⟨fun (B, s) => HasIndependentColumns B ∧ 0 < s, fun (B, s) U => let L' := spannedLattice (points U)
    LinearIndependent ℝ (points U) ∧ IsSaturated L' (latticeOf B) ∧
      smoothTerm ε (latticeOf B) s ≤ L' ∧ L' ≤ smoothTerm ε (latticeOf B) (γ * s)⟩

end QL.P02

/-! ## The problems that the oracles solve, beyond those of `Common/Lattices` -/

namespace QL.P02

open Common Matrix
open Euclid (successiveMinimum dual)

/-- Definition 12.1: a short nonzero vector of the lattice or, if the bit is set, of its dual. -/
def HermiteSVPOrDual (n : ℕ) (g : ℝ) : Search (RatMatrix n n) fun _ => RatVector n × Bool :=
  ⟨HasIndependentColumns, fun B (v, inDual) =>
    if inDual then toSpace v ∈ dual (latticeOf B) ∧ v ≠ 0 ∧ ‖toSpace v‖ ≤ g / Euclid.normalizedDet (latticeOf B)
    else (HSVP n g).IsSolution B v⟩

/-- Definition 17.1: a short nonzero vector of the lattice and `n` short independent vectors of its dual. -/
def PrimalDualPair (n : ℕ) (g g' : ℝ) : Search (RatMatrix n n) fun _ => RatVector n × (Fin n → RatVector n) :=
  ⟨HasIndependentColumns, fun B (u, w) => (HSVP n g).IsSolution B u ∧ LinearIndependent ℚ w ∧
    ∀ i, toSpace (w i) ∈ dual (latticeOf B) ∧ ‖toSpace (w i)‖ ≤ g' / Euclid.normalizedDet (latticeOf B)⟩

/-- Definition 10.1: Module-SIS over `ℤ[x]/(x^N + 1)`, on coefficient vectors; the problem of `P01.Theorem_Da`. -/
def ModuleSIS (N d m q : ℕ) (β : ℝ) : Search (Fin m → Fin d → Fin N → ZMod q) fun _ => Fin m → Fin N → ℤ :=
  ⟨fun _ => True,
    fun a z => z ≠ 0 ∧
      (∀ k, ∑ i, Negacyclic.ofCoefficients (fun j => (z i j : ZMod q)) * Negacyclic.ofCoefficients (a i k) = 0) ∧
    √(∑ i, ∑ j, z i j ^ 2 : ℤ) ≤ β⟩

/-- The matrix of `x`, which shifts each block of `N` coordinates cyclically, with `x^N = -1`. -/
def xMatrix (N n : ℕ) : RatMatrix n n := .of fun i j =>
  if (j.1 + 1) % N = 0 then (if i.1 + N = j.1 + 1 then -1 else 0) else if i.1 = j.1 + 1 then 1 else 0

/-- The lattice is closed under `x`. -/
def IsModuleLattice (N : ℕ) {n : ℕ} (B : RatMatrix n n) : Prop := ∀ j, toSpace (xMatrix N n *ᵥ B.col j) ∈ latticeOf B

/-- A nonzero vector of `Λ^⊥(A)` of norm at most `γ λ₁` or at most `γ √m det^(1/m)`. -/
def ShortInKernel (n m q : ℕ) (γ : ℝ) : Search (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => Fin m → ℤ :=
  ⟨fun _ => True, fun A z => let x := Euclid.integerPoint z
    x ∈ kernelLattice A ∧ z ≠ 0 ∧ (‖x‖ ≤ γ * successiveMinimum (kernelLattice A) 1 ∨
      ‖x‖ ≤ γ * √m * Euclid.normalizedDet (kernelLattice A))⟩

/-- Two different strings of bits with the same image under Ajtai's function. -/
def Collision (n m q : ℕ) : Search (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => (Fin m → Bool) × (Fin m → Bool) :=
  ⟨fun _ => True, fun A x => x.1 ≠ x.2 ∧
    A *ᵥ (fun j => ((x.1 j).toNat : ZMod q)) = A *ᵥ fun j => ((x.2 j).toNat : ZMod q)⟩

/-- SVP, SIVP, SMP, SAP and CVP on one type of instances (a basis, a target, generators of a subspace) and of
solutions (one vector or `n` vectors). -/
def latticeProblem (n : ℕ) (γ : ℝ) :
    Fin 5 → Search (RatMatrix n n × RatVector n × List (RatVector n)) fun _ => RatVector n ⊕ (Fin n → RatVector n)
  | 0 => ⟨fun x => HasIndependentColumns x.1, fun x y => ∃ v, y = .inl v ∧ (SVP n γ).IsSolution x.1 v⟩
  | 1 => ⟨fun x => HasIndependentColumns x.1, fun x y => ∃ v, y = .inr v ∧ (SIVP n γ).IsSolution x.1 v⟩
  | 2 => ⟨fun x => HasIndependentColumns x.1, fun x y => ∃ v, y = .inr v ∧ (SMP n γ).IsSolution x.1 v⟩
  | 3 => ⟨fun x => (SAP n γ).IsInstance (x.1, x.2.2), fun x y => ∃ v, y = .inl v ∧ (SAP n γ).IsSolution (x.1, x.2.2) v⟩
  | 4 => ⟨fun x => HasIndependentColumns x.1, fun x y => ∃ v, y = .inl v ∧ (CVP n γ).IsSolution (x.1, x.2.1) v⟩

end QL.P02

/-! ## Random integer lattices (Definition 12.2) and perturbed Haar-random lattices (Definition 16.5) -/

namespace QL.P02

open Haar (columnLattice)
open Common Real Matrix

/-- `S = 2^(14 n)` -/
def dilation (n : ℕ) : ℕ := 2 ^ (14 * n)

/-- `ω(τ) = max {0, 1 - |log τ|}`, for `τ > 0` -/
noncomputable def tent (τ : ℝ) : ℝ := max 0 (1 - |logb 2 τ|)

open Classical in
/-- The weight `m^(-n) ω(m / S^n)` of a sublattice of `ℤ^n` of index `m`, given by its Hermite normal form. -/
noncomputable def latticeWeight (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : ENNReal :=
  if IsHermiteForm H then .ofReal ((H.det : ℝ)⁻¹ ^ n * tent (H.det / dilation n ^ n)) else 0

/-- Definition 12.2, the distribution `𝒲_n`: the probabilities are proportional to these weights. -/
noncomputable def randomLattice (n : ℕ) : PMF (RatMatrix n n) := (PMF.weighted (latticeWeight n) 1).map (·.map (↑))

/-! ### Haar-random lattices -/

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- A lattice of rank `n` is given by its determinant `τ > 0` and a point `Z SL_n(ℤ)`; it is `τ^(1/n) Z ℤ^n`. Here
`T` maps the lattice of the point `Y` onto `Λ`. -/
def MapsOnto (T : Matrix (Fin n) (Fin n) ℝ) (Y : ℝ × Haar.LatticeSpace n) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Prop :=
  0 < Y.1 ∧ ∃ Z : Haar.SL n, Y.2 = QuotientGroup.mk Z ∧ Λ = columnLattice (T * Y.1 ^ (n : ℝ)⁻¹ • Z.1)

/-- Definitions 13.3 and 16.5: `ν` is the law of a rational basis `Θ` of `T Y`, where `Y` is Haar-random up to scaling
with a determinant in `(1/2, 2)`, and `‖T - Id‖ ≤ 2^(-5n)`; the joint law is otherwise arbitrary. -/
def IsPerturbedHaar (ν : PMF (RatMatrix n n)) : Prop :=
  ∃ (determinant : Measure ℝ) (μ : Measure (Haar.LatticeSpace n))
    (joint : Measure ((ℝ × Haar.LatticeSpace n) × Matrix (Fin n) (Fin n) ℝ × RatMatrix n n)),
    Haar.IsHaarRandom μ ∧ joint.fst = determinant.prod μ ∧ joint.snd.snd = ν.toMeasure ∧
    ∀ᵐ z ∂joint, z.1.1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ ‖z.2.1 - 1‖ ≤ 2⁻¹ ^ (5 * n) ∧ HasIndependentColumns z.2.2 ∧
      MapsOnto z.2.1 z.1 (latticeOf z.2.2)

/-- `r^(-n²) ρ_r(U - Id)`, the Gaussian density on matrices with center `Id` and width `r`. -/
noncomputable def gaussianDensity (r : ℝ) (U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  r⁻¹ ^ n ^ 2 * exp (-π * (∑ i, ∑ j, (U - 1) i j ^ 2) / r ^ 2)

end QL.P02

/-! ## What a classical reduction does with an oracle, and a quantum one with a circuit -/

namespace QL.P02

open Common

variable {α I J : Type} {O : I → Type} {O' : J → Type} [Enc α] [Enc I] [Enc J] [∀ x, Enc (O x)] [∀ x, Enc (O' x)]

/-- Given the numbers `a`, an instance of `A` and the oracle `𝒪`, the classical probabilistic program `P` returns a
solution with probability at least `p`, after at most `queries` queries, all `ok`. Whatever the oracle answers, its
time is polynomial in the length of the input and in `u`, a formula in the numbers `a`. -/
def SolvesWith (P : PolyOracleProgram) (u : ℕ) (a : α) (𝒪 : RandomFunction J O') (A : Search I O) (p : ℝ)
    (queries : ℕ∞ := ⊤) (ok : J → Prop := ⊤) : Prop :=
  ∀ x, A.IsInstance x → P.Runs u (a, x) 𝒪.spec ok queries fun μ => p ≤ A.wins x μ

/-- Given the numbers `a` and the oracle `𝒪`, `P₁` approximates the filtration by minima in rank `n` and `P₂` solves CVP
in rank `n - 1`, within `γ` and with probability at least `1 - 2^(-n)`. -/
def FindMinimaAndClosest (P₁ P₂ : PolyOracleProgram) (u₁ u₂ : ℕ) (a : α) (𝒪 : RandomFunction J O') (n : ℕ) (γ : ℝ) :
    Prop :=
  SolvesWith P₁ u₁ a 𝒪 (MinimaFiltration n γ) (1 - 2⁻¹ ^ n) ∧ SolvesWith P₂ u₂ a 𝒪 (CVP (n - 1) γ) (1 - 2⁻¹ ^ n)

/-- A quantum algorithm (Section 19.1) is a classical program `Q` that has circuits over the gate set run on fresh
qubits and on copies of a state. Given the numbers `a`, an instance of `A`, the circuit `D` and copies of its advice
`σ`, it returns a solution with probability at least `p`. Its time is polynomial in `u` and the length of the input,
and so are the sizes of its circuits and the number of copies, which it writes down. A circuit without advice has
`σ = |0⟩⟨0|`. -/
def SolvesWithCircuit {𝒢 : GateSet} (Q : PolyOracleProgram) (u : ℕ) (a : α) (D : QuantumCircuit 𝒢.Gate) (σ : D.State)
    (A : Search I O) (p : ℝ) : Prop :=
  ∀ x, A.IsInstance x → Q.Runs u ((a, x), D) (Density.laboratory σ.1 𝒢.Gate).spec ⊤ ⊤ fun μ => p ≤ A.wins x μ

/-- `𝒪` solves `GapSVP_γ` in rank `m + 1` on the instances of bit length at most `φ(m + b₀)`, where `b₀` is the bit
length of `γ` and `φ(t) = (t + 2)^degree`. -/
def SolvesGapSVP (degree m : ℕ) (γ : ℚ) (𝒪 : RandomFunction (RatMatrix (m + 1) (m + 1) × ℚ) fun _ => Bool) : Prop :=
  ∀ x, bitSize x ≤ (m + bitSize γ + 2) ^ degree → (GapSVP (m + 1) γ).IsInstance x →
    2 / 3 ≤ (GapSVP (m + 1) γ).wins x (𝒪 x)

end QL.P02

namespace QL.P02

open Haar (columnLattice)
open Common Crypto Real Matrix
open Euclid (successiveMinimum)

/-! ## Main theorems -/

/-- Theorem A: with an oracle for SIS of success probability at least `δ` and `q ≥ C β √(n log n)`, two classical
algorithms succeed with probability at least `1 - 2^(-n)`. (a) In rank `n`, independent lattice vectors such that every
sublattice `L' ≠ 0` lies in the span of those of norm at most `C β √n η_ε(L')`, `ε = (δ / (n m))^C`; they approximate
the filtration by minima within `C β √(n log (n m / δ))`. (b) CVP in rank `n - 1` within `C β √(n log (n m β / δ))`.
The time bounds hold for every oracle. -/
-- Main statement QL.P02.Theorem_A is cataloged above.

/-- Abstract, second sentence, and the text after Definition 1.2: search SVP, and also SMP, SIVP and SAP, reduce to SIS
with the hypotheses and the factor of Theorem A (a). For CVP see Theorem A (b). -/
-- Main statement QL.P02.Abstract_SIS is cataloged above.

/-- Theorem B, all in rank `n`: (a) SIVP from Hermite-SVP for a random lattice or its dual, with at most `C n²/δ`
non-adaptive queries; (b) the filtration by minima, and SVP, from a solver for SIVP; (c) the filtration from
Hermite-SVP for a random lattice. Each program is given only the numbers of its part. -/
-- Main statement QL.P02.Theorem_B is cataloged above.

/-- Abstract, last paragraph: SIVP within `C √n g` and search SVP within the factor of Theorem B (c) reduce to
Hermite-SVP within `g` on random lattices of rank `n`. -/
-- Main statement QL.P02.Abstract_random_lattices is cataloged above.

/-- The hypotheses of Theorem C on the numbers. -/
def AdmissibleNumbers (n k m q : ℕ) (α δ : ℚ) : Prop :=
  2 ≤ n ∧ n ≤ k ∧ 1 ≤ m ∧ 2 ≤ q ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 2 * √n ≤ α * q

/-- The number `ε = (δ / (n m ln (2/α)))^C` of Theorem C. -/
noncomputable def smoothingError (C n m : ℕ) (α δ : ℚ) : ℝ := (δ / (n * m * log (2 / α))) ^ C

/-- The statement of Theorem C for the constant `C`; Theorem 18.1 and Proposition 23.1 take their number `ε` from it.
The algorithm is also given the number `p` of digits that the circuit reads and a bit that says whether it is a solver
(Definition 20.1). -/
def TheoremCWith (C : ℕ) : Prop := ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ Q : PolyOracleProgram,
  ∀ (n k m q p : ℕ) [NeZero q] (α δ : ℚ) (solver) (D : QuantumCircuit 𝒢.Gate) (σ),
    AdmissibleNumbers n k m q α δ → D.WellFormed → AttacksLWE solver k m q p α δ (D.lawWithState σ) →
    SolvesWithCircuit Q ⌈m / δ⌉₊ (solver, k, m, q, p, α, δ) D σ (AllSublattices n
      (C * n * √(logb 2 (n * m * log (2 / α) / δ)) / α) (C * n / α) (smoothingError C n m α δ)) (1 - 2⁻¹ ^ n)

/-- Theorem C: given a `δ`-solver or a `δ`-distinguisher for `LWE_(k,m,q,α)` with `α q ≥ 2 √n` and `n ≤ k` as a circuit,
with copies of its quantum advice, a quantum algorithm finds with probability at least `1 - 2^(-n)` independent lattice
vectors such that every sublattice `L' ≠ 0` lies in the span of those of norm at most `(C n / α) η_ε(L')`, where
`ε = (δ / (n m ln (2/α)))^C`; as in Table 2, they approximate the filtration by minima in rank `n` within
`C n √(log (n m ln (2/α) / δ)) / α`. The time is polynomial in `m/δ` and the length of the input. -/
-- Main statement QL.P02.Theorem_C is cataloged above.

/-- Abstract, third sentence: search SVP reduces quantumly to search and decision LWE, with the hypotheses, the
probability and the time of Theorem C and its factor for the filtration by minima. -/
-- Main statement QL.P02.Abstract_LWE is cataloged above.

/-- The hypotheses of Corollary 18.2 on the numbers. -/
def GapNumbersAdmissible (n m : ℕ) (γ : ℚ) : Prop :=
  2 ≤ n ∧ max n 50 ≤ m ∧ 1 ≤ γ ∧ γ ≤ 1.1 ^ m ∧ (7 * γ * m ^ (3 / 2 : ℝ)) ^ (n / m : ℝ) ≤ 0.2 * √m

/-- Corollary 18.2: given a circuit that solves `GapSVP_γ` in rank `m + 1` on the instances of polynomial bit length, a
quantum algorithm approximates the filtration by minima in rank `n` within `O(n √(m log m) γ)`, in time polynomial in
`m` and the length of the input. For `γ ≤ n^c` one can take `m = O_c(n)`, here a multiple of `n`, and the factor is
`O_c(n^(3/2) √(log n) γ)`. The circuit may have advice. -/
-- Main statement QL.P02.Corollary_18_2 is cataloged above.

/-- Abstract, last paragraph: for `γ ≤ n^c`, search SVP within `O_c(n^(3/2) √(log n)) γ` reduces quantumly to
`GapSVP_γ` in rank `m + 1 = O_c(n)`. The number `m` and the circuit are given, as in Corollary 18.2. -/
-- Main statement QL.P02.Abstract_GapSVP is cataloged above.

/-! ## Further theorems

### Part 1: SIS -/

/-- After Definition 1.2: ordered by their norms, vectors that approximate the filtration by minima within `γ` solve
`SMP_γ` and `SIVP_γ`, and the first one solves `SVP_γ`; a shortest one outside a subspace solves `SAP_γ`. -/
-- Main statement QL.P02.Statement_minimaFiltrationSolves is cataloged above.

/-- Corollary 9.1 (a), (b) and the last claim, for `q` prime to 3 and `2^(m-1) ≥ 4 m q^n`: the minima of `Λ^⊥(A)`; an
oracle that solves `SVP_γ` on `Λ^⊥(A)` for a uniform `A`, or Hermite-SVP within `γ √m`, is an oracle for SIS with
`β² = ⌊9 γ² m⌋`; if `q ≥ C γ √(m n log n)`, with it the filtration by minima in rank `n` and CVP in rank `n - 1` are
found within `C γ √(m n log (n m γ / δ))`. -/
-- Main statement QL.P02.Corollary_9_1ab is cataloged above.

/-- The statement of Corollary 9.1 (c) and its last claim for the problem `A m γ` in rank `m`: with a solver for it,
`P` is an oracle `𝒪'` for SIS, and `P₁`, `P₂` find the filtration by minima and solve CVP. -/
def SolverYieldsSIS (C : ℕ) {I V : ℕ → Type} [∀ m, Enc (I m)] [∀ m, Enc (V m)]
    (A : ∀ m, ℝ → Search (I m) fun _ => V m) : Prop :=
  ∃ P P₁ P₂ : PolyOracleProgram, ∀ (n m q : ℕ) [NeZero q] (γ : ℚ) (𝒪),
    2 ≤ n → 1 ≤ m → 2 ≤ q → q.Coprime 3 → 4 * m * q ^ n ≤ 2 ^ (m - 1) → 1 ≤ γ →
    RandomFunction.Solves 𝒪 (A m γ) (2 / 3) →
    (∃ 𝒪', (∀ x, P.Runs 0 (γ, x) 𝒪.spec ⊤ m (· = 𝒪' x)) ∧
      1 / 2 ≤ RandomFunction.success 𝒪' (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _)) ∧
    (C * γ * √(m * n * logb 2 n) ≤ q →
      FindMinimaAndClosest P₁ P₂ m (m + ⌈γ⌉₊) (n, m, q, γ) 𝒪 n (C * γ * √(m * n * logb 2 (n * m * γ * 2))))

/-- Corollary 9.1 (c) and the last claim with `δ = 1/2`, for numbers as in (a), (b): a solver for SVP, SIVP, SMP, SAP or
CVP within `γ` in rank `m` yields, with at most `m` queries and in polynomial time, an oracle for SIS with
`β² = ⌊9 γ² m⌋` and success probability at least `1/2`; if `q ≥ C γ √(m n log n)`, with the solver the filtration in
rank `n` and CVP in rank `n - 1` are found within `C γ √(m n log (2 n m γ))`. -/
-- Main statement QL.P02.Corollary_9_1c is cataloged above.

/-- After Corollary 9.1, with the parameters of the Overview: for `γ` and `1/δ` polynomial in `n` its hypotheses hold
for some `m = O(n log n)` and `q ≤ poly(n)`, and the factor is `O(γ n log n)`. -/
-- Main statement QL.P02.Corollary_9_1_parameters is cataloged above.

/-- Theorem 10.2: Theorem A (a) for module lattices and Module-SIS over `ℤ[x]/(x^N + 1)`, where `N = 2^a` and `q` is a
prime power. -/
-- Main statement QL.P02.Theorem_10_2 is cataloged above.

/-- Theorem 11.1: every modulus `q > β`, for an oracle whose solutions have entries of absolute value at most `β_∞`. -/
-- Main statement QL.P02.Theorem_11_1 is cataloged above.

/-- Corollary 11.2: the same with an oracle that finds collisions of Ajtai's function, for `q² > m`. -/
-- Main statement QL.P02.Corollary_11_2 is cataloged above.

/-- After Corollary 11.2, with the parameters of the Overview: for the least `q ≥ 2` with `q² ≥ 2 ⌈2 n log q⌉` and
`m = ⌈2 n log q⌉` we have `q = Θ(√(n log n))`, every matrix has a collision, and the factor is `O(n log n)` if `1/δ`
is polynomial in `n`. -/
-- Main statement QL.P02.Corollary_11_2_parameters is cataloged above.

/-! ### Part 2: random lattices -/

open MeasureTheory in
open scoped Matrix.Norms.L2Operator in
/-- Proposition 13.5: let `ℒ ∼ 𝒲_n` and let `T` be independent with the Gaussian density of width `2^(-6n)`. Then
`‖T - Id‖ ≤ 2^(-5n)` except with probability `e^(-3^n)`, and `T⁻¹ S⁻¹ ℒ` is within `2^(-4n)` of a lattice that is
Haar-random up to scaling and whose determinant `τ` has the density `ω(τ) / (τ ln 2)`. Here `μ` is the law of
Haar-random lattices, and `point Λ` is the determinant and the class of `Λ`, which a lattice of rank `n` determines. -/
-- Main statement QL.P02.Proposition_13_5 is cataloged above.

/-- Corollary 16.4: worst-case SIVP within `C n γ` from SIVP within `γ` on random lattices. -/
-- Main statement QL.P02.Corollary_16_4 is cataloged above.

/-- Corollary 16.6: for `δ ≥ 2^(3-n)`, SIVP within `C √n g` from an oracle that succeeds on all perturbed Haar-random
lattices, after at most `C n²/δ` queries, which are bases of bit length polynomial in `n`. -/
-- Main statement QL.P02.Corollary_16_6 is cataloged above.

/-- Theorem 17.2: from primal-dual pairs, vectors that approximate the filtration by minima and the smoothing
filtration relative to `ε = (δ/n)^C` (Definition 3.8). -/
-- Main statement QL.P02.Theorem_17_2 is cataloged above.

/-- Corollary 17.5: CVP within `C γ⁴ n^(7/2) log n` in rank `n` reduces to SIVP in rank `n + 1`; the five problems
reduce to each other, with the rank raised by at most one and the factor `γ` replaced by `(n γ)^e`. The reductions
succeed with probability `2/3`, as the solvers do. -/
-- Main statement QL.P02.Corollary_17_5 is cataloged above.

/-! ### Part 3: LWE -/

/-- Theorem 18.1, with the hypotheses and the number `ε` of Theorem C: for `n ≥ C' ln (n m ln (2/α) / δ)` and `s > 0`, a
quantum algorithm finds a basis `U` of a primitive sublattice between `L_(s)` and `L_(C' √n s / α)`, and as many
independent vectors `V` of it of norm at most `(C' n / α) s`. -/
-- Main statement QL.P02.Theorem_18_1 is cataloged above.

/-- Proposition 23.1 (a), with the number `ε` of Theorem C and the hypotheses of Theorem 18.1: for `q ≥ 2^(n/2)` and a
`δ`-distinguisher `T` that is given as an oracle, a classical algorithm finds a sublattice as in that theorem, in time
polynomial in `m/δ`, `k + p` and the length of the input. -/
-- Main statement QL.P02.Proposition_23_1a is cataloged above.

end QL.P02
```

</details>

<details>
<summary>PaperDefs/P03.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P03.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDefs.Common.Lattices
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Module.ZLattice.Basic

/-! # Paper 3: A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates

**What the paper proves.**
* Theorem A. From a circuit that tells Gaussian noise of width `τ` modulo a lattice of rank `n` from uniform points, a
  quantum algorithm finds a nonzero dual vector of norm `Õ(√n)/τ`; conversely, one of norm `O(√(log n))/τ` yields such
  a circuit (`Abstract_converse`).
* `Abstract_Regev`. The IND-CPA security of Regev's cryptosystem rests on search CVP within `Õ(n^(3/2))`.
* Theorem B. SIVP within `Õ(n^(5/4)) α^(-1/2)` reduces quantumly to LWE with dimension `k`, noise rate `α` and modulus
  `q = 2^l ≥ Õ(n^(5/2))/α`, in the ranks `n` up to about `2 k l / log (n^(5/2)/α)`.
* Theorem C. A solution of SIVP for `Λ^⊥(A)` reveals the secret of LWE.
* Theorem 20.1. For small noise rates LWE is equivalent to SIVP within `2^((1 ± ε) ϑ n)` in the ranks of the order of
  `k log q / log (1/α)`, where `2^ϑ` is the root Hermite factor of the basic dual attack.
* Corollary 18.9. SIVP within `O(n √γ)` in rank `n` reduces quantumly to `SVP_γ` in rank `n + 1`.
* `Abstract_exponents`. No polynomial-time black-box reduction to rank `n + O(1)` lowers the exponent `2` or `1/2` of
  `γ` between SVP and SIVP by a constant for all `γ ∈ [poly(n), 2^n]`, unless both are solved within polynomial
  factors in quantum time `n^O(log n)`. Theorem 21.2 and Corollary 21.3: the same for reductions that are linear in the
  number of gates.

**What is assumed.** Nothing. The given solvers and distinguishers are circuits without quantum advice over a finite set
of gates as in Section 2.1; there is such a set (`StandardGatesExist`). In the last item the reductions are the
hypotheses of the theorems.

**Conventions.** An algorithm that uses a circuit coherently is a classical program that writes circuits with copies of
it, as in Section 2.1. A call, a test of the work register and an exchange of two such registers count as one step; each
takes a number of gates linear in the size of the circuit. Theorem A and Corollary 5.2 also have a program on the
machine, and Corollary 12.1 and `Abstract_Regev` are stated for programs on the machine. The number `u` that a program
is told, or that enters the bound for its time, is a formula in the given numbers that each statement names. A program
that uses a circuit for LWE is also given the number `p` of digits and the bit `solver`. In the comments `log` is
`log₂`, as in the paper, and `ln` is Lean's `log`. The names `τ2`, `α2` stand for the rational numbers `τ²`, `α²`.

**Where things are.** The definitions stand below and in `Common`. `PaperDetails/P03` has the steps of the proofs
(Theorems 7.3, 10.3, 16.3 and 18.6), Propositions 13.2 and 13.3, remarks, further forms from the abstract and the
Overview, and the forms `X_detailed`, which name the algorithms or add programs on the machine. The results of
Sections 1 to 4 are quoted from paper 2. For the differences from the printed text see `docs/departures.md`. -/

@[expose] public section

/-! ## Quantum algorithms that use a circuit

Programs on the machine, which are given the circuit, and classical programs that are not given the circuit and write
circuits with copies of it, as in Section 2.1. -/

namespace QL.P03

open QL.Common Crypto Real

/-! ### Programs on the machine -/

section
variable {𝒢 : GateSet} {X I : Type} {O : I → Type} [Enc X] [Enc I] [∀ x, Enc (O x)]

/-- On the input `x` the quantum program halts within `(|x| + u + 2)^e` steps, and its output is `good` with probability
at least `p`. The program is not told `u`. -/
def FindsInTime {Y : Type} [Enc Y] (P : Prog Empty Empty) (e u : ℕ) (x : X) (good : Y → Prop) (p : ℝ) : Prop :=
  QuantumTime P x ((bitSize x + u + 2) ^ e : ℕ) good p

/-- In the time of `FindsInTime` the program solves `A` in rank `n` with probability `1 - 2^(-n)`; `input x` contains
the instance. -/
def SolvesInTime (P : Prog Empty Empty) (e u : ℕ) (input : I → X) (A : Search I O) (n : ℕ) : Prop :=
  ∀ x, A.IsInstance x → FindsInTime P e u (input x) (A.IsSolution x) (1 - 2⁻¹ ^ n)

/-- The circuit solves the instances of `A` of bit length at most `b` with probability at least `2/3`. -/
def IsSolverUpToLength (V : QuantumCircuit 𝒢.Gate) (A : Search I O) (b : ℕ) : Prop :=
  V.WellFormed ∧ ∀ x, A.IsInstance x → bitSize x ≤ b → 2 / 3 ≤ A.wins x (V.solver x)

end

/-! ### Coherent calls -/

/-- Part 1: a quantum algorithm in two forms. `R` is not given the circuit and writes circuits with copies of it, as in
the paper; `P` is a program on the machine that is given the circuit; `e` is the degree of the polynomials. -/
structure TwoForms : Type 1 where
  R : PolyOracleProgram
  P : Prog Empty Empty
  e : ℕ

/-- The input `x` with the numbers of input and output qubits of `V`, in unary. -/
abbrev withWidths {𝒢 : GateSet} {X : Type} (x : X) (V : QuantumCircuit 𝒢.Gate) : X × List Unit × List Unit :=
  (x, unary V.inputQubits, unary V.outputQubits)

section
variable {𝒢 : GateSet} {X Y I : Type} {O : I → Type} [Enc X] [Enc Y] [Enc I] [∀ x, Enc (O x)]

/-- Both forms find a `good` output with probability `p`. Given `x`, `R` makes at most `Q` coherent calls to `D` with
circuits of size at most `N (|x| + 2)^e` in all. Given `(x, D)`, `P` halts within `N (|D| + 1)` times a polynomial in
`|x|` and `log |D|` steps; the logarithm pays for the numbers of qubits and for the words that replace the gates of
`D`. -/
def TwoForms.FindsInLinearTime (A : TwoForms) (N : ℕ) (x : X) (D : QuantumCircuit 𝒢.Gate) (Q : ℝ) (good : Y → Prop)
    (p : ℝ) : Prop :=
  A.R.Coherent 0 x D ⌊Q⌋₊ (N * (bitSize x + 2) ^ A.e) (fun μ => p ≤ μ.prob {o | ∃ y ∈ o, good y}) 𝒢.Gate ∧
    QuantumTime A.P (x, D) (N * (D.size + 1) * (bitSize x + (D.size + 1).log2 + 2) ^ A.e : ℕ) good p

variable (R : PolyOracleProgram) (e u : ℕ)

/-- Part 2. Told `u` and given `y`, that is, `x` and the widths of `V`, the program makes at most `Q` coherent calls to
`V` with circuits of size at most `(|y| + u + 2)^e` in all, and the law of its output satisfies `Φ`. A copy of `V`, a
test of its work register for `|0⟩` and an exchange of two such registers count as one step each; written out, each is
linear in the size of `V`, so that the running time is polynomial in `u`, `|x|` and the size of `V`. -/
def Calls (x : X) (V : QuantumCircuit 𝒢.Gate) (Q : ℝ) (Φ : PMF (Option Y) → Prop) : Prop :=
  let y := withWidths x V
  R.Coherent u y V ⌊Q⌋₊ ((bitSize y + u + 2) ^ e) Φ 𝒢.Gate

/-- The algorithm solves `S` in rank `n` with probability `1 - 2^(-n)`. -/
def SolvesByCalls (given : X) (V : QuantumCircuit 𝒢.Gate) (Q : ℝ) (S : Search I O) (n : ℕ) : Prop :=
  ∀ x, S.IsInstance x → Calls R e u (given, x) V Q (1 - 2⁻¹ ^ n ≤ S.wins x ·)

/-- The algorithm is a `1/2`-solver for `LWE_(k,m,q,α)` for every number `p ≥ log (C m/α)` of binary digits; `W x` is
the law of its output on the samples `x`. -/
def SolvesLWEByCalls (given : X) (V : QuantumCircuit 𝒢.Gate) (Q : ℝ) (C k m q : ℕ) (α : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero q], logb 2 (C * m / α) ≤ p →
  ∃ W : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) m k) fun _ => Fin k → ZMod q,
    (∀ x, Calls R e u (given, x) V Q (· = W x)) ∧ 1 / 2 ≤ W.finds (uniformLaw _) (lweTorusAt m q p α)

end

end QL.P03

/-! ## Distinguishers

Gaussian noise modulo a lattice, LWE, Regev's cryptosystem, and the circuits that tell such distributions from
others. -/

namespace QL.P03

open QL.Common Matrix MeasureTheory

section
variable {𝒢 : GateSet} {n m q : ℕ}

/-! ### Circuits as distinguishers -/

/-- `D` has `a` input bits and one output bit. -/
def IsDistinguisher (D : QuantumCircuit 𝒢.Gate) (a : ℕ) : Prop := D.WellFormed ∧ D.inputQubits = a ∧ D.outputQubits = 1

/-- The law of the first output bit of `D` on the input `x`, written as `bits x`. -/
noncomputable def circuitAnswer {Y : Type} (D : QuantumCircuit 𝒢.Gate) (bits : Y → List Bool) (x : Y) : PMF Bool :=
  (D.law fun i => (bits x).getD i false).map fun y => (List.ofFn y).headD false

/-- The advantage of `D` in distinguishing `μ` from `ν`, when `x` is written as `bits x`. -/
noncomputable def circuitAdvantage {Y : Type} (D : QuantumCircuit 𝒢.Gate) (bits : Y → List Bool) (μ ν : PMF Y) : ℝ :=
  Cryptography.testAdvantage (circuitAnswer D bits) μ ν

/-- A vector modulo `N`, each entry with `w` binary digits, the lowest first. -/
def digits {N : ℕ} (w : ℕ) (y : Fin n → ZMod N) : List Bool :=
  List.ofFn fun i : Fin (n * w) => (y i.divNat).val.testBit i.modNat

/-! ### The distributions of Part 1 -/

/-- Gaussian noise `z` of width `τ` modulo `L = B ℤⁿ`: the coordinates of `B⁻¹ z`, rounded to multiples of `2^(-p)`. -/
noncomputable def noiseModLattice (B : RatMatrix n n) (p : ℕ) (τ : ℝ) : PMF (Fin n → ZMod (2 ^ p)) :=
  ((Measure.pi fun _ : Fin n => realGaussian τ).map fun z i =>
    ((round (2 ^ p * ((B⁻¹.map (↑) : Matrix _ _ ℝ) *ᵥ z) i) : ℤ) : ZMod (2 ^ p))).toPMF

/-- `A s + e` in `(g⁻¹ℤ/qℤ)^m`, held as `g (A s + e)`: `s` is uniform, `e` is Gaussian of width `α q`, rounded to
multiples of `1/g`. -/
noncomputable def roundedLWE (q g : ℕ) [NeZero q] (α : ℝ) (A : Matrix (Fin m) (Fin n) ℤ) : PMF (Fin m → ZMod (g * q)) :=
  (uniformLaw (Fin n → ZMod q)).bind fun s => (iid (floorLaw (g * (α * q)) (1 / 2)) m).map fun e i =>
    ((g * (A *ᵥ fun j => ((s j).val : ℤ)) i + e i : ℤ) : ZMod (g * q))

/-- Pairs `(𝐀, 𝐛)`, with `𝐛` held modulo `N`. -/
abbrev PublicKey (n m q N : ℕ) : Type := Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod N)

/-- `(𝐀, 𝐀ᵀ 𝐬 + e)` with uniform `𝐀`. -/
noncomputable def publicKeyLaw (n m q g : ℕ) [NeZero q] (α : ℝ) : PMF (PublicKey n m q (g * q)) :=
  (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A =>
    (roundedLWE q g α (.of fun i j => (A j i).val)).map (A, ·)

/-- The rows of `𝐀`, then `𝐛`. -/
def publicKeyDigits {N : ℕ} (k : PublicKey n m q N) : List Bool :=
  (List.ofFn fun i => digits (Nat.clog 2 q) (k.1 i)).flatten ++ digits (Nat.clog 2 N) k.2

/-- A public key of Regev's cryptosystem and the encryption `(𝐀 𝐫, ⟨𝐛, 𝐫⟩ + μ ⌊q/2⌋)` of `μ`, `𝐫 ∈ {0,1}^m` uniform. -/
noncomputable def encryptionLaw (n m q : ℕ) [NeZero q] (α : ℝ) (μ : Bool) :
    PMF (PublicKey n m q q × (Fin n → ZMod q) × ZMod q) :=
  (lweColumns n m q (floorLaw (α * q) (1 / 2))).bind fun k => (uniformLaw (Fin m → Bool)).map fun r =>
    (k, k.1 *ᵥ (fun i => (r i).toNat), (k.2 ⬝ᵥ fun i => (r i).toNat) + (μ.toNat * (q / 2) : ℕ))

/-- `D` tells the pairs `(𝐀, 𝐀ᵀ 𝐬 + e)` from uniform pairs with advantage at least `δ`. -/
def BreaksDecisionLWE (D : QuantumCircuit 𝒢.Gate) (n m q g : ℕ) [NeZero q] [NeZero g] (α δ : ℝ) : Prop :=
  IsDistinguisher D (n * (m * Nat.clog 2 q) + m * Nat.clog 2 (g * q)) ∧
    δ ≤ circuitAdvantage D publicKeyDigits (publicKeyLaw n m q g α) (uniformLaw _)

/-- `D` tells encryptions of `0` from encryptions of `1` with advantage at least `δ`. -/
def BreaksEncryption (D : QuantumCircuit 𝒢.Gate) (n m q : ℕ) [NeZero q] (α δ : ℝ) : Prop :=
  let w := Nat.clog 2 q
  IsDistinguisher D ((n * m + m + n + 1) * w) ∧ δ ≤ circuitAdvantage D
    (fun v => publicKeyDigits v.1 ++ digits w v.2.1 ++ digits w ![v.2.2])
    (encryptionLaw n m q α false) (encryptionLaw n m q α true)

end

/-! ### LWE in Part 2 -/

/-- `V` is a `δ`-solver (if `solver`) or a `δ`-distinguisher for `LWE_(k,m,q,α)` that reads `p` binary digits, where
`k, m ≥ 1`, `q ≥ 2`, `α ∈ (0, 1)` and `δ ∈ (0, 1]` (Definition 3.1). -/
def AttacksLWE {𝒢 : GateSet} (V : QuantumCircuit 𝒢.Gate) (solver : Bool) (k m q p : ℕ) (α δ : ℚ) : Prop :=
  (1 ≤ k ∧ 1 ≤ m ∧ 2 ≤ q ∧ 0 < α ∧ α < 1 ∧ 0 < δ ∧ δ ≤ 1) ∧ ∃ _ : NeZero q, V.WellFormed ∧
    Common.AttacksLWE solver k m q p α δ V.law

end QL.P03

/-! ## Preprocessing

Short vectors of the dual lattice; what the two classical algorithms of Theorem 5.1 return. They see the
distinguisher through the law `a y` of its answer on a point of the grid `(2^(-p) ℤ/ℤ)ⁿ`, held as `y = 2^p x`. -/

namespace QL.P03

open QL.Common Matrix MeasureTheory Real
open Euclid (dual)

variable {n k p : ℕ}

/-- `d ∈ L* ∖ {0}` and `‖d‖ ≤ r`, for `L = B ℤ^n`. -/
def ShortDual (B : RatMatrix n n) (r : ℝ) (d : RatVector n) : Prop :=
  toSpace d ∈ dual (latticeOf B) ∧ d ≠ 0 ∧ ‖toSpace d‖ ≤ r

/-- The Fourier coefficient `â(d)` of the probability that the rounding of `B⁻¹ z` is accepted; here `z = B x` with `x`
uniform in `[0, 1)ⁿ`. -/
noncomputable def fourierCoefficient (B : RatMatrix n n) (a : (Fin n → ZMod (2 ^ p)) → PMF Bool) (d : RatVector n) :
    ℂ :=
  ∫ x in Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1,
    (a fun i => (round (2 ^ p * x i) : ℤ)).prob {true} *
      Complex.exp (-(2 * π * ((fun i => (d i : ℝ)) ⬝ᵥ (B.map (↑) : Matrix _ _ ℝ) *ᵥ x) : ℝ) * Complex.I)

/-- The columns `d_1, …, d_k` of `S` are a basis of a primitive sublattice `L'` of `L*`, the matrix `Γ` is positive
definite, and Theorem 5.1 (b) holds; `‖∑ x_i d_i‖_Γ² = xᵀ Γ x` and `det(L')² = det(Sᵀ S)`. -/
def IsDenseSublattice (B : RatMatrix n n) (a : (Fin n → ZMod (2 ^ p)) → PMF Bool) (τ δ κ : ℝ) (S : RatMatrix n k)
    (Γ : RatMatrix k k) : Prop :=
  let vector (x : Fin k → ℤ) : RatVector n := S *ᵥ fun j => x j
  let squaredNorm (x : Fin k → ℤ) : ℚ := (fun j => (x j : ℚ)) ⬝ᵥ Γ *ᵥ fun j => x j
  1 ≤ k ∧ HasIndependentColumns S ∧ IsSaturated (latticeOf S) (dual (latticeOf B)) ∧ Γ.PosDef ∧
    (∀ x, τ * ‖toSpace (vector x)‖ ≤ √(squaredNorm x)) ∧ Γ.det ≤ κ ^ (2 * k) ∧ (Sᵀ * S).det ≤ (κ / τ) ^ (2 * k) ∧
    δ / 2 ≤ ‖∑' x : {x : Fin k → ℤ // x ≠ 0}, fourierCoefficient B a (vector x) * exp (-π * squaredNorm x)‖

/-- Theorem 5.1 (c). Given the bit string `w`, `τ'² ≤ r²` and approximations within `2^(-h)` of the coordinates of
`λ + e`, which are any measurable function of this point, the program returns the integers `⟪λ, d_j⟫` for the columns
`d_j` of `S`, except with probability `10⁻⁴`, with at most `Q` runs; `failure x` bounds the probability of failure on
the input `x`. -/
def DecodesQuotient (P : PolyOracleProgram) (u Q : ℕ) (B : RatMatrix n n) (a : (Fin n → ZMod (2 ^ p)) → PMF Bool)
    (r : ℝ) (S : RatMatrix n k) (w : List Bool) (h : ℕ) : Prop :=
  ∀ τ'2 : ℚ, 0 < τ'2 → √τ'2 ≤ r → ∀ l ∈ latticeOf B, ∀ approximation : (Fin n → ℝ) → RatVector n,
    (∀ x, MeasurableSet (approximation ⁻¹' {x})) → (∀ z i, |approximation z i - z i| ≤ 2⁻¹ ^ h) →
    ∃ failure : RatVector n → ENNReal,
      (∀ x, P.Runs u (w, τ'2, x) (asOracle a) ⊤ Q fun μ : PMF (Option (Fin k → ℤ)) =>
        μ.toOuterMeasure {o | ¬∃ y ∈ o, ∀ j, (y j : ℝ) = inner ℝ l (toSpace (S.col j))} ≤ failure x) ∧
      ∫⁻ e, failure (approximation (l.ofLp + e)) ∂Measure.pi (fun _ => realGaussian √τ'2) ≤ .ofReal 1e-4

end QL.P03

/-! ## Section 21: the two kinds of reductions in the hypotheses, and the conclusion -/

namespace QL.P03

open QL.Common Crypto Real

/-- A black-box reduction. Either a program writes circuits with coherent calls to a solver `V` for the instances of
polynomial bit length, with polynomially many steps in all, and is not given `V`; or a classical polynomial-time program
uses an oracle. -/
def IsBlackBox (𝒢 : GateSet) {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
    [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] (dom : ι → Prop)
    (P : ∀ i, Search (I i) (O i)) (P' : ∀ i, Search (I' i) (O' i)) : Prop :=
  (∃ (R : PolyOracleProgram) (d : ℕ), ∀ i x (V : QuantumCircuit 𝒢.Gate), dom i → (P i).IsInstance x →
    IsSolverUpToLength V (P' i) ((bitSize (i, x) + 2) ^ d) → let y := withWidths (i, x) V; let T := (bitSize y + 2) ^ d
      R.Coherent 0 y V T T (2 / 3 ≤ (P i).wins x ·) 𝒢.Gate) ∨
  ∃ R : PolyOracleProgram, ∀ i, dom i → R.Reduces 0 i (P i) (P' i) (2 / 3)

/-- Definition 21.1, for the parameters `i` in `dom`: from a unitary circuit `V` that solves `P' i`, a deterministic
program computes one that solves `P i`. The number `b`, given in unary, is at least the bit length of `i`, and
`φ(b) = (b + 2)^d`. `V` solves the instances of bit length at most `φ(b)`, the result those of bit length at most `b`,
with at most `φ(b) (1 + |V|)` gates; the time is `φ(b) (s + 1) (log s + 2)^d` for the size `s` of `V`. -/
def IsLinearInGates (𝒢 : GateSet) {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
    [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] (dom : ι → Prop)
    (P : ∀ i, Search (I i) (O i)) (P' : ∀ i, Search (I' i) (O' i)) : Prop :=
  ∃ (M : Prog Empty Empty) (d : ℕ), ∀ i b (V : QuantumCircuit 𝒢.Gate), dom i → bitSize i ≤ b →
    V.Unitary ∧ IsSolverUpToLength V (P' i) ((b + 2) ^ d) →
    let T : ℕ := (b + 2) ^ d * (V.size + 1) * (V.size.log2 + 2) ^ d
    DeterministicTime M (i, unary b, V) T fun U : QuantumCircuit 𝒢.Gate =>
      (U.Unitary ∧ IsSolverUpToLength U (P i) b) ∧ U.gates.length ≤ (b + 2) ^ d * (1 + V.gates.length)

/-- The hypothesis of Theorem 21.2: a reduction from SIVP within `2^f` in rank `n` to SIVP within `2^f'` in rank
`n'`, for large `n'` and `c log n' ≤ f' ≤ ⌈n'/2⌉`, where `n` and `f` are computed from `(n', f')` in polynomial time,
`n'/c ≤ n ≤ c n'` and `f ≤ (1 - ε) (n/n') f' + c log n'`. -/
def ImprovesSIVP (𝒢 : GateSet) (ε c : ℝ) : Prop := ∃ (n₀ : ℕ) (n f : ℕ × ℕ → ℕ),
  let dom (i : ℕ × ℕ) := n₀ ≤ i.1 ∧ c * logb 2 i.1 ≤ i.2 ∧ i.2 ≤ (i.1 + 1) / 2
  FP (fun i : Subtype dom => i.1) (fun i => (n i, f i)) ∧
  (∀ i, dom i → i.1 / c ≤ n i ∧ n i ≤ c * i.1 ∧ f i ≤ (1 - ε) * (n i / i.1) * i.2 + c * logb 2 i.1) ∧
  IsLinearInGates 𝒢 dom (fun i => SIVP (n i) (2 ^ f i)) fun i => SIVP i.1 (2 ^ i.2)

/-- Quantum programs solve SIVP and SVP within `n^a` in time `n^O(log n)` times a polynomial in the bit length of the
input. -/
def QuasiPolynomialTime : Prop := ∃ (a : ℝ) (C : ℕ) (P₁ P₂ : Prog Empty Empty), ∀ n ≥ 1,
  let T (B : RatMatrix n n) : ℕ := n ^ (C * Nat.clog 2 n) * (bitSize B + 2) ^ C
  (∀ B, HasIndependentColumns B → QuantumTime P₁ B (T B) ((SIVP n (n ^ a)).IsSolution B) (2 / 3)) ∧
    ∀ B, HasIndependentColumns B → QuantumTime P₂ B (T B) ((SVP n (n ^ a)).IsSolution B) (2 / 3)

end QL.P03

namespace QL.P03

open QL.Common Crypto Matrix Real Filter
open Euclid (dual)

/-! ## Main theorems -/

/-- Theorem A. From a distinguisher `D` with advantage `δ` for Gaussian noise of width `τ` modulo `L = B ℤⁿ`, a quantum
algorithm finds a nonzero vector of `L*` of norm at most `C √n ln(2n/δ) / τ` with probability `1/2`, with at most
`C n⁷ δ⁻¹ ln³(2n/δ)` coherent calls, in time linear in `1/δ` and, up to a power of `log |D|`, in the size of `D`. The
bounds for the calls and the time hold for every distinguisher (`finds 0`). -/
-- Main statement QL.P03.Theorem_A is cataloged above.

/-- The converse of Theorem A (abstract, Section 5.1). From `B`, a nonzero `d ∈ L*` and `p` in unary, a distinguisher
is computed in polynomial time. Its advantage at every width `τ` is `exp(-π τ² ‖d‖²) / 2` up to the rounding error
`(π ‖Bᵀ d‖₁ + 4) 2^(-p)`; it is inverse polynomial if `‖d‖ ≤ c √(ln n) / τ` and `p` is large enough. -/
-- Main statement QL.P03.Abstract_converse is cataloged above.

/-- The second result of the abstract, as Remark 12.3 states it. With Regev's parameters (`q` prime in `[n², 2n²]`,
`m = ⌈(1 + t)(n + 1) log q⌉`, `α = 1/(√n ⌈log n⌉²)`) and for large `n`, from a circuit that breaks the cryptosystem with
advantage `n^(-c)` a quantum program solves CVP in rank `n - 1` within `O(n^(3/2) ln⁴ n)`, with probability
`1 - 2^(-n)` and in polynomial time. It is also given `n`, `m`, `q` and, in unary, `c`. -/
-- Main statement QL.P03.Abstract_Regev is cataloged above.

/-- Theorem B. From a `δ`-solver or a `δ`-distinguisher for LWE with a modulus `q = 2^l`, a quantum algorithm solves
SIVP in rank `n` within `C n^(5/4) √ℓ α^(-1/2)`, if `α q ≥ Q` and `n ≤ ξ (k l / log (Q/α) - C √n)`, where
`ℓ = ln (n m/δ)` and `Q = C n^(5/2) √(ℓ ln n)`. It makes at most `(n m/δ)^C` coherent calls. -/
-- Main statement QL.P03.Theorem_B is cataloged above.

/-- Theorem C. A classical polynomial-time algorithm is given `N` samples of LWE, truncated to `p ≥ log (C N/α)` digits,
and a solution `z` of `SIVP_γ` for `Λ^⊥(A)` whose law `Z A`, given the samples, depends on `A` only. It finds every
secret `s` except with probability `ε + 2^(-N/8)`, if `1/α ≥ C γ √(N ln (N/ε)) q^(k/N)`, `N ≥ C`, `k ≤ 3N/4`,
`q^(k/N) ≥ C √N` and `log q ≤ 2^N`. -/
-- Main statement QL.P03.Theorem_C is cataloged above.

/-- The rank `N_* = 2 k log q / log (1/α)`. -/
noncomputable def criticalRank (k q : ℕ) (α : ℝ) : ℝ := 2 * k * logb 2 q / logb 2 (1 / α)

/-- `ϑ = log² (1/α) / (4 k log q)`; `2^ϑ` is the root Hermite factor of the basic dual attack. -/
noncomputable def hermiteExponent (k q : ℕ) (α : ℝ) : ℝ := logb 2 (1 / α) ^ 2 / (4 * k * logb 2 q)

/-- Theorem 20.1, the equivalence of the title. Let `q = 2^l`, `log (1/α) ≥ C log k` and
`log (1/α) + C log k ≤ l ≤ k^K`. In all ranks `n` between `N_*/K` and `K N_*`: (a) SIVP within `2^((1+ε) ϑ n)` from a
`δ`-solver or a `δ`-distinguisher for LWE with `m ≤ k^K` samples, `δ ≥ k^(-K)`; (b) a solver for LWE with `⌈N_*⌉`
samples from a solver for SIVP within `2^((1-ε) ϑ n)`; (c) a solver for LWE with parameters `(k', q', α')`,
`ϑ' ≥ (1+ε) ϑ`, and some number `m' ≤ 5 K N_*` of samples from a circuit as in (a). With `K + 1` for `K` and
`m = ⌈N_*⌉`, (a) and (b) concern the same problem (for `N_* ≤ m ≤ k^(K+1)`: `Equivalence_of_LWE_and_SIVP` in
`PaperDetails/P03`). `C₀` is the constant in the number of digits. Each algorithm calls the circuit at most `k^C` times
and runs in time polynomial in `k`, the bit lengths and the size of the circuit; in (b) the circuit need only be correct
on instances of bit length at most `k^C`. -/
-- Main statement QL.P03.Theorem_20_1 is cataloged above.

/-- Corollary 18.9. From a solver for `SVP_γ` in rank `n + 1` on instances of bit length at most `b`, a quantum
algorithm solves SIVP within `C n √γ` in rank `n`. It makes at most `C n²` calls and a number of further steps that is
polynomial in the bit lengths of the basis and of `γ`. As in Fact 2.2, these steps touch only the `b` input and `C b³`
output qubits that are read, to which the registers of `V` are cut. -/
-- Main statement QL.P03.Corollary_18_9 is cataloged above.

/-- The last result of the abstract. A polynomial-time black-box reduction to a rank of at most `n + d`, for `n ≥ n₀`
and all rational `γ ∈ [n^c, 2^n]`, from SVP within `n^a γ^θ` to `SIVP_γ` with `θ < 2`, or from SIVP within `n^a γ^θ` to
`SVP_γ` with `θ < 1/2`, gives quasi-polynomial quantum time for SVP within polynomial factors, and also for SIVP, as in
Theorem 21.2. The solver takes instances of the ranks in a set `R(n, γ)`: one rank, or all ranks up to `n + d`. -/
-- Main statement QL.P03.Abstract_exponents is cataloged above.

/-! ## Further theorems -/

/-- Theorem 5.1, parts (a), (b), (c). The integer `κ(n, δ) = O(ln(2n/δ))` is computed in polynomial time from `n` in
unary and `δ`. Except with probability `ε`, the first program `P₁` returns a short dual vector, or a sublattice with a
matrix as in (b) and a bit string with which the second program `P₂` decodes as in (c); `H` computes `h` from this
string. Both run the distinguisher at most `u^C` times, where `u` is the sum of `n`, `⌈1/δ⌉` and the number of binary
digits of `⌈1/ε⌉`, for every distinguisher; `P₂` on every string that `P₁` can return. `P₁` is told `u`, and `P₂` is
told `u + p`; both run in time polynomial in this number and the bit length of their input. A run costs the words of
the query and of the answer. The law of the answer on the grid point `y` is `a y`; for a circuit `D`, `a` is
`circuitAnswer D (digits p)`. -/
-- Main statement QL.P03.Theorem_5_1 is cataloged above.

/-- Corollary 5.2. From a distinguisher for LWE with the fixed matrix `A`, a quantum algorithm finds `x ≠ 0` with
`Aᵀ x ≡ 0 mod q` and `‖x‖ ≤ C √m ln(2m/δ) / α` with probability `1/2`, with at most `C m⁷ δ⁻¹ ln³(2m/δ)` coherent
calls. The time is as in Theorem A. -/
-- Main statement QL.P03.Corollary_5_2 is cataloged above.

/-- Corollary 12.1. From a distinguisher for decision LWE (a) or for encryptions in Regev's cryptosystem (b), quantum
programs approximate the filtration by minima in rank `n` and solve CVP in rank `n - 1` within
`γ = C √(n m log (n m/(α δ))) log (m/δ) / α`, with probability `1 - 2^(-n)` and in time polynomial in the bit length of
the input, the size of the circuit, `m`, `1/δ` and `1/α`. A shortest of the vectors that approximate the filtration
solves SVP (`Corollary_12_1_for_SVP` in `PaperDetails/P03`). -/
-- Main statement QL.P03.Corollary_12_1 is cataloged above.

/-- Proposition 13.1. For `n ≥ 6` there are a lattice `L ⊂ ℝⁿ` with a basis `b`, a width `τ` and an acceptance function
on `ℝⁿ/L` (Borel, with values in `[0, 1]`, periodic) with advantage at least `0.72` at width `τ`, such that all nonzero
vectors of `L*` have norm at least `0.07 √n / τ`. -/
-- Main statement QL.P03.Proposition_13_1 is cataloged above.

/-- Proposition 16.5. From a solver or a distinguisher for LWE with `q = 2^l`, a quantum algorithm approximates the
filtration by minima within `C n^(3/2) ℓ / α`, if `α q ≥ C n √ℓ` and `n log (C n √ℓ/α) ≤ k l`, where
`ℓ = ln (n m/δ)`. It makes at most `(n m/δ)^C` coherent calls. For search SVP within the same factor, as Section 14.1
presents the result, see `Proposition_16_5_detailed` in `PaperDetails/P03`. -/
-- Main statement QL.P03.Proposition_16_5 is cataloged above.

/-- The sentence of the Overview on moduli that are not powers of two, which is the last claim of Remark 18.7. Theorem B
holds for all moduli `q`, with `log (q/n)` in place of `l` and `α q ≥ n Q` in place of `α q ≥ Q`. -/
-- Main statement QL.P03.Overview_moduli is cataloged above.

/-- Corollary 18.10. Let `V` solve SIS with the norm bound `β` with probability `δ`, and let `α ∈ [1/(5β), 1/(4β)]`. (a)
A distinguisher for LWE with advantage `δ/C₀`, which reads `⌈log (25 m/α)⌉` digits and has one output bit, is computed
from `V` in polynomial time (`m` in unary). (b) Under the hypotheses of Theorem B with `δ/C₀` in place of `δ`, a quantum
algorithm solves SIVP within `C n^(5/4) √(β ln (n m/δ))`, with the same `C` as in these hypotheses. -/
-- Main statement QL.P03.Corollary_18_10 is cataloged above.

/-- Corollary 19.4. In rank `N = ⌈N_*⌉`, a classical polynomial-time program that runs a solver `𝒪` for `SIVP_γ`,
`γ = α^(-1/2) / (C √(N ln N))`, at most three times, each time on a basis of a lattice of rank `N`, is a `1/2`-solver
for `LWE_(k,N,q,α)`, in the printed range of the parameters and for `p ≥ log (C N/α)` digits; `W x` is the law of its
output on the samples `x`. With the algorithm of Theorem C: `Corollary_19_4_detailed` in `PaperDetails/P03`. -/
-- Main statement QL.P03.Corollary_19_4 is cataloged above.

/-- Proposition 20.4. From a solver for SIVP within `2^f` in rank `N`, a quantum algorithm, given an integer
`f₀ ∈ [f, f + 2]`, solves SIVP within `2^((1+ε) f n/N)` in all ranks `r ≤ n`, with probability `1 - 2^(-r)` as in
Definition 20.2; calls and time are as in Theorem 20.1, with `N` for `k`. -/
-- Main statement QL.P03.Proposition_20_4 is cataloged above.

/-- Theorem 21.2. A reduction linear in the number of gates from SIVP to SIVP that changes the rank `n` by at most the
factor `c` and lowers the ratio `(log γ)/n` by the factor `1 - ε`, up to a factor `poly(n)` in `γ`, for all parameters
in the range of `ImprovesSIVP`, gives quasi-polynomial quantum time for SIVP and SVP within polynomial factors. -/
-- Main statement QL.P03.Theorem_21_2 is cataloged above.

/-- Corollary 21.3, for `n ≥ n₀` and `γ = 2^f` with `c log n ≤ f ≤ K n`. A reduction linear in the number of gates (a)
from SVP within `n^c γ^θ` to `SIVP_γ` or `GapSVP_γ`, `θ K < 2`, or (b) from SIVP within `n^c γ^θ` to `SVP_γ`,
`2 θ K < 1`, in a rank of at most `K n + c`, gives one as in Theorem 21.2, and so the conclusion of that theorem. The
given solver takes instances of the ranks in a set `R(n, f)`: one rank, or all ranks up to `K n + c`; for GapSVP every
`(B, d)` with `d > 0` is an instance. A reduction from `SVP_γ` to `SIVP_γ` or `GapSVP_γ` in the same rank, the second
question of the Overview, has `θ = K = 1` (`Reduction_in_the_same_rank` in `PaperDetails/P03`). -/
-- Main statement QL.P03.Corollary_21_3 is cataloged above.

end QL.P03
```

</details>

<details>
<summary>PaperDefs/P04.lean: definitions and source context</summary>

[Source URL](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P04.lean).

```lean
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDefs.Common.Programs
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Paper 4: Public-key encryption from GapSVP within `Õ(n)`, classically: an adaptive reduction to decision LWE in
dimension `kn` with exponential modulus

**What the paper proves.** Let `k, 1/α ≤ n^O(1)`, and consider decision LWE in dimension `kn` with noise rate `α` and
modulus `q ≥ 2^(n/2)/α`.
* Theorem 1.2: GapSVP in rank `n` within `Õ(k n α^(-1/k))` reduces classically to this problem, in time
  `n^O(1) (ln n)^O(k)` times a polynomial in the length of the input.
* Theorem 1.3: so does, within `Õ(k √n α^(-1/k))` and in time `n^O(k)`, the gap problem for the minimum normalized
  determinant `nd_min` of a sublattice.
* Corollary 1.4: Regev's scheme with modulus `2^n` in dimension `kn` is IND-CPA secure against classical
  polynomial-time adversaries unless GapSVP is easy in infinitely many ranks, within `n^(1 + 1/k + o(1))` for fixed `k`,
  or within `n (ln n)^(3/2 + δ)` for suitable `k = Θ(ln n / ln ln n)`.
* Corollary 8.3 and the abstract: decision LWE in a suitable dimension `Θ(n² ln n / ln ln n)`, also with polynomial
  moduli, is at least as hard as GapSVP within `n (ln n)^(3/2 + δ)`.
* Further: `λ₁` against `nd_min` (Section 1.1, on the second reduction) and the smoothing parameter (Corollary 8.4).

**What is assumed.** Nothing.

**Conventions.** Programs toss coins, ask one stateless oracle (a test) and halt in time whatever it answers; the
adversary of Corollary 1.4 reads a random tape (`PPTInParameter`). The time `(n (ln n)^k)^C` is written as a power of
`n ⌈log₂ n⌉^k`; the algorithm is told this number, or `n^k`.

**Where things are.** Below: the numbers of the theorems, what an algorithm solves, Regev's scheme and its security,
then the theorems. `PaperDetails/P04` has the two reductions as algorithms (Theorems 6.3 and 7.15, Proposition A.1),
Remarks 1.5, 7.16 and 7.17, and the forms `X_detailed`. For the differences from the printed text see
`docs/departures.md`. -/

@[expose] public section

/-! ## Programs that solve a lattice problem with a test for decision LWE as their oracle

The programs are classical, toss coins and ask one oracle, a test (the paper's stateless oracle) that accepts or
rejects. The columns of the rational matrix that a program is given are the basis. -/

namespace QL.P04

open Common Real Filter
open Euclid (successiveMinimum)

/-- On every basis of rank `n` and every `d > 0`, with the test as its oracle, the algorithm decides between `yes` and
`no` with probability at least `2/3`, in time polynomial in `u` and the length of the input. It asks any well-formed
queries, in any number (`⊤ ⊤`). -/
def DecidesWith (algorithm : PolyOracleProgram) (u : ℕ) {n : ℕ} {Input Query : Type} [Enc Input] [Enc Query]
    (input : RatMatrix n n → ℚ → Input) (test : Query → PMF Bool)
    (yes no : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ → Prop) : Prop :=
  ∀ basis d, HasIndependentColumns basis → 0 < d → algorithm.Runs u (input basis d) (asOracle test) ⊤ ⊤ fun output =>
    (yes (latticeOf basis) d → 2 / 3 ≤ output.prob {some true}) ∧
      (no (latticeOf basis) d → 2 / 3 ≤ output.prob {some false})

/-! ### Reductions with a large modulus -/

/-- The numbers of Theorem 1.2: `n ≥ 3`, `q ≥ 2`, `k, m, p ≥ 1`, and `0 < α < 1` with rational `α²` and
`α q ≥ 2^(n/2)`. -/
structure Parameters : Type where
  (n q k m p : ℕ)
  αSquared : ℚ
  rank : 3 ≤ n
  modulus : 2 ≤ q
  positive : 1 ≤ k ∧ 1 ≤ m ∧ 1 ≤ p
  rate : 0 < √αSquared ∧ √αSquared < 1
  width : (2 : ℝ) ^ (n / 2 : ℝ) ≤ √αSquared * q

namespace Parameters

variable (x : Parameters)

instance : NeZero x.q := ⟨by have := x.modulus; omega⟩

/-- The noise rate. -/
noncomputable def α : ℝ := √x.αSquared

/-- `k, m, p, 1/α ≤ n^c` -/
def Bounded (c : ℝ) : Prop := x.k ≤ (x.n : ℝ) ^ c ∧ x.m ≤ (x.n : ℝ) ^ c ∧ x.p ≤ (x.n : ℝ) ^ c ∧ 1 / x.α ≤ (x.n : ℝ) ^ c

/-- The test has advantage at least `1/p` on `LWE_(kn, m, q, α)`. -/
def Distinguishes (test : LWETest (x.k * x.n) x.m x.q) : Prop := 1 / x.p ≤ test.advantage x.α

/-- The input: the numbers, a basis and a rational number. -/
def input (basis : RatMatrix x.n x.n) (d : ℚ) : (ℕ × ℕ × ℕ × ℕ × ℕ × ℚ) × RatMatrix x.n x.n × ℚ :=
  ((x.n, x.q, x.k, x.m, x.p, x.αSquared), basis, d)

/-- The algorithm decides between `yes` and `no` with every test of advantage at least `1/p`. -/
def Decides (algorithm : PolyOracleProgram) (u : ℕ) (yes no : Submodule ℤ (EuclideanSpace ℝ (Fin x.n)) → ℝ → Prop) :
    Prop :=
  ∀ test, x.Distinguishes test → DecidesWith algorithm u x.input test yes no

/-- `√(kn) T₀ (T₀/α)^(1/k)` -/
noncomputable def factor (T₀ : ℝ) : ℝ := √(x.k * x.n) * T₀ * (T₀ / x.α) ^ (1 / x.k : ℝ)

end Parameters

/-! ### Polynomial-time algorithms for GapSVP -/

/-- The algorithm halts in polynomial time on all bases, of all ranks, and all `d > 0`, whatever the oracle answers. It
is told no further number (`0`). -/
def PolynomialOnBases (algorithm : PolyOracleProgram) : Prop :=
  ∀ n (basis : RatMatrix n n) (d : ℚ), HasIndependentColumns basis → 0 < d → algorithm.Halts 0 (basis, d)

/-- With the test as its oracle, the algorithm solves GapSVP in rank `n` within `γ`. -/
def SolvesGapSVP (algorithm : PolyOracleProgram) (n : ℕ) (γ : ℝ) {Query : Type} [Enc Query]
    (test : Query → PMF Bool) : Prop :=
  DecidesWith (n := n) algorithm 0 Prod.mk test (fun L d => successiveMinimum L 1 ≤ d)
    fun L d => γ * d < successiveMinimum L 1

/-! ### Polynomial moduli -/

/-- The largest integer `k` with `⌈log₂ n⌉^k ≤ n^c₀`, for `n ≥ 4`. -/
def largestExponent (c₀ n : ℕ) : ℕ := Nat.log (Nat.clog 2 n) (n ^ c₀)

/-- Decision LWE in the given dimension is at least as hard as GapSVP within `γ`: for all moduli `q ≤ 2^n`, numbers of
samples `m ≤ n^c'` and rates `n^(-c) ≤ β < 1` with `β q ≥ 2 √(n · dimension)` that are computed from `1^n` in polynomial
time, one polynomial-time oracle algorithm solves GapSVP, for large `n`, with every test of advantage `n^(-c')`. The
numbers are given for all `n` and satisfy the conditions for large `n`. -/
def HardInDimension (c c' : ℝ) (dimension : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  ∀ (q m : ℕ → ℕ) [∀ n, NeZero (q n)] (βSquared : ℕ → ℚ), FP unary (fun n => (q n, m n, βSquared n)) →
    (∀ᶠ n in atTop, q n ≤ 2 ^ n ∧ 1 ≤ m n ∧ m n ≤ (n : ℝ) ^ c' ∧ (n : ℝ) ^ (-c) ≤ √(βSquared n) ∧ √(βSquared n) < 1 ∧
      2 * √(n * dimension n) ≤ √(βSquared n) * q n) →
    ∃ algorithm, PolynomialOnBases algorithm ∧ ∀ᶠ n in atTop, ∀ test : LWETest (dimension n) (m n) (q n),
      (n : ℝ) ^ (-c') ≤ test.advantage √(βSquared n) → SolvesGapSVP algorithm n (γ n) test

end QL.P04

/-! ## Regev's encryption scheme (Definition 8.1)

The scheme, its parameters in Corollary 1.4, and what it means that its security rests on GapSVP. -/

namespace QL.P04

open Common Real Filter

section
variable {dimension m q : ℕ}

/-- A public key is a list of `m` LWE samples `(a_i, b_i)`. -/
abbrev PublicKey (dimension m q : ℕ) : Type := Samples (ZMod q) (ZMod q) m dimension

/-- A ciphertext `(a, b)`. -/
abbrev Ciphertext (dimension q : ℕ) : Type := (Fin dimension → ZMod q) × ZMod q

/-- The public key and the uniform secret key `s`; the errors are rounded Gaussians of width `α q`. -/
noncomputable def keyPair (dimension m q : ℕ) [NeZero q] (α : ℝ) :
    PMF (PublicKey dimension m q × (Fin dimension → ZMod q)) :=
  (uniformLaw _).bind fun s => (lweSamplesAt (errors q m (floorLaw (α * q) (1 / 2))) s).map (·, s)

/-- The sum of the samples in a uniform subset, with `⌊q/2⌋` added to the last entry if the bit is one. -/
noncomputable def encryption (key : PublicKey dimension m q) (bit : Bool) : PMF (Ciphertext dimension q) :=
  (uniformLaw (Fin m → Bool)).map fun subset =>
    (∑ i with subset i, key.1 i, (if bit then ((q / 2 : ℕ) : ZMod q) else 0) + ∑ i with subset i, key.2 i)

/-- Zero if `b - ⟨a, s⟩` is closer to `0` than to `⌊q/2⌋` modulo `q`, else one. -/
def decryption (s : Fin dimension → ZMod q) (x : Ciphertext dimension q) : Bool :=
  ¬(x.2 - x.1 ⬝ᵥ s).valMinAbs.natAbs < (x.2 - x.1 ⬝ᵥ s - ((q / 2 : ℕ) : ZMod q)).valMinAbs.natAbs

variable [NeZero q]

/-- The probability that an encryption of the bit is decrypted to the other bit. -/
noncomputable def decryptionError (dimension m q : ℕ) [NeZero q] (α : ℝ) (bit : Bool) : ℝ :=
  ((keyPair dimension m q α).bind fun keys => (encryption keys.1 bit).map (decryption keys.2)).prob {bit}ᶜ

/-- IND-CPA: the absolute difference of the probabilities of accepting a public key with an encryption of zero and of
one. -/
noncomputable def cpaAdvantage (α : ℝ) (adversary : PublicKey dimension m q × Ciphertext dimension q → PMF Bool) : ℝ :=
  let view (bit : Bool) := ((keyPair dimension m q α).map Prod.fst).bind fun key => (encryption key bit).map (key, ·)
  Cryptography.testAdvantage adversary (view false) (view true)

end

/-- The number `m = (kn + 1) n + 2n` of samples in a public key. -/
def sampleCount (k n : ℕ) : ℕ := (k * n + 1) * n + 2 * n

/-- The noise rate `α = 1/(8 ⌈log₂ n⌉ √m)`. -/
noncomputable def noiseRate (k n : ℕ) : ℝ := 1 / (8 * Nat.clog 2 n * √(sampleCount k n))

/-- The scheme in dimension `k(n) n` with modulus `2^n`. It errs with probability at most `2 exp(-π ⌈log₂ n⌉²)` for
large `n`. There is `C` such that every probabilistic polynomial-time adversary gives a polynomial-time algorithm that
solves GapSVP within `C · factor n` for all large `n` at which the advantage is at least `n^(-c)`. As in the proof and
in Table 1.1, one polynomial-time reduction does this for large `n` with every adversary as its oracle. -/
def EncryptionFromGapSVP (c : ℝ) (k : ℕ → ℕ) (factor : ℕ → ℝ) : Prop :=
  let View (n : ℕ) := PublicKey (k n * n) (sampleCount (k n) n) (2 ^ n) × Ciphertext (k n * n) (2 ^ n)
  let Wins (n : ℕ) (adversary : View n → PMF Bool) := (n : ℝ) ^ (-c) ≤ cpaAdvantage (noiseRate (k n) n) adversary
  (∀ᶠ n in atTop, ∀ bit, decryptionError (k n * n) (sampleCount (k n) n) (2 ^ n) (noiseRate (k n) n) bit ≤
    2 * exp (-π * Nat.clog 2 n ^ 2)) ∧
  ∃ C : ℕ, (∀ adversary : ∀ n, View n → PMF Bool,
    Cryptography.PPTInParameter adversary → ∃ algorithm, PolynomialOnBases algorithm ∧
      ∀ᶠ n in atTop, Wins n (adversary n) → SolvesGapSVP algorithm n (C * factor n) (Query := Empty) nofun) ∧
    ∃ reduction, PolynomialOnBases reduction ∧ ∀ᶠ n in atTop, ∀ adversary : View n → PMF Bool,
      Wins n adversary → SolvesGapSVP reduction n (C * factor n) adversary

end QL.P04

namespace QL.P04

open Common Real Filter Asymptotics
open Euclid (successiveMinimum smoothingParameter minNormalizedDet)

/-! ## Main theorems -/

/-- Theorem 1.2: for `k, m, p, 1/α ≤ n^c` and `α q ≥ 2^(n/2)`, with a test of advantage `1/p` on `LWE_(kn, m, q, α)` as
oracle, `λ₁(L) ≤ d` or `λ₁(L) > C √k n T₀ (T₀/α)^(1/k) d` is decided in time polynomial in `n ⌈log₂ n⌉^k` and the length
of the input. -/
-- Main statement QL.P04.Theorem_1_2 is cataloged above.

/-- Theorem 1.3, likewise: `nd_min(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` is decided in time polynomial in
`n^k` and the length of the input. -/
-- Main statement QL.P04.Theorem_1_3 is cataloged above.

/-- Corollary 1.4 (a), with the sentence on decryption errors after it: a polynomial-time adversary against Regev's
scheme with modulus `2^n` in dimension `kn`, for constant `k`, with advantage `n^(-c)` for infinitely many `n` gives a
polynomial-time algorithm for GapSVP within `C n^(1 + 1/k) (ln n)^(1 + 2/k)` in almost all of these ranks. -/
-- Main statement QL.P04.Corollary_1_4a is cataloged above.

/-- Corollary 1.4 (b), likewise: `k` is the largest integer with `⌈log₂ n⌉^k ≤ n^c₀`, so `k = Θ(ln n / ln ln n)`, and
the factor is `C n (ln n)^(3/2 + 1/c₀)`. -/
-- Main statement QL.P04.Corollary_1_4b is cataloged above.

/-- Corollary 8.3: let `k` be as in Corollary 1.4 (b), `n' = (kn + 3) n`, `n^(-c) ≤ β < 1`, `2 √(n n')/β ≤ q' ≤ 2^n` and
`m' ≤ n^c'`, computed from `n` in polynomial time. With a test of advantage `n^(-c')` on `LWE_(n', m', q', β)` as
oracle, a polynomial-time algorithm solves GapSVP within `C n (ln n)^(3/2 + (1 + c)/c₀)` for large `n`. -/
-- Main statement QL.P04.Corollary_8_3 is cataloged above.

/-- The statement on polynomial moduli in the abstract and in Section 1.1: Corollary 8.3, with the same meaning of `c`
and `c'`, in a dimension `Θ(n² ln n / ln ln n)` and with the factor `n (ln n)^(3/2 + δ)`. The dimension is that of
Corollary 8.3 for any integer `c₀ > (1 + c)/δ`, as the sentence after its proof says. -/
-- Main statement QL.P04.Abstract_polynomialModuli is cataloged above.

/-! ## Further theorems -/

/-- Section 1.1 on the second reduction, for the numbers, the time and the probability `2/3` of Theorem 1.2:
`λ₁(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` is decided. -/
-- Main statement QL.P04.Statement_secondReduction is cataloged above.

/-- Corollary 8.4: for `0 < ε ≤ 1/2`, `η_ε(L') ≤ s` or `η_ε(L') > 2 γ (10 (ln n + 2) + √(ln(1/ε))) s` is decided. The
factor `γ` and the time have the form of Theorem 1.3; one algorithm serves all `ε`. -/
-- Main statement QL.P04.Corollary_8_4 is cataloged above.

end QL.P04
```

</details>

**Attribution for this section.** The formal statements and source descriptions are excerpts from Anthropic, PBC, *formal-math*, copyright 2026, released under Apache License 2.0. They have been reorganized into this catalog; mathematical content in code blocks is retained from the cited source. [License](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/LICENSE) · [Lattices notice](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/NOTICE).
