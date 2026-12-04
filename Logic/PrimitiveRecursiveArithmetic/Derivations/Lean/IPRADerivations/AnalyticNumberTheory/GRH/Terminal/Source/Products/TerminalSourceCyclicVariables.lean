import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteCyclicAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.RuntimeDeterminantPermutationReading

/-!
# Shared source variables at the same unit samples

Store the sample of each original variable label as a vector in the same
literal cyclic algebra. The entry at label `a` is the power `X^(j * b^a)`.
This is the input array for the short-basis row action. The marked polynomial
samples are the corresponding products of minors before that action.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceCyclicVariables

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardArithmetic (eval_mul eval_pw eval_rem eval_succ eval_zero holds_lt)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector)
open TerminalFiniteCyclicAlgebra (cyclicPowerTable cyclic_power_embedding_law)
open TerminalFillingCyclotomicReading (unitNode)
open TerminalSourceDiagram (PrefixDiagram Assignment labelTerm sourceDiagramCode source_pair_lt_cap)
open TerminalDiagramRadix (diagramLabelCount)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {Γ : List (Fm PTm k)}

ipra_subst cyclicPowerTable [cyclicPowerTable, subst_table, PTm.subst_succ]

/-- The literal basis vector with exponent `a`, reduced to the cyclic order.
Use the existing multiplication table entry for multiplying that basis
element by the degree-zero vector. -/
def cyclicMonomial (H a : PTm k) : PTm k := cell (cyclicPowerTable H) (rem a (succ H)) zero

ipra_subst cyclicMonomial [subst_cell, subst_cyclicPowerTable, rem, subst_ap2, PTm.subst_succ, PTm.subst_zero]

/-- At each chosen root the monomial code reads that same power of the root,
including powers exceeding the order. -/
theorem read_cyclic_monomial (H a : PTm k) (e : Fin k → ℕ) (ζ : ℂ)
    (hζ : ζ ^ (termValue H e + 1) = 1) :
    readBasisVector (RingHom.id ℂ) (cyclicMonomial H a) (succ H) e (fun l => ζ ^ l.val) =
      ζ ^ termValue a e := by
  have hWidth : 0 < termValue (succ H) e := by rw [eval_succ]; exact Nat.succ_pos _
  let i : Fin (termValue (succ H) e) := ⟨termValue (rem a (succ H)) e, by
    rw [eval_rem _ _ _ hWidth]
    exact Nat.mod_lt _ hWidth⟩
  let j : Fin (termValue (succ H) e) := ⟨0, hWidth⟩
  have fromTable := (cyclic_power_embedding_law H e ζ hζ i j).symm
  unfold readBasisVector
  simp only [RingHom.id_apply, cyclicMonomial, cell] at *
  calc
    _ = ∑ l : Fin (termValue (succ H) e),
          readGaussian (basisProductEntry (cyclicPowerTable H) (num i.val) (num j.val) (num l.val)) e *
            ζ ^ l.val := by
      apply Finset.sum_congr rfl
      intro l _
      have eq : termValue (entry (entry (entry (cyclicPowerTable H) (rem a (succ H))) zero) (num l.val)) e =
          termValue (basisProductEntry (cyclicPowerTable H) (num i.val) (num j.val) (num l.val)) e := by
        simp only [basisProductEntry, eval_entry, eval_numeral, eval_zero, i, j]
      rw [read_eq_of_value_eq e eq]
    _ = ζ ^ i.val * ζ ^ j.val := fromTable
    _ = _ := by
      simp only [i, j, pow_zero, mul_one]
      rw [eval_rem _ _ _ hWidth, eval_succ, ← pow_eq_pow_mod (termValue a e) hζ]

/-- The exact shared sample of paired label `a` at node index `j`. -/
def cyclicVariable (H b j a : PTm k) : PTm k := cyclicMonomial H (j * pw b a)

ipra_subst cyclicVariable [subst_cyclicMonomial, PTm.subst_mul, pw, subst_ap2]

private def variableData (H b j : PTm k) : PTm k := pairT H (pairT b j)
ipra_subst variableData [subst_pairT]

private def variableBody : PTm 2 :=
  cyclicVariable (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The single coded array of unit inputs for all live variable labels. -/
def cyclicVariableArray (H b j L : PTm k) : PTm k := sequence variableBody L (variableData H b j)

/-- An open label reads the exact computed variable sample. -/
theorem cyclic_variable_array_at (H b j L a : PTm k) (ha : Γ ⊢[PRAAx] lt a L) :
    Γ ⊢[PRAAx] entry (cyclicVariableArray H b j L) a ≐ cyclicVariable H b j a := by
  refine (sequence_decode variableBody ha).eqTrans ?_
  simp only [variableBody, variableData, inst2, subst_cyclicVariable, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) H (pairT b j)
  ipra_congr (cyclicVariable (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair H (pairT b j), (congrFst tail).eqTrans (fst_pair b j),
      (congrSnd tail).eqTrans (snd_pair b j), .eqRefl a]

/-- Each live array entry reads the exact input to the known unit-node
specialization under the same chosen complex root. -/
theorem read_cyclic_variable_array_at (H b j L a : PTm k) (e : Fin k → ℕ) (ζ : ℂ)
    (hζ : ζ ^ (termValue H e + 1) = 1) (ha : termValue a e < termValue L e) :
    readBasisVector (RingHom.id ℂ) (entry (cyclicVariableArray H b j L) a) (succ H) e
        (fun l => ζ ^ l.val) = (ζ ^ termValue j e) ^ (termValue b e) ^ termValue a e := by
  have spec := StandardArithmetic.eval_eq_single e ((holds_lt a L e).mpr ha)
    (cyclic_variable_array_at H b j L a Prf.hyp0)
  have eq : readBasisVector (RingHom.id ℂ) (entry (cyclicVariableArray H b j L) a) (succ H) e (fun l => ζ ^ l.val) =
      readBasisVector (RingHom.id ℂ) (cyclicVariable H b j a) (succ H) e (fun l => ζ ^ l.val) := by
    unfold readBasisVector
    apply Finset.sum_congr rfl
    intro l _
    have h : termValue (entry (entry (cyclicVariableArray H b j L) a) (num l.val)) e =
        termValue (entry (cyclicVariable H b j a) (num l.val)) e := by
      rw [eval_entry (entry (cyclicVariableArray H b j L) a), eval_entry (cyclicVariable H b j a), spec]
    rw [read_eq_of_value_eq e h]
  rw [eq, cyclicVariable, read_cyclic_monomial _ _ _ _ hζ, eval_mul, eval_pw, ← pow_mul]

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

/-- Reading the actual source diagram's paired label gives exactly the
root-of-unity variable at that colour fibre and prefix column. -/
theorem read_source_diagram_unit_variable (A : PrefixDiagram Row Colour n m colour colourAt)
    (H b : PTm 0) (z : Fin (termValue H Assignment + 1))
    (j : Fin m) (a c : Fin (A.dimensions j)) :
    let L := diagramLabelCount (sourceDiagramCode A)
    let label := labelTerm (A.enumeration (A.fibre j a).val).val c.val
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (termValue H Assignment + 1 : ℕ))
    readBasisVector (RingHom.id ℂ) (entry (cyclicVariableArray H b (num z.val) L) label)
      (succ H) Assignment (fun l => ζ ^ l.val) =
        unitNode (termValue H Assignment) z ^ (termValue b Assignment) ^ termValue label Assignment := by
  intro L label ζ
  have hζ : ζ ^ (termValue H Assignment + 1) = 1 :=
    (Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)).pow_eq_one
  have ha : termValue label Assignment < termValue L Assignment := source_pair_lt_cap A j a c
  rw [read_cyclic_variable_array_at H b (num z.val) L label Assignment ζ hζ ha, eval_numeral]
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceCyclicVariables
