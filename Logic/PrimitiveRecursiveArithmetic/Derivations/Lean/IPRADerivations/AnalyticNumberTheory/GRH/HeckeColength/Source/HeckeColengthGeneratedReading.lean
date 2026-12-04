import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthGeneratedMinor

/-!
# Read a generated original matrix cell from its listed edge data

Evaluate the actual packet's original block using its little-endian
digit reader. The resulting residue is the original origin-filtered
sum with its transition, depth and two letter factors.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthGeneratedReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open StandardArithmetic (eval_eq eval_rem holds_lt holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthPackedMinor (modulus width order originalCoordinate)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthComputedEdge (computedEdgeEntry computed_edge_entry_reads_sum)
open HeckeColengthGeneratedMatrix (sourceSchedules sourceCell)
open HeckeColengthGeneratedMinor (generatedPacket generated_original_coordinate_at)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The original-block digit reader gives the residue encoded by the
computed source cell, at its live row and column. -/
theorem read_generated_original_cell {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C H : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (i j : Fin (termValue (order P) e)) :
    (∑ l : Fin (termValue (width P) e),
      φ (termValue (originalCoordinate (generatedPacket P C H) (num i.val) (num j.val) (num l.val)) e) * basis l) =
      readResidueVector φ (sourceCell P C H (num i.val) (num j.val)) (width P) basis := by
  unfold readResidueVector
  refine Finset.sum_congr rfl fun l _ => ?_
  let x : PTm k := num i.val
  let y : PTm k := num j.val
  let z : PTm k := num l.val
  let Δ := [lt z (width P), lt y (order P), lt x (order P), le one (modulus P),
    le one (width P), le one (order P)]
  have hx : naturalTerms.Holds (lt x (order P)) e := (holds_lt _ _ e).2 (by simpa only [x, eval_numeral] using i.isLt)
  have hy : naturalTerms.Holds (lt y (order P)) e := (holds_lt _ _ e).2 (by simpa only [y, eval_numeral] using j.isLt)
  have hz : naturalTerms.Holds (lt z (width P)) e := (holds_lt _ _ e).2 (by simpa only [z, eval_numeral] using l.isLt)
  have hQ : naturalTerms.Holds (le one (modulus P)) e :=
    (holds_le _ _ e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]; exact hq)
  have hD : naturalTerms.Holds (le one (width P)) e :=
    (holds_le _ _ e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]; exact Nat.zero_lt_of_lt l.isLt)
  have hM : naturalTerms.Holds (le one (order P)) e :=
    (holds_le _ _ e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]; exact Nat.zero_lt_of_lt i.isLt)
  have proof := generated_original_coordinate_at (Γ := Δ) P C H x y z
    Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk.wk.wk Prf.hyp0.wk.wk.wk.wk.wk
    Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have h := naturalTerms_sound proof e (by simp [Δ, hx, hy, hz, hQ, hD, hM])
  change termValue (originalCoordinate (generatedPacket P C H) x y z) e =
    termValue (rem (entry (sourceCell P C H x y) z) (modulus P)) e at h
  change φ (termValue (originalCoordinate (generatedPacket P C H) x y z) e) * basis l =
    φ (termValue (entry (sourceCell P C H x y) z) e) * basis l
  rw [h, eval_rem _ _ e hq, ZMod.natCast_mod]

private theorem cell_congr {X Y i j : PTm k} (h : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] cell X i j ≐ cell Y i j :=
  entry_congr (entry_congr h (.eqRefl i)) (.eqRefl j)

/-- The typed schedule constructor sends its separate tables to the
same selected source cell with the original indices. -/
theorem source_cell_schedules_at (P C E N p Z O Y S A B i j : PTm k) :
    Γ ⊢[PRAAx] sourceCell P C (sourceSchedules E N p Z O Y S A B) i j ≐
      computedEdgeEntry P C E (entry O i) (entry Y j) (cell S i j) N p Z (cell A i j) (cell B i j) := by
  let data := sourceSchedules E N p Z O Y S A B
  have arith := fst_pair (Γ := Γ) (pairT (pairT E N) (pairT p Z)) (pairT (pairT O Y) (pairT S (pairT A B)))
  have tables := snd_pair (Γ := Γ) (pairT (pairT E N) (pairT p Z)) (pairT (pairT O Y) (pairT S (pairT A B)))
  have en := (congrFst arith).eqTrans (fst_pair (pairT E N) (pairT p Z))
  have pz := (congrSnd arith).eqTrans (snd_pair (pairT E N) (pairT p Z))
  have oy := (congrFst tables).eqTrans (fst_pair (pairT O Y) (pairT S (pairT A B)))
  have sab := (congrSnd tables).eqTrans (snd_pair (pairT O Y) (pairT S (pairT A B)))
  have ab := (congrSnd sab).eqTrans (snd_pair S (pairT A B))
  change Γ ⊢[PRAAx] computedEdgeEntry P C (fstT (fstT (fstT data)))
    (entry (fstT (fstT (sndT data))) i) (entry (sndT (fstT (sndT data))) j)
    (cell (fstT (sndT (sndT data))) i j) (sndT (fstT (fstT data))) (fstT (sndT (fstT data)))
    (sndT (sndT (fstT data))) (cell (fstT (sndT (sndT (sndT data)))) i j)
      (cell (sndT (sndT (sndT (sndT data)))) i j) ≐ _
  dsimp only [data, sourceSchedules]
  ipra_congr (computedEdgeEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) : PTm 11)
    with [.eqRefl P, .eqRefl C, (congrFst en).eqTrans (fst_pair E N),
      entry_congr ((congrFst oy).eqTrans (fst_pair O Y)) (.eqRefl i),
      entry_congr ((congrSnd oy).eqTrans (snd_pair O Y)) (.eqRefl j),
      cell_congr ((congrFst sab).eqTrans (fst_pair S (pairT A B))),
      (congrSnd en).eqTrans (snd_pair E N), (congrFst pz).eqTrans (fst_pair p Z),
      (congrSnd pz).eqTrans (snd_pair p Z), cell_congr ((congrFst ab).eqTrans (fst_pair A B)),
      cell_congr ((congrSnd ab).eqTrans (snd_pair A B))]

/-- The original block of the generated packet reads the literal
nested source contraction at the same row and column. -/
theorem read_generated_original_nested_sum {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C E N p Z O Y S A B : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (i j : Fin (termValue (order P) e)) :
    let H := sourceSchedules E N p Z O Y S A B
    let x : PTm k := num i.val
    let y : PTm k := num j.val
    let read := fun V => readResidueVector φ V (width P) basis
    (∑ l : Fin (termValue (width P) e),
      φ (termValue (originalCoordinate (generatedPacket P C H) x y (num l.val)) e) * basis l) =
      ∑ b : Fin (termValue E e), let z := num b.val
        if termValue (entry (entry O x) z) e = termValue (entry Y y) e then
          read (entry (cell S x y) z) *
            ∑ t : Fin (termValue N e), φ (termValue p e)^termValue (entry Z (num t.val)) e *
              (read (entry (entry (cell A x y) z) (num t.val)) *
                read (entry (entry (cell B x y) z) (num t.val)))
        else 0 := by
  dsimp only
  rw [read_generated_original_cell φ _ _ hq basis i j,
    read_residue_vector_of_value_eq φ (width P) basis
      (StandardArithmetic.eval_eq e (source_cell_schedules_at P C E N p Z O Y S A B (num i.val) (num j.val))),
    computed_edge_entry_reads_sum φ _ _ _ _ _ _ _ _ _ _ hq basis hTable]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthGeneratedReading
