import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthEdgeEntry
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthLetterDepth

/-!
# The edge matrix entry generated from its lower inputs

At each directed edge, form the original left letter, depth diagonal,
right letter product. The origin selector and transition factor stay
explicit when these computed coefficients are summed.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthComputedEdge

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode subst_sequence)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthEdgeEntry (edgeEntry subst_edgeEntry edge_entry_reads_sum)
open HeckeColengthLetterDepth (letterDepthCell subst_letterDepthCell letter_depth_cell_reads_sum)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open StandardArithmetic (eval_eq_single holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 260000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def scheduleData (P C N p Z A B : PTm k) : PTm k :=
  pairT (pairT P C) (pairT (pairT N p) (pairT Z (pairT A B)))

ipra_subst scheduleData [subst_pairT]

private def letterAt (P C N p Z A B b : PTm k) : PTm k :=
  letterDepthCell P C N p Z (entry A b) (entry B b)

ipra_subst letterAt [subst_letterDepthCell, subst_entry]

private def scheduleBody : PTm 2 :=
  letterAt (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1))))
    (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1))))) (var 0)

/-- Compute the literal letter/depth cell at each of the considered
edges, with the same original exponent depth schedule. -/
def letterSchedule (P C E N p Z A B : PTm k) : PTm k :=
  sequence scheduleBody E (scheduleData P C N p Z A B)

ipra_subst letterSchedule [subst_sequence, subst_scheduleData]

theorem letter_schedule_at (P C E N p Z A B b : PTm k) (hb : Γ ⊢[PRAAx] lt b E) :
    Γ ⊢[PRAAx] entry (letterSchedule P C E N p Z A B) b ≐
      letterDepthCell P C N p Z (entry A b) (entry B b) := by
  refine (sequence_decode scheduleBody hb).eqTrans ?_
  simp only [scheduleBody, scheduleData, inst2, subst_letterAt, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT (pairT N p) (pairT Z (pairT A B)))
  have hTail := snd_pair (Γ := Γ) (pairT P C) (pairT (pairT N p) (pairT Z (pairT A B)))
  have np := (congrFst hTail).eqTrans (fst_pair (pairT N p) (pairT Z (pairT A B)))
  have zab := (congrSnd hTail).eqTrans (snd_pair (pairT N p) (pairT Z (pairT A B)))
  have ab := (congrSnd zab).eqTrans (snd_pair Z (pairT A B))
  change Γ ⊢[PRAAx] _ ≐ letterAt P C N p Z A B b
  ipra_congr (letterAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      (congrFst np).eqTrans (fst_pair N p), (congrSnd np).eqTrans (snd_pair N p),
      (congrFst zab).eqTrans (fst_pair Z (pairT A B)),
      (congrFst ab).eqTrans (fst_pair A B), (congrSnd ab).eqTrans (snd_pair A B), .eqRefl b]

/-- One original edge entry from its origins, transitions, prime
depths and two letter matrix slices. -/
def computedEdgeEntry (P C E O y S N p Z A B : PTm k) : PTm k :=
  edgeEntry P C E O y S (letterSchedule P C E N p Z A B)

ipra_subst computedEdgeEntry [subst_edgeEntry, subst_letterSchedule]

/-- In the common residue algebra the generated entry is exactly the
origin-filtered transition times the charged letter-matrix product. -/
theorem computed_edge_entry_reads_sum {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C E O y S N p Z A B : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l) :
    readResidueVector φ (computedEdgeEntry P C E O y S N p Z A B) (width P) basis =
      ∑ b : Fin (termValue E e),
        if termValue (entry O (num b.val)) e = termValue y e then
          readResidueVector φ (entry S (num b.val)) (width P) basis *
            ∑ t : Fin (termValue N e), φ (termValue p e)^termValue (entry Z (num t.val)) e *
              (readResidueVector φ (entry (entry A (num b.val)) (num t.val)) (width P) basis *
                readResidueVector φ (entry (entry B (num b.val)) (num t.val)) (width P) basis)
        else 0 := by
  unfold computedEdgeEntry
  rw [edge_entry_reads_sum φ _ _ _ _ _ _ hq basis hTable]
  apply Finset.sum_congr rfl
  intro b _
  have hb := (holds_lt (num b.val) E e).2 (by simpa only [eval_numeral] using b.isLt)
  rw [read_residue_vector_of_value_eq φ (width P) basis
    (eval_eq_single e hb (letter_schedule_at P C E N p Z A B (num b.val) Prf.hyp0)),
    letter_depth_cell_reads_sum φ _ _ _ _ _ _ hq basis hTable]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthComputedEdge
