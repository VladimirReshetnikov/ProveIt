import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthComputedEdge
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthMatrixWord

/-!
# Generate the original packed edge matrix from its filtered schedules

The row provides the origin sequence and the column provides its
class label. The transition and letter slices are looked up at the
same matrix cell before the exact edge contraction.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthGeneratedMatrix

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open HeckeColengthPackedMinor (modulus width order)
open HeckeColengthComputedEdge (computedEdgeEntry subst_computedEdgeEntry)
open HeckeColengthMatrixWord (matrixWord subst_matrixWord matrix_word_lt matrix_word_digit)

set_option autoImplicit false
set_option maxHeartbeats 280000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The literal directed edge count and exponent count, the prime
and depth schedule, the origin rows and class labels, and the three
coefficient-slice tables. -/
def sourceSchedules (E N p Z O Y S A B : PTm k) : PTm k :=
  pairT (pairT (pairT E N) (pairT p Z)) (pairT (pairT O Y) (pairT S (pairT A B)))

ipra_subst sourceSchedules [subst_pairT]

private abbrev edgeCount (H : PTm k) : PTm k := fstT (fstT (fstT H))
private abbrev exponentCount (H : PTm k) : PTm k := sndT (fstT (fstT H))
private abbrev prime (H : PTm k) : PTm k := fstT (sndT (fstT H))
private abbrev depths (H : PTm k) : PTm k := sndT (sndT (fstT H))
private abbrev origins (H : PTm k) : PTm k := fstT (fstT (sndT H))
private abbrev targets (H : PTm k) : PTm k := sndT (fstT (sndT H))
private abbrev transitions (H : PTm k) : PTm k := fstT (sndT (sndT H))
private abbrev leftLetters (H : PTm k) : PTm k := fstT (sndT (sndT (sndT H)))
private abbrev rightLetters (H : PTm k) : PTm k := sndT (sndT (sndT (sndT H)))

/-- Generate a chosen matrix cell from the separate source schedules. -/
def sourceCell (P C H i j : PTm k) : PTm k :=
  computedEdgeEntry P C (edgeCount H) (entry (origins H) i) (entry (targets H) j)
    (cell (transitions H) i j) (exponentCount H) (prime H) (depths H)
    (cell (leftLetters H) i j) (cell (rightLetters H) i j)

ipra_subst sourceCell [subst_computedEdgeEntry, subst_cell, subst_entry, subst_fstT, subst_sndT]

private def matrixData (P C H : PTm k) : PTm k := pairT (pairT P C) H

ipra_subst matrixData [subst_pairT]

private def matrixBody : PTm 3 :=
  sourceCell (fstT (fstT (var 2))) (sndT (fstT (var 2))) (sndT (var 2)) (var 0) (var 1)

private theorem matrix_body_at (P C H i j : PTm k) :
    Γ ⊢[PRAAx] inst3 matrixBody i j (matrixData P C H) ≐ sourceCell P C H i j := by
  simp only [matrixBody, matrixData, inst3, subst_sourceCell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have pc := fst_pair (Γ := Γ) (pairT P C) H
  ipra_congr (sourceCell (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      snd_pair (pairT P C) H, .eqRefl i, .eqRefl j]

/-- Construct the original matrix word directly from the source
coefficient schedules at the packet's width, order, and modulus. -/
def computedEdgeWord (P C H : PTm k) : PTm k :=
  matrixWord matrixBody (modulus P) (width P) (order P) (matrixData P C H)

ipra_subst computedEdgeWord [subst_matrixWord, subst_matrixData, subst_fstT, subst_sndT]

theorem computed_edge_word_lt (P C H : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] lt (computedEdgeWord P C H) (pw (modulus P) (order P * order P * width P)) :=
  matrix_word_lt _ _ _ _ _ hq

/-- Read the generated word at the exact original address. -/
theorem computed_edge_word_coordinate (P C H i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hd : Γ ⊢[PRAAx] le one (width P))
    (hm : Γ ⊢[PRAAx] le one (order P))
    (hi : Γ ⊢[PRAAx] lt i (order P)) (hj : Γ ⊢[PRAAx] lt j (order P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] digit (modulus P) (computedEdgeWord P C H)
      (l + width P * (j + order P * i)) ≐ rem (entry (sourceCell P C H i j) l) (modulus P) :=
  (matrix_word_digit matrixBody _ _ _ _ i j l hq hd hm hi hj hl).eqTrans
    (congrAp2 remF (entry_congr (matrix_body_at P C H i j) (.eqRefl l)) (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthGeneratedMatrix
