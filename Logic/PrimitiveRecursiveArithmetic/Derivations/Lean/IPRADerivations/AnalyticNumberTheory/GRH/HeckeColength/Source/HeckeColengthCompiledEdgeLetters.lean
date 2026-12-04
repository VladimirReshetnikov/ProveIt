import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthCompiledLetter
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthComputedEdge

/-!
# Generate the literal left and right letter slices of an edge entry

The left letter slice fixes the exponent at the selected column.
The right letter slice fixes the exponent at the selected row.
The contraction coordinate ranges over the same retained words in
both slices and in the actual computed depth sequence.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCompiledEdgeLetters

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthCompiledLetter (compiledLetterEntry subst_compiledLetterEntry)
open HeckeColengthComputedEdge (computedEdgeEntry subst_computedEdgeEntry)
open HeckeColengthExponentWords (exponentCount exponentWords retainedDepths subst_exponentCount subst_exponentWords subst_retainedDepths)

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def sliceData (P C Q M fixed : PTm k) : PTm k :=
  pairT (pairT P C) (pairT Q (pairT M fixed))

ipra_subst sliceData [subst_pairT]

private def sliceTerm (left : Bool) (P C Q M fixed edge t : PTm k) : PTm k :=
  match left with
  | true => compiledLetterEntry P C Q (entry M edge) fixed (entry (exponentWords Q) t)
  | false => compiledLetterEntry P C Q (entry M edge) (entry (exponentWords Q) t) fixed

@[simp] private theorem subst_sliceTerm {m : ℕ} (σ : Fin k → PTm m) (left : Bool)
    (P C Q M fixed edge t : PTm k) :
    subst σ (sliceTerm left P C Q M fixed edge t) =
      sliceTerm left (subst σ P) (subst σ C) (subst σ Q) (subst σ M)
        (subst σ fixed) (subst σ edge) (subst σ t) := by
  cases left <;> simp only [sliceTerm, subst_compiledLetterEntry, subst_entry, subst_exponentWords]

private def sliceBody (left : Bool) : PTm 3 :=
  sliceTerm left (fstT (fstT (var 2))) (sndT (fstT (var 2))) (fstT (sndT (var 2)))
    (fstT (sndT (sndT (var 2)))) (sndT (sndT (sndT (var 2)))) (var 0) (var 1)

private def slices (left : Bool) (P C Q E M fixed : PTm k) : PTm k :=
  table (sliceBody left) E (exponentCount Q) (sliceData P C Q M fixed)

ipra_subst slices [subst_table, subst_exponentCount, subst_sliceData]

private theorem slice_at (left : Bool) (P C Q E M fixed edge t : PTm k)
    (he : Γ ⊢[PRAAx] lt edge E) (ht : Γ ⊢[PRAAx] lt t (exponentCount Q)) :
    Γ ⊢[PRAAx] cell (slices left P C Q E M fixed) edge t ≐
      sliceTerm left P C Q M fixed edge t := by
  refine (table_lookup (sliceBody left) _ _ _ edge t he ht).eqTrans ?_
  simp only [sliceBody, sliceData, subst_sliceTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT Q (pairT M fixed))
  have tail := snd_pair (Γ := Γ) (pairT P C) (pairT Q (pairT M fixed))
  have mf := (congrSnd tail).eqTrans (snd_pair Q (pairT M fixed))
  ipra_congr (sliceTerm left (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      (congrFst tail).eqTrans (fst_pair Q (pairT M fixed)), (congrFst mf).eqTrans (fst_pair M fixed),
      (congrSnd mf).eqTrans (snd_pair M fixed), .eqRefl edge, .eqRefl t]

/-- The actual left slice of each edge has a fixed row exponent. -/
def leftLetterSlices (P C Q E M fixed : PTm k) : PTm k := slices true P C Q E M fixed

/-- The actual right slice of each edge has a fixed column exponent. -/
def rightLetterSlices (P C Q E M fixed : PTm k) : PTm k := slices false P C Q E M fixed

ipra_subst leftLetterSlices [subst_slices]
ipra_subst rightLetterSlices [subst_slices]

theorem left_letter_slice_at (P C Q E M fixed edge t : PTm k)
    (he : Γ ⊢[PRAAx] lt edge E) (ht : Γ ⊢[PRAAx] lt t (exponentCount Q)) :
    Γ ⊢[PRAAx] cell (leftLetterSlices P C Q E M fixed) edge t ≐
      compiledLetterEntry P C Q (entry M edge) fixed (entry (exponentWords Q) t) :=
  slice_at true P C Q E M fixed edge t he ht

theorem right_letter_slice_at (P C Q E M fixed edge t : PTm k)
    (he : Γ ⊢[PRAAx] lt edge E) (ht : Γ ⊢[PRAAx] lt t (exponentCount Q)) :
    Γ ⊢[PRAAx] cell (rightLetterSlices P C Q E M fixed) edge t ≐
      compiledLetterEntry P C Q (entry M edge) (entry (exponentWords Q) t) fixed :=
  slice_at false P C Q E M fixed edge t he ht

/-- Generate the source cell from its raw per-edge left and right
letter matrices, its transition vectors, and the selected source
row and column exponents. -/
def edgeEntryFromRawLetters (P C Q E O y S prime cut initial ML MR rowExp colExp : PTm k) : PTm k :=
  computedEdgeEntry P C E O y S (exponentCount Q) prime (retainedDepths Q cut initial)
    (leftLetterSlices P C Q E ML (entry (exponentWords Q) colExp))
    (rightLetterSlices P C Q E MR (entry (exponentWords Q) rowExp))

ipra_subst edgeEntryFromRawLetters [subst_computedEdgeEntry, subst_retainedDepths, subst_exponentCount,
  subst_leftLetterSlices, subst_rightLetterSlices, subst_exponentWords, subst_entry]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCompiledEdgeLetters
