import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSums

/-!
# The charged letter matrix cell at the original edge

The middle depth matrix is diagonal. Contract the two actual letter
schedules at each intermediate exponent and weight that product by the
literal prime raised to the designated depth.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLetterDepth

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector product_vector_reads_mul readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthResidueSums (weightedVector weightedCoordinate subst_weightedVector weighted_vector_at
  weighted_vector_reads_sum)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 240000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def depthData (P C p Z A B : PTm k) : PTm k :=
  pairT (pairT P C) (pairT (pairT p Z) (pairT A B))

ipra_subst depthData [subst_pairT]

private def depthWeight (p Z b : PTm k) : PTm k := pw p (entry Z b)

ipra_subst depthWeight [subst_entry]

private def letterProduct (P C A B b : PTm k) : PTm k :=
  productVector (modulus P) (productTable P C) (width P) (entry A b) (entry B b)

ipra_subst letterProduct [subst_productVector, subst_productTable, subst_entry, subst_fstT, subst_sndT]

private def weightBody : PTm 2 :=
  depthWeight (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))) (var 0)

private def productBody : PTm 2 :=
  letterProduct (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

private theorem weight_body_at (P C p Z A B b : PTm k) :
    Γ ⊢[PRAAx] inst2 weightBody b (depthData P C p Z A B) ≐ depthWeight p Z b := by
  simp only [weightBody, depthData, inst2, subst_depthWeight, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) (pairT P C) (pairT (pairT p Z) (pairT A B))
  have pz := (congrFst tail).eqTrans (fst_pair (pairT p Z) (pairT A B))
  ipra_congr (depthWeight (var 0) (var 1) (var 2) : PTm 3)
    with [(congrFst pz).eqTrans (fst_pair p Z), (congrSnd pz).eqTrans (snd_pair p Z), .eqRefl b]

private theorem product_body_at (P C p Z A B b : PTm k) :
    Γ ⊢[PRAAx] inst2 productBody b (depthData P C p Z A B) ≐ letterProduct P C A B b := by
  simp only [productBody, depthData, inst2, subst_letterProduct, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT (pairT p Z) (pairT A B))
  have tail := snd_pair (Γ := Γ) (pairT P C) (pairT (pairT p Z) (pairT A B))
  have ab := (congrSnd tail).eqTrans (snd_pair (pairT p Z) (pairT A B))
  ipra_congr (letterProduct (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      (congrFst ab).eqTrans (fst_pair A B), (congrSnd ab).eqTrans (snd_pair A B), .eqRefl b]

/-- Compute the literal left letter, depth diagonal, right letter
matrix cell from its two contracted schedules and its depth schedule. -/
def letterDepthCell (P C N p Z A B : PTm k) : PTm k :=
  weightedVector weightBody productBody (modulus P) (width P) N (depthData P C p Z A B)

ipra_subst letterDepthCell [subst_weightedVector, subst_depthData, subst_fstT, subst_sndT]

/-- Each live output coordinate is the exact modular weighted sum. -/
theorem letter_depth_cell_at (P C N p Z A B l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (letterDepthCell P C N p Z A B) l ≐ weightedCoordinate weightBody productBody
      (modulus P) N (depthData P C p Z A B) l :=
  weighted_vector_at _ _ _ _ _ _ _ hl

/-- Read the charged cell as the sum across the exact depth schedule.
The supplied left and right schedules retain the ordered matrix factors. -/
theorem letter_depth_cell_reads_sum {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C N p Z A B : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l) :
    readResidueVector φ (letterDepthCell P C N p Z A B) (width P) basis =
      ∑ b : Fin (termValue N e),
        φ (termValue p e)^termValue (entry Z (num b.val)) e *
          (readResidueVector φ (entry A (num b.val)) (width P) basis *
            readResidueVector φ (entry B (num b.val)) (width P) basis) := by
  unfold letterDepthCell
  rw [weighted_vector_reads_sum φ _ _ _ _ _ hq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro b _
  rw [StandardArithmetic.eval_eq e (weight_body_at P C p Z A B (num b.val)),
    depthWeight, StandardArithmetic.eval_pw, Nat.cast_pow, map_pow,
    read_residue_vector_of_value_eq φ (width P) basis
      (StandardArithmetic.eval_eq e (product_body_at P C p Z A B (num b.val)))]
  unfold letterProduct
  rw [product_vector_reads_mul φ _ _ _ _ hq basis hTable]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLetterDepth
