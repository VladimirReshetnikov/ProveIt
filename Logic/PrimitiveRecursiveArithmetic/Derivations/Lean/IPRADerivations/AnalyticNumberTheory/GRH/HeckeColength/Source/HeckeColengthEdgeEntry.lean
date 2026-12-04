import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSums

/-!
# The actual origin-filtered edge contraction in residue coordinates

For one specified row and column, each edge contributes its own transition
coefficient times its own letter/depth coefficient when its marked origin
equals the requested class. Retain the three schedules as separate inputs.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgeEntry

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

private def edgeData (P C O y S L : PTm k) : PTm k :=
  pairT (pairT P C) (pairT (pairT O y) (pairT S L))

ipra_subst edgeData [subst_pairT]

private def originBit (O y b : PTm k) : PTm k := eqb (entry O b) y

ipra_subst originBit [subst_entry]

private def edgeProduct (P C S L b : PTm k) : PTm k :=
  productVector (modulus P) (productTable P C) (width P) (entry S b) (entry L b)

ipra_subst edgeProduct [subst_productVector, subst_productTable, subst_entry, subst_fstT, subst_sndT]

private def originBody : PTm 2 :=
  originBit (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))) (var 0)

private def productBody : PTm 2 :=
  edgeProduct (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

private theorem origin_body_at (P C O y S L b : PTm k) :
    Γ ⊢[PRAAx] inst2 originBody b (edgeData P C O y S L) ≐ originBit O y b := by
  simp only [originBody, edgeData, inst2, subst_originBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) (pairT P C) (pairT (pairT O y) (pairT S L))
  have oy := (congrFst tail).eqTrans (fst_pair (pairT O y) (pairT S L))
  ipra_congr (originBit (var 0) (var 1) (var 2) : PTm 3)
    with [(congrFst oy).eqTrans (fst_pair O y), (congrSnd oy).eqTrans (snd_pair O y), .eqRefl b]

private theorem product_body_at (P C O y S L b : PTm k) :
    Γ ⊢[PRAAx] inst2 productBody b (edgeData P C O y S L) ≐ edgeProduct P C S L b := by
  simp only [productBody, edgeData, inst2, subst_edgeProduct, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT (pairT O y) (pairT S L))
  have tail := snd_pair (Γ := Γ) (pairT P C) (pairT (pairT O y) (pairT S L))
  have sl := (congrSnd tail).eqTrans (snd_pair (pairT O y) (pairT S L))
  ipra_congr (edgeProduct (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      (congrFst sl).eqTrans (fst_pair S L), (congrSnd sl).eqTrans (snd_pair S L), .eqRefl b]

/-- Compute a matrix entry from its literal per-edge origins,
transition vectors, and letter/depth coefficient vectors. -/
def edgeEntry (P C N O y S L : PTm k) : PTm k :=
  weightedVector originBody productBody (modulus P) (width P) N (edgeData P C O y S L)

ipra_subst edgeEntry [subst_weightedVector, subst_edgeData, subst_fstT, subst_sndT]

/-- Each live output coordinate is the exact modular weighted sum. -/
theorem edge_entry_at (P C N O y S L l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (edgeEntry P C N O y S L) l ≐ weightedCoordinate originBody productBody
      (modulus P) N (edgeData P C O y S L) l :=
  weighted_vector_at _ _ _ _ _ _ _ hl

/-- The edge contraction reads the explicit origin check and the
product of the original two coefficients for each edge. -/
theorem edge_entry_reads_sum {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C N O y S L : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l) :
    readResidueVector φ (edgeEntry P C N O y S L) (width P) basis =
      ∑ b : Fin (termValue N e),
        if termValue (entry O (num b.val)) e = termValue y e then
          readResidueVector φ (entry S (num b.val)) (width P) basis *
            readResidueVector φ (entry L (num b.val)) (width P) basis
        else 0 := by
  unfold edgeEntry
  rw [weighted_vector_reads_sum φ _ _ _ _ _ hq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro b _
  rw [StandardArithmetic.eval_eq e (origin_body_at P C O y S L (num b.val)), originBit,
    StandardEuclideanReading.eval_eqb, read_residue_vector_of_value_eq φ (width P) basis
      (StandardArithmetic.eval_eq e (product_body_at P C O y S L (num b.val)))]
  unfold edgeProduct
  rw [product_vector_reads_mul φ _ _ _ _ hq basis hTable]
  split_ifs <;> simp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgeEntry
