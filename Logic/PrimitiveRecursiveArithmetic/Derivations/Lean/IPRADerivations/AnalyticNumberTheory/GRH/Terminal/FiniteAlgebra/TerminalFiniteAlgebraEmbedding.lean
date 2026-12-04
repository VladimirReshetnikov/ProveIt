import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-!
# Literal finite algebra multiplication and embedding readback

Store the coefficients of each product of two basis vectors in a finite
multiplication table. Product coordinates are computed by two finite Gaussian
rational sums. A finite basis of images for a chosen embedding interprets the
output as multiplication whenever its basis-product identities hold.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraEmbedding

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul subst_qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalFubini (rowFirst row_sum_at row_entry)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexPhaseReading (read_qmul)
open StandardArithmetic (holds_lt eval_eq_single)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral read_sum read_eq_of_value_eq)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The coefficient of the `l`th basis vector in the product of the `i`th and `j`th ones. -/
def basisProductEntry (T i j l : PTm n) : PTm n := entry (entry (entry T i) j) l

ipra_subst basisProductEntry [subst_entry]

private def multiplicationTerm (T A B i j l : PTm n) : PTm n :=
  qmul (qmul (entry A i) (entry B j)) (basisProductEntry T i j l)

ipra_subst multiplicationTerm [subst_qmul, subst_entry, subst_basisProductEntry]

private def productData (T A B l : PTm n) : PTm n := pairT T (pairT A (pairT B l))

ipra_subst productData [subst_pairT]

private def productBody : PTm 3 := multiplicationTerm (fstT (var 2)) (fstT (sndT (var 2)))
  (fstT (sndT (sndT (var 2)))) (var 0) (var 1) (sndT (sndT (sndT (var 2))))

/-- One exact product coordinate of the given finite coefficient vectors. -/
def basisProductCoordinate (T D A B l : PTm n) : PTm n := rowFirst productBody D D (productData T A B l)

ipra_subst basisProductCoordinate [subst_productData]

private def productVectorData (T D A B : PTm n) : PTm n := pairT T (pairT D (pairT A B))

ipra_subst productVectorData [subst_pairT]

private def productVectorBody : PTm 2 := basisProductCoordinate (fstT (var 1)) (fstT (sndT (var 1)))
  (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

/-- Apply the finite multiplication table to two coded coefficient vectors of width `D`. -/
def basisProductVector (T D A B : PTm n) : PTm n := sequence productVectorBody D (productVectorData T D A B)

ipra_subst basisProductVector [subst_sequence, subst_productVectorData]

/-- The output has precisely the given finite algebra width. -/
theorem basis_product_vector_length (T D A B : PTm n) : Γ ⊢[PRAAx] length (basisProductVector T D A B) ≐ D :=
  sequence_length _ _ _

/-- Read the exact finite convolution in each live output slot. -/
theorem basis_product_vector_at (T D A B l : PTm n) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (basisProductVector T D A B) l ≐ basisProductCoordinate T D A B l := by
  refine (sequence_decode productVectorBody hl).eqTrans ?_
  simp only [productVectorBody, productVectorData, inst2, subst_basisProductCoordinate,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) T (pairT D (pairT A B))
  have ab := (congrSnd tail).eqTrans (snd_pair D (pairT A B))
  ipra_congr (basisProductCoordinate (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair T (pairT D (pairT A B)), (congrFst tail).eqTrans (fst_pair D (pairT A B)),
      (congrFst ab).eqTrans (fst_pair A B), (congrSnd ab).eqTrans (snd_pair A B), .eqRefl l]

private theorem product_body_at (T A B i j l : PTm n) :
    Γ ⊢[PRAAx] inst3 productBody i j (productData T A B l) ≐ multiplicationTerm T A B i j l := by
  simp only [productBody, productData, inst3, subst_multiplicationTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) T (pairT A (pairT B l))
  have bl := (congrSnd tail).eqTrans (snd_pair A (pairT B l))
  ipra_congr (multiplicationTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair T (pairT A (pairT B l)), (congrFst tail).eqTrans (fst_pair A (pairT B l)),
      (congrFst bl).eqTrans (fst_pair B l), .eqRefl i, .eqRefl j, (congrSnd bl).eqTrans (snd_pair B l)]

/-- Read one coordinate as the double sum in the specified multiplication table. -/
theorem read_basis_product_coordinate (T D A B l : PTm n) (e : Fin n → ℕ) :
    readGaussian (basisProductCoordinate T D A B l) e =
      ∑ i : Fin (termValue D e), ∑ j : Fin (termValue D e),
        readGaussian (entry A (num i.val)) e * readGaussian (entry B (num j.val)) e *
          readGaussian (basisProductEntry T (num i.val) (num j.val) l) e := by
  unfold basisProductCoordinate rowFirst
  rw [read_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readGaussian_congr e (row_sum_at productBody (num i.val) D (productData T A B l))]
  unfold LeanProofs.IPRA.Analysis.GaussianRationalFubini.row
  rw [read_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [readGaussian_congr e (row_entry productBody (num i.val) (num j.val) (productData T A B l)),
    readGaussian_congr e (product_body_at T A B (num i.val) (num j.val) l)]
  simp only [multiplicationTerm, read_qmul]

/-- Interpret a coded vector in a specified finite list of embedded basis elements. -/
noncomputable def readBasisVector {K : Type*} [CommRing K] (φ : ℂ →+* K) (A D : PTm n) (e : Fin n → ℕ)
    (basis : Fin (termValue D e) → K) : K :=
  ∑ l : Fin (termValue D e), φ (readGaussian (entry A (num l.val)) e) * basis l

private theorem product_contraction {K : Type*} [CommRing K] {d : ℕ}
    (u v basis : Fin d → K) (T : Fin d → Fin d → Fin d → K)
    (h : ∀ i j, basis i * basis j = ∑ l, T i j l * basis l) :
    (∑ l, (∑ i, ∑ j, u i * v j * T i j l) * basis l) =
      (∑ i, u i * basis i) * ∑ j, v j * basis j := by
  calc
    _ = ∑ l, ∑ i, ∑ j, (u i * v j * T i j l) * basis l := by simp only [Finset.sum_mul]
    _ = ∑ i, ∑ l, ∑ j, (u i * v j * T i j l) * basis l := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, (u i * v j * T i j l) * basis l := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, (u i * basis i) * (v j * basis j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ l, (u i * v j) * (T i j l * basis l) := by
          apply Finset.sum_congr rfl
          intro l _
          ring
        _ = (u i * v j) * ∑ l, T i j l * basis l := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [← h i j]; ring
    _ = _ := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]

/-- For any embedding with the given finite basis multiplication law, the literal product code
reads the product of the same embedded inputs. -/
theorem basis_product_reads_mul {K : Type*} [CommRing K] (φ : ℂ →+* K)
    (T D A B : PTm n) (e : Fin n → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      φ (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l) :
    readBasisVector φ (basisProductVector T D A B) D e basis =
      readBasisVector φ A D e basis * readBasisVector φ B D e basis := by
  unfold readBasisVector
  refine Eq.trans ?_ (product_contraction _ _ basis _ h)
  apply Finset.sum_congr rfl
  intro l _
  have hl : naturalTerms.Holds (lt (num l.val) D) e :=
    (holds_lt _ _ e).mpr (by simpa only [eval_numeral] using l.isLt)
  rw [read_eq_of_value_eq e (eval_eq_single e hl (basis_product_vector_at T D A B (num l.val) Prf.hyp0)),
    read_basis_product_coordinate]
  simp only [map_sum, map_mul]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraEmbedding
