import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraEmbedding
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedTableReading
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Literal coordinates of a finite rational algebra

A specified rational basis gives exact rational coefficients for the field
elements, matrix entries and structure constants. The same finite codes
are read under every algebra embedding, using the images of that basis.
This applies to a chosen finite presentation of a CM field together with
the roots of unity used in the sample.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteRationalAlgebra

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder (code)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (ofGaussian)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open StandardGaussian (readGaussian readGaussian_congr readInteger readInteger_nat read_ofGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry basisProductVector readBasisVector basis_product_reads_mul)
open TerminalSignedTableReading (vectorCode vector_entry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k d : ℕ}

/-- Real-axis Gaussian code of an exact rational. -/
def rationalCode (q : ℚ) : PTm k :=
  ofGaussian (code ⟨num q.num.toNat, num (-q.num).toNat⟩ (ZT.ofNat zero)) (num q.den)

/-- The real-axis code reads the same exact rational. -/
theorem read_rational_code (q : ℚ) (e : Fin k → ℕ) : readGaussian (rationalCode q) e = (q : ℂ) := by
  have den : ([] : List (Fm PTm k)) ⊢[PRAAx] le one (num q.den) :=
    num_le (Nat.succ_le_iff.mpr q.den_pos)
  rw [rationalCode, read_ofGaussian _ _ _ e den, eval_numeral, readInteger_nat, StandardArithmetic.eval_zero, Nat.cast_zero, zero_div]
  have numerator : (q.num.toNat : ℤ) - ((-q.num).toNat : ℤ) = q.num := by omega
  apply Complex.ext
  · simp only [readInteger, eval_numeral, Complex.ratCast_re]
    have hr : (q.num.toNat : ℝ) - ((-q.num).toNat : ℝ) = (q.num : ℝ) := by exact_mod_cast numerator
    rw [hr, Rat.cast_def]
  · simp

variable {E : Type*} [CommRing E] [Algebra ℚ E]

/-- Encode one element's coordinates in the specified finite rational basis. -/
noncomputable def rationalBasisVector (B : Module.Basis (Fin d) ℚ E) (x : E) : PTm k :=
  vectorCode fun i => rationalCode (B.repr x i)

/-- Encode the coefficients of the actual basis products in the desired order. -/
noncomputable def rationalBasisTable (B : Module.Basis (Fin d) ℚ E) : PTm k :=
  vectorCode fun i => vectorCode fun j => rationalBasisVector B (B i * B j)

theorem rational_basis_vector_at (B : Module.Basis (Fin d) ℚ E) (x : E) (i : Fin d) :
    ([] : List (Fm PTm k)) ⊢[PRAAx] entry (rationalBasisVector B x) (num i.val) ≐
      rationalCode (B.repr x i) := vector_entry _ i

theorem rational_basis_table_at (B : Module.Basis (Fin d) ℚ E) (i j l : Fin d) :
    ([] : List (Fm PTm k)) ⊢[PRAAx]
      basisProductEntry (rationalBasisTable B) (num i.val) (num j.val) (num l.val) ≐
        rationalCode (B.repr (B i * B j) l) := by
  let Wi : Fin d → PTm k := fun j => rationalBasisVector B (B i * B j)
  let W : Fin d → PTm k := fun i => vectorCode (fun j => rationalBasisVector B (B i * B j))
  have hi : ([] : List (Fm PTm k)) ⊢[PRAAx] entry (vectorCode W) (num i.val) ≐ vectorCode Wi :=
    vector_entry W i
  have hj : ([] : List (Fm PTm k)) ⊢[PRAAx] entry (vectorCode Wi) (num j.val) ≐
      rationalBasisVector B (B i * B j) := vector_entry Wi j
  have hij := (entry_congr hi (.eqRefl (num j.val))).eqTrans hj
  change ([] : List (Fm PTm k)) ⊢[PRAAx]
    entry (entry (entry (vectorCode W) (num i.val)) (num j.val)) (num l.val) ≐
      rationalCode (B.repr (B i * B j) l)
  exact (entry_congr hij (.eqRefl (num l.val))).eqTrans (rational_basis_vector_at B (B i * B j) l)

variable {K : Type*} [Field K] [CharZero K]

/-- The basis images for any specified embedding, with the coded basis width. -/
noncomputable def rationalBasisImages (B : Module.Basis (Fin d) ℚ E) (σ : E →ₐ[ℚ] K) (e : Fin k → ℕ)
    (i : Fin (termValue (num d : PTm k) e)) : K :=
  σ (B (i.cast (eval_numeral _ _)))

private theorem repr_reads_sum (B : Module.Basis (Fin d) ℚ E) (σ : E →ₐ[ℚ] K) (x : E) :
    (∑ i : Fin d, (B.repr x i : K) * σ (B i)) = σ x := by
  have h := congrArg σ (B.sum_repr x)
  rw [map_sum] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  congr 1

/-- The very same rational vector gives the image of its source value under any
specified algebra embedding. -/
theorem read_rational_basis_vector (φ : ℂ →+* K) (B : Module.Basis (Fin d) ℚ E) (σ : E →ₐ[ℚ] K)
    (x : E) (e : Fin k → ℕ) :
    readBasisVector φ (rationalBasisVector B x) (num d) e (rationalBasisImages B σ e) = σ x := by
  unfold readBasisVector
  let iCast : Fin (termValue (num d : PTm k) e) ≃ Fin d := finCongr (eval_numeral _ _)
  rw [← iCast.symm.sum_comp, ← repr_reads_sum B σ x]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (iCast.symm i).val = i.val := rfl
  rw [hi, readGaussian_congr e (rational_basis_vector_at B x i), read_rational_code, map_ratCast]
  rfl

/-- The literal multiplication table satisfies its algebra law in every embedding
of the source algebra. The field multiplication is computed with finite rational
operations on one fixed representation. -/
theorem rational_basis_embedding_law (φ : ℂ →+* K) (B : Module.Basis (Fin d) ℚ E) (σ : E →ₐ[ℚ] K)
    (e : Fin k → ℕ) (i j : Fin (termValue (num d : PTm k) e)) :
    rationalBasisImages B σ e i * rationalBasisImages B σ e j =
      ∑ l : Fin (termValue (num d : PTm k) e),
        φ (readGaussian (basisProductEntry (rationalBasisTable B) (num i.val) (num j.val) (num l.val)) e) *
          rationalBasisImages B σ e l := by
  let I := i.cast (eval_numeral d e)
  let J := j.cast (eval_numeral d e)
  let iCast : Fin (termValue (num d : PTm k) e) ≃ Fin d := finCongr (eval_numeral _ _)
  rw [← iCast.symm.sum_comp]
  change σ (B I) * σ (B J) = _
  rw [← map_mul, ← repr_reads_sum B σ (B I * B J)]
  apply Finset.sum_congr rfl
  intro l _
  have hl : (iCast.symm l).val = l.val := rfl
  have hI : I.val = i.val := rfl
  have hJ : J.val = j.val := rfl
  rw [hl, ← hI, ← hJ, readGaussian_congr e (rational_basis_table_at B I J l), read_rational_code, map_ratCast]
  rfl

/-- Apply the common computed product to vectors of actual source elements. -/
theorem rational_basis_product_reads_mul (φ : ℂ →+* K) (B : Module.Basis (Fin d) ℚ E)
    (σ : E →ₐ[ℚ] K) (x y : E) (e : Fin k → ℕ) :
    readBasisVector φ (basisProductVector (rationalBasisTable B) (num d) (rationalBasisVector B x)
      (rationalBasisVector B y)) (num d) e (rationalBasisImages B σ e) = σ (x*y) := by
  rw [basis_product_reads_mul φ _ _ _ _ e _ (rational_basis_embedding_law φ B σ e),
    read_rational_basis_vector, read_rational_basis_vector, map_mul]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteRationalAlgebra
