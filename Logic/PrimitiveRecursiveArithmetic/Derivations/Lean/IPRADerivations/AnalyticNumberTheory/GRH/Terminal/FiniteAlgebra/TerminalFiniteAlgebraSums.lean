import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraEmbedding

/-!
# Finite weighted sums in the common algebra

Sum scaled coordinate vectors in the same representation. The scalars
are Gaussian rationals. In particular the retained permutation signs may
be applied to the coded product vectors before adding the determinant terms.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraSums

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum subst_sum)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul subst_qmul)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexPhaseReading (read_qmul)
open StandardArithmetic (eval_eq_single holds_lt)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral read_sum read_eq_of_value_eq)
open TerminalFiniteAlgebraEmbedding (readBasisVector)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def weightedTerm (w t : PTm 2) (x j l : PTm k) : PTm k :=
  qmul (inst2 w j x) (entry (inst2 t j x) l)

ipra_subst weightedTerm [subst_qmul, subst_inst2, subst_entry]

private def coordinateBody (w t : PTm 2) : PTm 2 :=
  weightedTerm w t (fstT (var 1)) (var 0) (sndT (var 1))

/-- One output coefficient of the weighted sum of the vectors from body `t`
with the corresponding Gaussian rational weights from body `w`. -/
def weightedCoordinate (w t : PTm 2) (N x l : PTm k) : PTm k :=
  sum (coordinateBody w t) N (pairT x l)

ipra_subst weightedCoordinate [subst_sum, subst_pairT]

private def vectorBody (w t : PTm 2) : PTm 2 :=
  weightedCoordinate w t (fstT (var 1)) (sndT (var 1)) (var 0)

/-- Compute all coordinates of the finite weighted sum. -/
def weightedBasisSum (w t : PTm 2) (D N x : PTm k) : PTm k :=
  sequence (vectorBody w t) D (pairT N x)

theorem weighted_basis_sum_length (w t : PTm 2) (D N x : PTm k) :
    Γ ⊢[PRAAx] length (weightedBasisSum w t D N x) ≐ D :=
  sequence_length _ _ _

/-- Read a live coefficient of the actual coded weighted sum. -/
theorem weighted_basis_sum_at (w t : PTm 2) (D N x l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (weightedBasisSum w t D N x) l ≐ weightedCoordinate w t N x l := by
  refine (sequence_decode (vectorBody w t) hl).eqTrans ?_
  simp only [vectorBody, inst2, subst_weightedCoordinate, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (weightedCoordinate w t (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair N x, snd_pair N x, .eqRefl l]

private theorem coordinate_body_at (w t : PTm 2) (x j l : PTm k) :
    Γ ⊢[PRAAx] inst2 (coordinateBody w t) j (pairT x l) ≐ weightedTerm w t x j l := by
  simp only [coordinateBody, inst2, subst_weightedTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (weightedTerm w t (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair x l, .eqRefl j, snd_pair x l]

private theorem read_weighted_coordinate (w t : PTm 2) (N x l : PTm k) (e : Fin k → ℕ) :
    readGaussian (weightedCoordinate w t N x l) e =
      ∑ j ∈ Finset.range (termValue N e),
        readGaussian (inst2 w (num j) x) e * readGaussian (entry (inst2 t (num j) x) l) e := by
  unfold weightedCoordinate
  rw [read_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [readGaussian_congr e (coordinate_body_at w t x (num j) l), weightedTerm, read_qmul]

private theorem read_weighted_basis_sum_at (w t : PTm 2) (D N x : PTm k) (e : Fin k → ℕ)
    (l : Fin (termValue D e)) :
    readGaussian (entry (weightedBasisSum w t D N x) (num l.val)) e =
      readGaussian (weightedCoordinate w t N x (num l.val)) e := by
  have hl : naturalTerms.Holds (lt (num l.val) D) e :=
    (holds_lt _ _ e).mpr (by simpa only [eval_numeral] using l.isLt)
  exact read_eq_of_value_eq e (eval_eq_single e hl (weighted_basis_sum_at w t D N x (num l.val) Prf.hyp0))

/-- The literal weighted sum reads as the finite sum of the same embedded
vectors with the original weights. No algebra multiplication law is needed
for this linear operation. -/
theorem weighted_basis_sum_reads_sum {K : Type*} [CommRing K] (φ : ℂ →+* K)
    (w t : PTm 2) (D N x : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K) :
    readBasisVector φ (weightedBasisSum w t D N x) D e basis =
      ∑ j ∈ Finset.range (termValue N e),
        φ (readGaussian (inst2 w (num j) x) e) * readBasisVector φ (inst2 t (num j) x) D e basis := by
  unfold readBasisVector
  simp_rw [read_weighted_basis_sum_at, read_weighted_coordinate, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [_root_.mul_assoc]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraSums
