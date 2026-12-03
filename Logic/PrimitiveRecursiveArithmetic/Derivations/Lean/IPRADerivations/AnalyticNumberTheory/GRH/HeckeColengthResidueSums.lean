import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueAlgebra

/-!
# Weighted vector sums at Hecke residue precision

Add vectors over the same finite scalar ring. The weights used for the
determinant are the natural residues of the retained permutation signs.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_eq_single eval_sumF eval_inst2 eval_mul eval_rem holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthResidueAlgebra (readResidueVector)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 230000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def weightedTerm (w t : PTm 2) (x j l : PTm k) : PTm k :=
  inst2 w j x * entry (inst2 t j x) l

ipra_subst weightedTerm [subst_inst2, subst_entry]

private def coordinateBody (w t : PTm 2) : PTm 2 :=
  weightedTerm w t (fstT (var 1)) (var 0) (sndT (var 1))

/-- One coordinate of the weighted sum, reduced at the same modulus. -/
def weightedCoordinate (w t : PTm 2) (q N x l : PTm k) : PTm k :=
  rem (ap2 (sumF (coordinateBody w t)) N (pairT x l)) q

ipra_subst weightedCoordinate [rem, subst_ap2, subst_pairT]

private def vectorBody (w t : PTm 2) : PTm 2 :=
  weightedCoordinate w t (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Compute every coordinate of the same weighted sum. -/
def weightedVector (w t : PTm 2) (q D N x : PTm k) : PTm k :=
  sequence (vectorBody w t) D (pairT q (pairT N x))

ipra_subst weightedVector [subst_sequence, subst_pairT]

theorem weighted_vector_length (w t : PTm 2) (q D N x : PTm k) :
    Γ ⊢[PRAAx] length (weightedVector w t q D N x) ≐ D :=
  sequence_length _ _ _

theorem weighted_vector_at (w t : PTm 2) (q D N x l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (weightedVector w t q D N x) l ≐ weightedCoordinate w t q N x l := by
  refine (sequence_decode (vectorBody w t) hl).eqTrans ?_
  simp only [vectorBody, inst2, subst_weightedCoordinate, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := snd_pair (Γ := Γ) q (pairT N x)
  ipra_congr (weightedCoordinate w t (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair q (pairT N x), (congrFst h).eqTrans (fst_pair N x),
      (congrSnd h).eqTrans (snd_pair N x), .eqRefl l]

private theorem coordinate_body_at (w t : PTm 2) (x j l : PTm k) :
    Γ ⊢[PRAAx] inst2 (coordinateBody w t) j (pairT x l) ≐ weightedTerm w t x j l := by
  simp only [coordinateBody, inst2, subst_weightedTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (weightedTerm w t (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair x l, .eqRefl j, snd_pair x l]

private theorem read_weighted_coordinate (w t : PTm 2) (q N x l : PTm k)
    (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    (termValue (weightedCoordinate w t q N x l) e : ZMod (termValue q e)) =
      ∑ j ∈ Finset.range (termValue N e), (termValue (inst2 w (num j) x) e : ZMod (termValue q e)) *
        (termValue (entry (inst2 t (num j) x) l) e : ZMod (termValue q e)) := by
  unfold weightedCoordinate
  rw [eval_rem _ _ e hq, ZMod.natCast_mod, eval_sumF, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs => rw [← eval_numeral j e, ← eval_inst2,
    StandardArithmetic.eval_eq e (coordinate_body_at w t x (num j) l)]
  rw [weightedTerm, eval_mul, Nat.cast_mul]

private theorem read_weighted_vector_at (w t : PTm 2) (q D N x : PTm k) (e : Fin k → ℕ)
    (l : Fin (termValue D e)) :
    termValue (entry (weightedVector w t q D N x) (num l.val)) e =
      termValue (weightedCoordinate w t q N x (num l.val)) e := by
  have hl : naturalTerms.Holds (lt (num l.val) D) e :=
    (holds_lt _ _ e).mpr (by simpa only [eval_numeral] using l.isLt)
  exact eval_eq_single e hl (weighted_vector_at w t q D N x (num l.val) Prf.hyp0)

/-- The literal coordinate program reads as the weighted sum in the
same target ring. -/
theorem weighted_vector_reads_sum {K : Type*} [CommRing K] {q : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue q e) →+* K) (w t : PTm 2) (D N x : PTm k)
    (hq : 0 < termValue q e) (basis : Fin (termValue D e) → K) :
    readResidueVector φ (weightedVector w t q D N x) D basis =
      ∑ j ∈ Finset.range (termValue N e),
        φ (termValue (inst2 w (num j) x) e) * readResidueVector φ (inst2 t (num j) x) D basis := by
  unfold readResidueVector
  simp_rw [read_weighted_vector_at, read_weighted_coordinate _ _ _ _ _ _ e hq, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [_root_.mul_assoc]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums
