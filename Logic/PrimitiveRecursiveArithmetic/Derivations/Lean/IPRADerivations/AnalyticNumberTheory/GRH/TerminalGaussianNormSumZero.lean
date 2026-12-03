import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots

/-!
# Zero sums of squared Gaussian norms

Clear the vector entries at one positive common denominator before adding
their squared norms. The resulting numerator is an actual sum of naturals,
so a zero sum forces every selected coordinate to vanish.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGaussianNormSumZero

open_ipra exports
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq subst_normSq)
open GaussianRationalFiniteRoots (canonical_zero_of_represented_norm_zero)
open GaussianRationalHorner (canonical qzero positive_product scalar_congr scalar_add_same)
open GaussianRationalMetric (qnormSq subst_qnormSq qnormSq_represents)
open GaussianRationalNormalization (denominator subst_denominator denominator_positive clearPoint subst_clearPoint clearPoint_clearing)
open GaussianRationalNormSquareTransport (value actual_squared_norm)
open GaussianRationalFiniteSum (sum_congr_bounded)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RationalArithmetic (represents subst_represents)
open RationalGaussianEmbedding (embed subst_embed embed_from_representation)
open RationalGaussianRealPart (embed_sum embedBody)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def normBody : PTm 2 := qnormSq (entry (var 1) (var 0))
private def clearNormBody : PTm 2 := normSq (clearPoint (var 1) (var 0))

def normSum (U M : PTm n) : PTm n := RationalFiniteSum.sum normBody M U
private def clearNormSum (U M : PTm n) : PTm n := ap2 (sumF clearNormBody) M U

ipra_subst normSum [RationalFiniteSum.subst_sum]
ipra_subst clearNormSum [subst_ap2]

private theorem norm_body_at (U j : PTm n) : inst2 normBody j U = qnormSq (entry U j) := by
  simp only [normBody, inst2, subst_qnormSq, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem clear_norm_body_at (U j : PTm n) : inst2 clearNormBody j U = normSq (clearPoint U j) := by
  simp only [clearNormBody, inst2, subst_normSq, subst_clearPoint, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private def normSumLaw (U M : PTm n) : Fm PTm n := le M (length U) ⟶
  represents (normSum U M) (ZT.ofNat (clearNormSum U M)) (denominator U * denominator U)

ipra_subst normSumLaw [subst_represents, subst_normSum, subst_clearNormSum, ZT.ofNat, ZT.subst,
  subst_denominator, subst_length, PTm.subst_zero]

private theorem norm_sum_represents (U M : PTm n) (len : Γ ⊢[PRAAx] le M (length U)) :
    Γ ⊢[PRAAx] represents (normSum U M) (ZT.ofNat (clearNormSum U M)) (denominator U * denominator U) := by
  have all : Γ ⊢[PRAAx] .all (normSumLaw (Syn.shift U) (var 0)) := by
    ipra_qfind (by unfold normSumLaw represents ZT.eq le; exact ⟨trivial, trivial⟩) [subst_normSumLaw]
    · refine .impI ?_
      have r := (RationalFiniteSum.sum_zero (Γ := Γ) normBody U).eqTrans RationalGaussianRealPart.scalar_zero_integer.eqSymm
      have z := sum_zero (Γ := Γ) clearNormBody U
      exact (scalar_congr r.eqSymm (ZT.derive (by
        simp only [clearNormSum, ZT.toZ_ofNat]
        exact (natEq z).symm)) (.eqRefl _)
        (RationalGaussianEmbedding.scalar_zero_represents _)).wk
    · refine .impI ?_
      let U' := Syn.shift U
      let j : PTm (n+1) := var 0
      let Δ := le (succ j) (length U') :: normSumLaw U' j :: Γ.map Fm.shift
      have live : Δ ⊢[PRAAx] lt j (length U') := Prf.hyp0
      have prior := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] normSumLaw U' j) (le_of_lt live)
      have entryRep : Δ ⊢[PRAAx] GaussianRationalHorner.represents (entry U' j) (clearPoint U' j) (denominator U') :=
        clearPoint_clearing U' j (entry U' j) live (.eqRefl _)
      have termRep := qnormSq_represents (entry U' j) (clearPoint U' j) (denominator U') (denominator_positive U') entryRep
      have rs := RationalFiniteSum.sum_succ (Γ := Δ) normBody j U'
      unfold RationalFiniteSum.term at rs
      rw [norm_body_at] at rs
      have hE := positive_product _ _ (denominator_positive (Γ := Δ) U') (denominator_positive U')
      have add := scalar_add_same _ _ _ _ _ hE prior termRep
      have ns := sum_succ (Γ := Δ) clearNormBody j U'
      change Δ ⊢[PRAAx] clearNormSum U' (succ j) ≐ clearNormSum U' j + inst2 clearNormBody j U' at ns
      rw [clear_norm_body_at] at ns
      have ne : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat (clearNormSum U' j) + ZT.ofNat (normSq (clearPoint U' j)))
          (ZT.ofNat (clearNormSum U' (succ j))) := by
        apply ZT.derive
        simpa only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_add, map_add] using (natEq ns).symm
      exact scalar_congr rs.eqSymm ne (.eqRefl _) add
  have h : Γ ⊢[PRAAx] normSumLaw U M := by
    simpa only [subst_normSumLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE M
  exact .impE h len

private def squareBody : PTm 2 := value (entry (var 1) (var 0))

/-- The finite sum of the actual Gaussian values `u_j * conjugate u_j`. -/
def squaredNormSum (U M : PTm n) : PTm n := GaussianRationalFiniteSum.sum squareBody M U

ipra_subst squaredNormSum [GaussianRationalFiniteSum.subst_sum]

/-- Read the exact summand in the coded squared norm of the vector. -/
theorem squared_norm_body_at (U j : PTm n) : inst2 squareBody j U = value (entry U j) := by
  simp only [squareBody, inst2, GaussianRationalNormSquareTransport.subst_value, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem embed_norm_sum (U M : PTm n) : Γ ⊢[PRAAx] embed (normSum U M) ≐ squaredNormSum U M := by
  refine (embed_sum normBody M U).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  simp only [embedBody, inst2, subst_embed]
  have term := norm_body_at (Syn.shift U) (var 0)
  have square := squared_norm_body_at (Syn.shift U) (var 0)
  unfold inst2 at term square
  rw [term, square]
  exact (actual_squared_norm (Γ := Δ) (entry (Syn.shift U) (var 0))).eqSymm

private theorem clear_norm_sum_zero (U M : PTm n) (len : Γ ⊢[PRAAx] le M (length U))
    (h : Γ ⊢[PRAAx] squaredNormSum U M ≐ qzero) : Γ ⊢[PRAAx] clearNormSum U M ≐ zero := by
  let E := denominator U * denominator U
  let N := clearNormSum U M
  let Z := RationalGaussianEmbedding.scalarZero (n := n)
  have hRep := (embed_from_representation (normSum U M) (ZT.ofNat N) E (norm_sum_represents U M len)).andE₁
  have eq := (embed_norm_sum U M).eqTrans h
  have rz := (congrFst eq).eqTrans RationalGaussianRealPart.real_zero
  have native : Γ ⊢[PRAAx] ZT.eq (ComplexLogarithmRemainder.re (RationalGaussianEmbedding.native (ZT.ofNat N)))
      (ZT.ofNat N) := by
    apply ZT.derive
    simp only [RationalGaussianEmbedding.native, ComplexLogarithmRemainder.eval_re_code]
  have zeroRep : Γ ⊢[PRAAx] represents Z (ZT.ofNat N) E := scalar_congr rz native (.eqRefl E) hRep
  have ref := RationalGaussianEmbedding.scalar_zero_represents (Γ := Γ) E
  let Dz := RationalSupMetric.denominatorOf Z
  have out : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat N) (ZT.ofNat zero) := by
    apply RationalNormalForm.positive_integer_cancel Dz _ _ (RationalArgmin.denominator_positive Z)
    ipra_lc [represents] ZT.toZ_eq zeroRep - ZT.toZ_eq ref
  apply deriveNat
  simpa only [ZT.toZ_ofNat] using ZT.toZ_eq out

/-- A zero Hermitian square sum forces every live canonical entry to be zero. -/
theorem entry_zero_of_squared_norm_sum_zero (U M j : PTm n)
    (len : Γ ⊢[PRAAx] le M (length U)) (hj : Γ ⊢[PRAAx] lt j M)
    (canon : Γ ⊢[PRAAx] canonical (entry U j)) (zero : Γ ⊢[PRAAx] squaredNormSum U M ≐ qzero) :
    Γ ⊢[PRAAx] entry U j ≐ qzero := by
  have total := clear_norm_sum_zero U M len zero
  have cap := term_le_sum clearNormBody (x := U) hj
  change Γ ⊢[PRAAx] le (inst2 clearNormBody j U) (clearNormSum U M) at cap
  rw [clear_norm_body_at] at cap
  have atZero := le_antisymm (le_congr (.eqRefl _) total cap) (zero_le _)
  have represented : Γ ⊢[PRAAx] GaussianRationalHorner.represents (entry U j) (clearPoint U j) (denominator U) :=
    clearPoint_clearing U j (entry U j) (lt_of_lt_of_le hj len) (.eqRefl _)
  exact canonical_zero_of_represented_norm_zero _ _ _ canon (denominator_positive U) represented atZero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGaussianNormSumZero
