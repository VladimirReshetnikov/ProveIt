import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMinorBlock
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMinorSign
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWeightedProduct

/-!
# Expand the original residue determinant through a cleared column

Keep the last row fixed. The only surviving signed block is precisely
the genuine ordered smaller determinant multiplied by the pivot cell
and the ordinary cofactor sign.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueLaplace

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowProduct (minorTable subst_minorTable)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count parity)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueDeterminant
  (residueDeterminant productTerm termsData subst_termsData signBody productBody sign_body_at product_body_at)
open HeckeColengthResidueMinorBlock
  (clearedBeforeLastRow residue_determinant_one_minor_block_at residue_last_row_block_scale_sum_at)
open HeckeColengthResidueMinorSign
  (residueSignBit subst_residueSignBit monic_residue_minor_signed_term)
open HeckeColengthMonicWeightedProduct (monic_raw_product_weighted)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector)

set_option autoImplicit false
set_option maxHeartbeats 660000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def pivotData (q T D K x : PTm k) : PTm k := pairVector 4 ![q,T,D,K,x]
private def field (x : PTm k) (i : Fin 5) : PTm k := pairVectorField 4 x i

ipra_subst pivotData [pairVector, subst_pairT]

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 5) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 4 x i

private theorem field_at (q T D K x : PTm k) (i : Fin 5) :
    Γ ⊢[PRAAx] field (pivotData q T D K x) i ≐ ![q,T,D,K,x] i :=
  pairVectorField_eq 4 ![q,T,D,K,x] (.eqRefl _) i

private def pivotWeight : PTm 2 := inst2 signBody (var 0) (field (var 1) 4)

private def pivotProduct : PTm 2 :=
  productVector (field (var 1) 0) (field (var 1) 1) (field (var 1) 2) (field (var 1) 3)
    (inst2 productBody (var 0) (field (var 1) 4))

private theorem pivot_weight_at (q T D K x s : PTm k) :
    Γ ⊢[PRAAx] inst2 pivotWeight s (pivotData q T D K x) ≐ inst2 signBody s x := by
  change Γ ⊢[PRAAx] Syn.subst ![s, pivotData q T D K x] (inst2 signBody (var 0) (field (var 1) 4)) ≐ _
  simp only [subst_inst2, subst_field, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 signBody (.eqRefl s) (field_at q T D K x 4)

private theorem pivot_product_at (q T D K x s : PTm k) :
    Γ ⊢[PRAAx] inst2 pivotProduct s (pivotData q T D K x) ≐ productVector q T D K (inst2 productBody s x) := by
  change Γ ⊢[PRAAx] Syn.subst ![s, pivotData q T D K x]
    (productVector (field (var 1) 0) (field (var 1) 1) (field (var 1) 2) (field (var 1) 3)
      (inst2 productBody (var 0) (field (var 1) 4))) ≐ _
  simp only [subst_productVector, subst_inst2, subst_field, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (inst2 productBody (var 4) (var 5)) : PTm 6)
    with [field_at q T D K x 0, field_at q T D K x 1, field_at q T D K x 2, field_at q T D K x 3,
      .eqRefl s, field_at q T D K x 4]

private theorem monic_minor_weighted_product (q D F S U A K m : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    let x := termsData q₀ T D₀ U A m
    Γ ⊢[PRAAx] productVector q₀ T D₀ K (residueDeterminant q₀ T D₀ U A m) ≐
      weightedVector pivotWeight pivotProduct q₀ D₀ (count m) (pivotData q₀ T D₀ K x) := by
  intro C P q₀ T D₀ x
  refine monic_raw_product_weighted signBody productBody pivotWeight pivotProduct q D F S K (count m) x
    (pivotData q₀ T D₀ K x) hq hD (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  have weight := pivot_weight_at (Γ := Δ) (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) (Syn.shift K) (Syn.shift x) (var 0)
  have product := pivot_product_at (Γ := Δ) (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) (Syn.shift K) (Syn.shift x) (var 0)
  simpa only [Δ, q₀, T, D₀, P, C, Syn.shift, subst_pivotData] using Prf.andI weight.eqSymm product.eqSymm

/-- When the selected column is zero above the last row, the original
monic determinant coordinate is the signed pivot times the determinant
of the actual ordered smaller residue table. -/
theorem monic_residue_one_column_laplace (q D F S U A m c l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] clearedBeforeLastRow A m c D₀) →
    (Γ ⊢[PRAAx] entry (residueDeterminant q₀ T D₀ U A (succ m)) l ≐
      rem (residueSignBit q₀ (par (m+c)) *
        entry (productVector q₀ T D₀ (cell A m c) (residueDeterminant q₀ T D₀ U (minorTable A m c) m)) l) q₀) := by
  intro C P q₀ T D₀ hl cleared
  let M := minorTable A m c
  let K := cell A m c
  let a := residueSignBit q₀ (par (m+c))
  let x := termsData q₀ T D₀ U M m
  let y := pivotData q₀ T D₀ K x
  let f := coordinateBody pivotWeight pivotProduct
  have positive : Γ ⊢[PRAAx] le one q₀ := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have weighted := monic_minor_weighted_product q D F S U M K m (le_trans le_one_two hq) hD
  have value := (weighted_vector_at pivotWeight pivotProduct q₀ D₀ (count m) y l hl).eqSymm.eqTrans
    (entry_congr weighted.eqSymm (.eqRefl l))
  refine (residue_determinant_one_minor_block_at q₀ T D₀ U A m c l hc hl cleared).eqTrans
    ((residue_last_row_block_scale_sum_at f q₀ T D₀ U A m c l a (pairT y l) positive ?_).eqTrans
      (congrAp2 remF (congrMul (.eqRefl a) value) (.eqRefl q₀)))
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let U' := Syn.shift U
  let A' := Syn.shift A
  let m' := Syn.shift m
  let c' := Syn.shift c
  let l' := Syn.shift l
  let r : PTm (k+1) := var 0
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let q₀' := modulus P'
  let T' := productTable P' C'
  let D₀' := width P'
  let M' := minorTable A' m' c'
  let K' := cell A' m' c'
  let x' := termsData q₀' T' D₀' U' M' m'
  let y' := pivotData q₀' T' D₀' K' x'
  let a' := residueSignBit q₀' (par (m'+c'))
  let b' := HeckeColengthResidueDeterminant.signTerm q₀' m' r
  let z' := productVector q₀' T' D₀' K' (productTerm q₀' T' D₀' U' M' m' r)
  have live : Δ ⊢[PRAAx] lt r (count m') := by
    simpa only [Δ, m', Syn.shift, subst_count] using (Prf.hyp0 : Δ ⊢[PRAAx] lt r (Syn.shift (count m)))
  have hc' : Δ ⊢[PRAAx] lt c' (succ m') := by
    simpa only [Δ, c', m', Syn.shift, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hc).wk
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [Δ, q', D', F', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have cofactor := monic_residue_minor_signed_term q' D' F' S' U' A' m' c' r l'
    (shift_two_le hq).wk (Order.shift_one_le hD).wk hF' hc' live
  have weight : Δ ⊢[PRAAx] inst2 pivotWeight r y' ≐ b' :=
    (pivot_weight_at q₀' T' D₀' K' x' r).eqTrans (sign_body_at q₀' T' D₀' U' M' m' r)
  have prod' : Δ ⊢[PRAAx] inst2 pivotProduct r y' ≐ z' :=
    (pivot_product_at (Γ := Δ) q₀' T' D₀' K' x' r).eqTrans
      (by
        unfold z'
        ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl q₀', .eqRefl T', .eqRefl D₀', .eqRefl K', product_body_at q₀' T' D₀' U' M' m' r])
  have read : Δ ⊢[PRAAx] inst2 f r (pairT y' l') ≐ b' * entry z' l' :=
    (coordinate_body_at pivotWeight pivotProduct y' r l').eqTrans
      (congrMul weight (entry_congr prod' (.eqRefl l')))
  have finish := cofactor.eqTrans
    (congrAp2 remF ((mul_assoc a' b' (entry z' l')).eqTrans (congrMul (.eqRefl a') read.eqSymm)) (.eqRefl q₀'))
  simpa only [Δ, r, q', D', F', S', U', A', m', c', l', C', P', q₀', T', D₀', M', K', x', y', a',
    a, x, y, K, M, q₀, T, D₀, P, C, Syn.shift, modulus, width, subst_fstT, subst_sndT, subst_pairT,
    subst_rawPacketFromTensor, subst_monicProductWord, subst_productTable, subst_termsData,
    subst_minorTable, subst_cell, subst_pivotData, subst_residueSignBit, par, subst_ap1, PTm.subst_add,
    PTm.subst_mul, subst_count] using finish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueLaplace
