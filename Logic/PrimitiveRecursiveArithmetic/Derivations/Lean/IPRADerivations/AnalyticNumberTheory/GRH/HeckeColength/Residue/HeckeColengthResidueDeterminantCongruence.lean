import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueProductCongruence

/-! The packed determinant depends only on the live residue coordinates. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminantCongruence

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueDeterminant
  (residueDeterminant signedResidueTerm subst_signedResidueTerm residue_determinant_as_signed_sum_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices subst_equalResidueMatrices)
open HeckeColengthResidueProductCongruence (residue_product_term_congr)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def signedData (q T D U A m l : PTm k) : PTm k := pairVector 6 ![q,T,D,U,A,m,l]
ipra_subst signedData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i
private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

private def signedBody : PTm 2 :=
  let x := var 1
  signedResidueTerm (field x 0) (field x 1) (field x 2) (field x 3) (field x 4) (field x 5) (var 0) (field x 6)

private theorem signed_body_at (q T D U A m s l : PTm k) :
    Γ ⊢[PRAAx] inst2 signedBody s (signedData q T D U A m l) ≐ signedResidueTerm q T D U A m s l := by
  simp only [signedBody, inst2, subst_signedResidueTerm, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let read (r : Fin 7) : Γ ⊢[PRAAx] field (signedData q T D U A m l) r ≐ ![q,T,D,U,A,m,l] r :=
    pairVectorField_eq 6 ![q,T,D,U,A,m,l] (.eqRefl _) r
  ipra_congr (signedResidueTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [read 0, read 1, read 2, read 3, read 4, read 5, .eqRefl s, read 6]

private theorem determinant_signed_sum (q T D U A m l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐
      rem (ap2 (sumF signedBody) (count m) (signedData q T D U A m l)) q := by
  refine residue_determinant_as_signed_sum_at signedBody q T D U A m l (signedData q T D U A m l) hl (.allI (.impI ?_))
  simpa only [Syn.shift, subst_signedData] using signed_body_at (Syn.shift q) (Syn.shift T) (Syn.shift D)
    (Syn.shift U) (Syn.shift A) (Syn.shift m) (var 0) (Syn.shift l)

/-- Literal determinant coordinates are equal whenever the live matrix
coordinates represent the same residues. -/
theorem residue_determinant_matrix_congr_at (q T D U A B m l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (h : Γ ⊢[PRAAx] equalResidueMatrices q D m A B) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ entry (residueDeterminant q T D U B m) l := by
  refine (determinant_signed_sum q T D U A m l hl).eqTrans
    (Prf.eqTrans ?_ (determinant_signed_sum q T D U B m l hl).eqSymm)
  refine congrAp2 remF (sum_congr_bounded signedBody signedBody (signedData q T D U A m l)
    (signedData q T D U B m l) (count m) (.allI (.impI ?_))) (.eqRefl q)
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let l' := Syn.shift l
  let s : PTm (k+1) := var 0
  let Δ := lt s (Syn.shift (count m)) :: Γ.map Fm.shift
  have h' : Δ ⊢[PRAAx] equalResidueMatrices q' D' m' A' B' := by
    simpa only [Δ, q', D', m', A', B', Fm.shift, Syn.shift, subst_equalResidueMatrices] using h.shift.wk
  have term := residue_product_term_congr q' T' D' U' A' B' m' s (Order.shift_one_le hq).wk h'
  have signed : Δ ⊢[PRAAx] signedResidueTerm q' T' D' U' A' m' s l' ≐ signedResidueTerm q' T' D' U' B' m' s l' := by
    unfold signedResidueTerm
    exact congrMul (.eqRefl _) (entry_congr term (.eqRefl l'))
  have read := (signed_body_at q' T' D' U' A' m' s l').eqTrans
    (signed.eqTrans (signed_body_at q' T' D' U' B' m' s l').eqSymm)
  simpa only [Δ, q', T', D', U', A', B', m', l', s, Syn.shift, subst_signedData] using read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDeterminantCongruence
