import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueAdd
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueZeroFold

/-! Finite additive folding and distribution in the packet's residue algebra. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueAdd (sumVector subst_sumVector product_vector_add_right)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 570000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def sumData (q D x : PTm k) : PTm k := pairT (pairT q D) x
ipra_subst sumData [subst_pairT]

private def sumBase : PTm 1 := digitRows (fstT (fstT (var 0))) (sndT (fstT (var 0))) zero
private def sumStep (f : PTm 2) : PTm 3 :=
  sumVector (fstT (fstT (var 2))) (sndT (fstT (var 2))) (var 1) (inst2 f (var 0) (sndT (var 2)))

/-- The literal finite sum of the vectors produced by `f`, with each
addition performed in the packet residue basis. -/
def residueVectorSumFold (f : PTm 2) (q D N x : PTm k) : PTm k := ap2 (rec2 sumBase (sumStep f)) N (sumData q D x)
ipra_subst residueVectorSumFold [subst_ap2, subst_sumData]

theorem residue_vector_sum_fold_zero (f : PTm 2) (q D x : PTm k) :
    Γ ⊢[PRAAx] residueVectorSumFold f q D zero x ≐ digitRows q D zero := by
  refine (rec2_zero sumBase (sumStep f) (sumData q D x)).eqTrans ?_
  simp only [sumBase, sumData, subst_digitRows, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, ConciseIPRA.PTm.subst_zero]
  have fields := fst_pair (Γ := Γ) (pairT q D) x
  ipra_congr (digitRows (var 0) (var 1) zero : PTm 2) with [fields.fstE, fields.sndE]

theorem residue_vector_sum_fold_succ (f : PTm 2) (q D N x : PTm k) :
    Γ ⊢[PRAAx] residueVectorSumFold f q D (succ N) x ≐
      sumVector q D (residueVectorSumFold f q D N x) (inst2 f N x) := by
  let F := residueVectorSumFold f q D N x
  refine (rec2_succ sumBase (sumStep f) N (sumData q D x)).eqTrans ?_
  simp only [sumStep, sumData, subst_inst2, subst_sumVector, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have fields := fst_pair (Γ := Γ) (pairT q D) x
  change Γ ⊢[PRAAx] sumVector (fstT (fstT (pairT (pairT q D) x))) (sndT (fstT (pairT (pairT q D) x)))
    F (inst2 f N (sndT (pairT (pairT q D) x))) ≐ _
  ipra_congr (sumVector (var 0) (var 1) (var 2) (inst2 f (var 3) (var 4)) : PTm 5)
    with [fields.fstE, fields.sndE, .eqRefl F, .eqRefl N, snd_pair (pairT q D) x]

/-- Parameters of the left-multiplied summand program. -/
def leftMultiplyData (q T D U x : PTm k) : PTm k := pairVector 4 ![q,T,D,U,x]
ipra_subst leftMultiplyData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 5) : PTm k := pairVectorField 4 x i
private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 5) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 4 x i

private theorem field_at (q T D U x : PTm k) (i : Fin 5) :
    Γ ⊢[PRAAx] field (leftMultiplyData q T D U x) i ≐ ![q,T,D,U,x] i :=
  pairVectorField_eq 4 ![q,T,D,U,x] (.eqRefl _) i

/-- Multiply each vector in a running sum on the same side by the same
actual residue vector. -/
def leftMultiplySummand (f : PTm 2) : PTm 2 :=
  let y := var 1
  productVector (field y 0) (field y 1) (field y 2) (field y 3) (inst2 f (var 0) (field y 4))

/-- Read the literal product used by each left-multiplied term. -/
theorem left_multiply_summand_at (f : PTm 2) (q T D U x i : PTm k) :
    Γ ⊢[PRAAx] inst2 (leftMultiplySummand f) i (leftMultiplyData q T D U x) ≐
      productVector q T D U (inst2 f i x) := by
  simp only [leftMultiplySummand, inst2, Syn.subst_subst, subst_productVector, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have args : (fun j : Fin 2 => Syn.subst ![i, leftMultiplyData q T D U x] (![var 0, field (var 1) 4] j)) =
      ![i, field (leftMultiplyData q T D U x) 4] := by
    funext j
    fin_cases j
    · change Syn.subst ![i, leftMultiplyData q T D U x] (var 0) = i
      rfl
    · change Syn.subst ![i, leftMultiplyData q T D U x] (field (var 1) 4) = field (leftMultiplyData q T D U x) 4
      rw [subst_field]
      rfl
  rw [args]
  change Γ ⊢[PRAAx] productVector (field (leftMultiplyData q T D U x) 0) (field (leftMultiplyData q T D U x) 1)
    (field (leftMultiplyData q T D U x) 2) (field (leftMultiplyData q T D U x) 3) (inst2 f i (field (leftMultiplyData q T D U x) 4)) ≐
    productVector q T D U (inst2 f i x)
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (inst2 f (var 4) (var 5)) : PTm 6)
    with [field_at q T D U x 0, field_at q T D U x 1, field_at q T D U x 2, field_at q T D U x 3,
      .eqRefl i, field_at q T D U x 4]

private theorem multiply_packed_zero (q T D U : PTm k) :
    Γ ⊢[PRAAx] productVector q T D U (digitRows q D zero) ≐ digitRows q D zero := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let l : PTm (k+1) := var 0
  let Δ := lt l D' :: Γ.map Fm.shift
  let Z := digitRows q' D' zero
  let Y := productVector q' T' D' U' Z
  have hZ := packed_zero_coordinates (Γ := Δ) q' D'
  have hY := product_vector_zero q' T' D' U' Z (.orI₂ hZ)
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  simpa only [Δ, q', T', D', U', l, Z, Y, Syn.shift, subst_productVector, subst_digitRows,
    ConciseIPRA.PTm.subst_zero] using (zero_coordinates_at Y D' l hY live).eqTrans (zero_coordinates_at Z D' l hZ live).eqSymm

/-- Multiplication on the left distributes over the entire finite
residue sum, uniformly in the length and in the input vector program. -/
theorem product_vector_sum_fold_right (f : PTm 2) (q T D U N x : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] productVector q T D U (residueVectorSumFold f q D N x) ≐
      residueVectorSumFold (leftMultiplySummand f) q D N (leftMultiplyData q T D U x) := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let x' := Syn.shift x
  let i : PTm (k+1) := var 0
  let g := leftMultiplySummand f
  let I := productVector q' T' D' U' (residueVectorSumFold f q' D' i x') ≐
    residueVectorSumFold g q' D' i (leftMultiplyData q' T' D' U' x')
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have baseIn := residue_vector_sum_fold_zero (Γ := Γ) f q D x
      have baseOut := residue_vector_sum_fold_zero (Γ := Γ) g q D (leftMultiplyData q T D U x)
      have read : Γ ⊢[PRAAx] productVector q T D U (residueVectorSumFold f q D zero x) ≐
          productVector q T D U (digitRows q D zero) := by
        ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl q, .eqRefl T, .eqRefl D, .eqRefl U, baseIn]
      have base := read.eqTrans ((multiply_packed_zero q T D U).eqTrans baseOut.eqSymm)
      simpa only [I, q', T', D', U', x', i, Fm.subst_eq, subst_productVector, subst_residueVectorSumFold, subst_leftMultiplyData,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
      let B := residueVectorSumFold f q' D' i x'
      let G := residueVectorSumFold g q' D' i (leftMultiplyData q' T' D' U' x')
      let Y := inst2 f i x'
      have past : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have extend := residue_vector_sum_fold_succ (Γ := Δ) f q' D' i x'
      have read : Δ ⊢[PRAAx] productVector q' T' D' U' (residueVectorSumFold f q' D' (succ i) x') ≐
          productVector q' T' D' U' (sumVector q' D' B Y) := by
        ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl q', .eqRefl T', .eqRefl D', .eqRefl U', extend]
      have add := product_vector_add_right q' T' D' U' B Y ((Order.shift_one_le hq).wk.wk : Δ ⊢[PRAAx] le one q')
      have term := left_multiply_summand_at (Γ := Δ) f q' T' D' U' x' i
      have twoTerms : Δ ⊢[PRAAx] sumVector q' D' (productVector q' T' D' U' B) (productVector q' T' D' U' Y) ≐
          sumVector q' D' G (inst2 g i (leftMultiplyData q' T' D' U' x')) := by
        ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl q', .eqRefl D', past, term.eqSymm]
      have next := read.eqTrans (add.eqTrans (twoTerms.eqTrans (residue_vector_sum_fold_succ g q' D' i _).eqSymm))
      simpa only [I, q', T', D', U', x', i, Fm.subst_eq, subst_productVector, subst_residueVectorSumFold, subst_leftMultiplyData,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using next
  simpa only [I, q', T', D', U', x', i, Fm.subst_eq, subst_productVector, subst_residueVectorSumFold, subst_leftMultiplyData,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using upto

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold
