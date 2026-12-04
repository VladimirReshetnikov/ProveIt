import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryShear

/-!
# The successive unscaled row operations of the chosen Hecke carry

The carrying coefficients come from one lookup on the original table.
The fold consumes those same coefficients, changing each nonpivot row
once and keeping the pivot row available as the source.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryPrefix

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthCarryShear
  (shearedRow subst_shearedRow monic_carry_shear_preserves_determinant)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn subst_pivotMatrix)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot carryColumn)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)

set_option autoImplicit false
set_option maxHeartbeats 580000

variable {k : ℕ} {Γ : List (Fm PTm k)}

ipra_subst carryColumn [subst_sourceColumn, subst_pivotMatrix, subst_choosePivot]

private def prefixData (P C A B m p : PTm k) : PTm k :=
  pairVector 5 ![P,C,A,B,m,p]

ipra_subst prefixData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 6) : PTm k :=
  pairVectorField 5 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 6) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 5 x i

private theorem field_at (P C A B m p : PTm k) (i : Fin 6) :
    Γ ⊢[PRAAx] field (prefixData P C A B m p) i ≐ ![P,C,A,B,m,p] i :=
  pairVectorField_eq 5 ![P,C,A,B,m,p] (.eqRefl _) i

private def carryStep (P C B m p i A : PTm k) : PTm k :=
  sel (eqb i p) A (shearedRow (modulus P) (productTable P C) (width P) A (cell B i p) m i p)

ipra_subst carryStep [sel, subst_eqb, subst_shearedRow, modulus, width, subst_fstT, subst_sndT,
  subst_productTable, subst_cell]

private def prefixBase : PTm 1 := field (var 0) 2
private def prefixStep : PTm 3 :=
  carryStep (field (var 2) 0) (field (var 2) 1) (field (var 2) 3)
    (field (var 2) 4) (field (var 2) 5) (var 0) (var 1)

/-- Apply the supplied nonpivot coefficients to the input family,
keeping the chosen pivot row available throughout the fold. -/
def fixedCarryShearPrefix (P C A B m p N : PTm k) : PTm k :=
  ap2 (rec2 prefixBase prefixStep) N (prefixData P C A B m p)

ipra_subst fixedCarryShearPrefix [subst_ap2, subst_prefixData]

/-- The ordinary carry takes its coefficients from the original table. -/
def carryShearPrefix (P C A a m c N : PTm k) : PTm k :=
  let p := choosePivot P C (sourceColumn A m c) m
  let B := carryColumn P C A a m c
  fixedCarryShearPrefix P C A B m p N

ipra_subst carryShearPrefix [subst_fixedCarryShearPrefix, subst_carryColumn, subst_choosePivot, subst_sourceColumn]

theorem fixed_carry_shear_prefix_zero (P C A B m p : PTm k) :
    Γ ⊢[PRAAx] fixedCarryShearPrefix P C A B m p zero ≐ A := by
  refine (rec2_zero prefixBase prefixStep (prefixData P C A B m p)).eqTrans ?_
  simp only [prefixBase, subst_field, Syn.subst_var, Matrix.cons_val_zero]
  exact field_at P C A B m p 2

private theorem fixed_carry_shear_prefix_succ (P C A B m p i : PTm k) :
    Γ ⊢[PRAAx] fixedCarryShearPrefix P C A B m p (succ i) ≐
      carryStep P C B m p i (fixedCarryShearPrefix P C A B m p i) := by
  refine (rec2_succ prefixBase prefixStep i (prefixData P C A B m p)).eqTrans ?_
  simp only [prefixStep, subst_carryStep, subst_field, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  let M := fixedCarryShearPrefix P C A B m p i
  let x := prefixData P C A B m p
  change Γ ⊢[PRAAx] carryStep (field x 0) (field x 1) (field x 3) (field x 4) (field x 5) i M ≐
    carryStep P C B m p i M
  ipra_congr (carryStep (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [field_at P C A B m p 0, field_at P C A B m p 1, field_at P C A B m p 3,
      field_at P C A B m p 4, field_at P C A B m p 5, .eqRefl i, .eqRefl M]

theorem fixed_carry_shear_prefix_at_pivot (P C A B m p i : PTm k) (hi : Γ ⊢[PRAAx] i ≐ p) :
    Γ ⊢[PRAAx] fixedCarryShearPrefix P C A B m p (succ i) ≐ fixedCarryShearPrefix P C A B m p i :=
  (fixed_carry_shear_prefix_succ P C A B m p i).eqTrans (sel_one (eqb_of_eq hi))

theorem fixed_carry_shear_prefix_at_nonpivot (P C A B m p i : PTm k) (hi : Γ ⊢[PRAAx] neg (i ≐ p)) :
    let Q := fixedCarryShearPrefix P C A B m p i
    Γ ⊢[PRAAx] fixedCarryShearPrefix P C A B m p (succ i) ≐
      shearedRow (modulus P) (productTable P C) (width P) Q (cell B i p) m i p :=
  (fixed_carry_shear_prefix_succ P C A B m p i).eqTrans (sel_zero (eqb_of_ne hi))

theorem carry_shear_prefix_zero (P C A a m c : PTm k) :
    Γ ⊢[PRAAx] carryShearPrefix P C A a m c zero ≐ A :=
  fixed_carry_shear_prefix_zero P C A (carryColumn P C A a m c) m (choosePivot P C (sourceColumn A m c) m)

theorem carry_shear_prefix_at_pivot (P C A a m c i : PTm k)
    (hi : Γ ⊢[PRAAx] i ≐ choosePivot P C (sourceColumn A m c) m) :
    Γ ⊢[PRAAx] carryShearPrefix P C A a m c (succ i) ≐ carryShearPrefix P C A a m c i :=
  fixed_carry_shear_prefix_at_pivot P C A (carryColumn P C A a m c) m _ i hi

theorem carry_shear_prefix_at_nonpivot (P C A a m c i : PTm k)
    (hi : Γ ⊢[PRAAx] neg (i ≐ choosePivot P C (sourceColumn A m c) m)) :
    let p := choosePivot P C (sourceColumn A m c) m
    let B := carryColumn P C A a m c
    let Q := carryShearPrefix P C A a m c i
    Γ ⊢[PRAAx] carryShearPrefix P C A a m c (succ i) ≐
      shearedRow (modulus P) (productTable P C) (width P) Q (cell B i p) m i p :=
  fixed_carry_shear_prefix_at_nonpivot P C A (carryColumn P C A a m c) m _ i hi

private def detAt (P C U M m l : PTm k) : PTm k :=
  entry (residueDeterminant (modulus P) (productTable P C) (width P) U M m) l

ipra_subst detAt [subst_entry, subst_residueDeterminant, modulus, width, subst_fstT, subst_sndT, subst_productTable]

private theorem det_at_congr (P C U m l : PTm k) {A B : PTm k}
    (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] detAt P C U A m l ≐ detAt P C U B m l := by
  ipra_congr (detAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl P, .eqRefl C, .eqRefl U, h, .eqRefl m, .eqRefl l]

/-- The unscaled operations with fixed carrying coefficients preserve every
determinant coordinate through all live prefix lengths. -/
theorem monic_fixed_carry_prefix_preserves_determinant (q D F S U A B m p N l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hN : Γ ⊢[PRAAx] le N m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) U
      (fixedCarryShearPrefix P C A B m p N) m) l ≐ entry (residueDeterminant (modulus P) (productTable P C)
        (width P) U A m) l) := by
  intro C P hp hl
  let P' := Syn.shift P
  let C' := Syn.shift C
  let U' := Syn.shift U
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let p' := Syn.shift p
  let l' := Syn.shift l
  let i : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := detAt P' C' U' (fixedCarryShearPrefix P' C' A' B' m' p' i) m' l' ≐ detAt P' C' U' A' m' l'
  have result : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have base := det_at_congr P C U m l (fixed_carry_shear_prefix_zero (Γ := Γ) P C A B m p)
      simpa only [I, P', C', U', A', B', m', p', l', i, Fm.subst_eq, subst_detAt, subst_fixedCarryShearPrefix,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
      let M := fixedCarryShearPrefix P' C' A' B' m' p' i
      have hp' : Δ ⊢[PRAAx] lt p' m' := (Order.shift_lt hp).wk.wk
      have hl' : Δ ⊢[PRAAx] lt l' (width P') := by
        simpa only [Δ, l', P', Syn.shift, width, subst_fstT, subst_sndT] using (Order.shift_lt hl).wk.wk
      have hi : Δ ⊢[PRAAx] lt i m' :=
        lt_of_lt_of_le Prf.hyp0 (Order.shift_le hN).wk.wk
      have step : Δ ⊢[PRAAx] detAt P' C' U' (fixedCarryShearPrefix P' C' A' B' m' p' (succ i)) m' l' ≐
          detAt P' C' U' M m' l' := by
        refine .orE (eq_or_ne i p') (det_at_congr P' C' U' m' l' (fixed_carry_shear_prefix_at_pivot P' C' A' B' m' p' i Prf.hyp0)) ?_
        let Λ := neg (i ≐ p') :: Δ
        let q' := Syn.shift q
        let D' := Syn.shift D
        let F' := Syn.shift F
        let S' := Syn.shift S
        have hq' : Λ ⊢[PRAAx] le two q' := (shift_two_le hq).wk.wk.wk
        have hD' : Λ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk.wk.wk
        have hF' : Λ ⊢[PRAAx] lt F' (pw q' D') := by
          simpa only [Λ, q', D', F', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk.wk.wk
        let K := cell B' i p'
        let W := shearedRow (modulus P') (productTable P' C') (width P') M K m' i p'
        have eq : Λ ⊢[PRAAx] detAt P' C' U' W m' l' ≐ detAt P' C' U' M m' l' := by
          have live : Λ ⊢[PRAAx] lt l' (width (rawPacketFromTensor q' D' (monicProductWord q' D' F') S')) := by
            simpa only [P', P, C, q', D', F', S', Syn.shift, subst_rawPacketFromTensor, subst_monicProductWord] using hl'.wk
          have here := monic_carry_shear_preserves_determinant q' D' F' S' U' M K m' i p' l' hq' hD' hF'
            hi.wk hp'.wk (Prf.hyp0 : Λ ⊢[PRAAx] neg (i ≐ p')) live
          simpa only [detAt, W, P', C', P, C, q', D', F', S', Syn.shift, subst_rawPacketFromTensor,
            subst_monicProductWord] using here
        exact (det_at_congr P' C' U' m' l' (fixed_carry_shear_prefix_at_nonpivot P' C' A' B' m' p' i Prf.hyp0)).eqTrans eq
      have complete := step.eqTrans (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      simpa only [I, M, P', C', U', A', B', m', p', l', i, Fm.subst_eq, subst_detAt, subst_fixedCarryShearPrefix,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using complete
  have finish : Γ ⊢[PRAAx] detAt P C U (fixedCarryShearPrefix P C A B m p N) m l ≐ detAt P C U A m l := by
    simpa only [I, P', C', U', A', B', m', p', l', i, Fm.subst_eq, subst_detAt, subst_fixedCarryShearPrefix,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using result
  exact finish

/-- The selected unscaled carrying operations preserve every
determinant coordinate through all live prefix lengths. -/
theorem monic_carry_prefix_preserves_determinant (q D F S U A a m c N l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hN : Γ ⊢[PRAAx] le N m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A m c) m
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) U
      (carryShearPrefix P C A a m c N) m) l ≐ entry (residueDeterminant (modulus P) (productTable P C)
        (width P) U A m) l) := by
  intro C P p hp hl
  exact monic_fixed_carry_prefix_preserves_determinant q D F S U A (carryColumn P C A a m c) m p N l
    hq hD hF hN hp hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryPrefix
