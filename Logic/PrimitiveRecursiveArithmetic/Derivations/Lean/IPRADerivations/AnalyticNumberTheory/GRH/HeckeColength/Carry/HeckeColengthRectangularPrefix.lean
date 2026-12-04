import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularCarry
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPrescribedPivot
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixIdentity

/-! Compute a square carrying certificate from an arbitrary rectangular projected family. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularPrefix

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthPivotSelection (choosePivot carryColumn)
open HeckeColengthCarryPrefix (subst_carryColumn)
open HeckeColengthPrescribedPivot (monic_prescribed_source_pivot_live)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct subst_residueMatrixProduct
  residueMatrixProductRect subst_residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 580000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def prefixData (P C A p E n r : PTm k) : PTm k := pairVector 6 ![P,C,A,p,E,n,r]
ipra_subst prefixData [pairVector, subst_pairT]
private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i
private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

private theorem field_at (P C A p E n r : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (prefixData P C A p E n r) i ≐ ![P,C,A,p,E,n,r] i :=
  pairVectorField_eq 6 ![P,C,A,p,E,n,r] (.eqRefl _) i

/-- One restriction acts on the current rectangular family and
multiplies a square coefficient matrix of the original family size. -/
def rectangularCoefficientStep (P C A p E n r K c : PTm k) : PTm k :=
  let R := residueMatrixProductRect P C K A n r
  let M := carryColumn P C R (pw p (entry E c)) n c
  residueMatrixProduct P C M K n

ipra_subst rectangularCoefficientStep
  [subst_residueMatrixProductRect, subst_carryColumn, subst_residueMatrixProduct, subst_entry, pw, subst_ap2]

private def prefixBase : PTm 1 := residueIdentity (field (var 0) 0) (field (var 0) 5)
private def prefixStep : PTm 3 :=
  let x := var 2
  rectangularCoefficientStep (field x 0) (field x 1) (field x 2) (field x 3) (field x 4)
    (field x 5) (field x 6) (var 1) (var 0)

/-- Process the first `N` original projection coordinates, keeping
a square coefficient matrix even for a rectangular input family. -/
def rectangularCoefficientPrefix (P C A p E n r N : PTm k) : PTm k :=
  ap2 (rec2 prefixBase prefixStep) N (prefixData P C A p E n r)

ipra_subst rectangularCoefficientPrefix [subst_ap2, subst_prefixData]

theorem rectangular_coefficient_prefix_zero (P C A p E n r : PTm k) :
    Γ ⊢[PRAAx] rectangularCoefficientPrefix P C A p E n r zero ≐ residueIdentity P n := by
  refine (rec2_zero prefixBase prefixStep (prefixData P C A p E n r)).eqTrans ?_
  simp only [prefixBase, subst_residueIdentity, subst_field, Syn.subst_var, Matrix.cons_val_zero]
  ipra_congr (residueIdentity (var 0) (var 1) : PTm 2)
    with [field_at P C A p E n r 0, field_at P C A p E n r 5]

theorem rectangular_coefficient_prefix_succ (P C A p E n r N : PTm k) :
    Γ ⊢[PRAAx] rectangularCoefficientPrefix P C A p E n r (succ N) ≐
      rectangularCoefficientStep P C A p E n r (rectangularCoefficientPrefix P C A p E n r N) N := by
  refine (rec2_succ prefixBase prefixStep N (prefixData P C A p E n r)).eqTrans ?_
  simp only [prefixStep, subst_rectangularCoefficientStep, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let x := prefixData P C A p E n r
  let K := rectangularCoefficientPrefix P C A p E n r N
  change Γ ⊢[PRAAx] rectangularCoefficientStep (field x 0) (field x 1) (field x 2) (field x 3) (field x 4)
      (field x 5) (field x 6) K N ≐ rectangularCoefficientStep P C A p E n r K N
  ipra_congr (rectangularCoefficientStep (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) : PTm 9)
    with [field_at P C A p E n r 0, field_at P C A p E n r 1, field_at P C A p E n r 2, field_at P C A p E n r 3,
      field_at P C A p E n r 4, field_at P C A p E n r 5, field_at P C A p E n r 6, .eqRefl K, .eqRefl N]

/-- Every actual product column has reduced digits, independently of
the live-pivot certificate for the preceding stage. -/
theorem rectangular_product_source_column_reduced (P C K A n r c : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hc : Γ ⊢[PRAAx] lt c r) :
    Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one
      (sourceColumn (residueMatrixProductRect P C K A n r) n c) n := by
  refine .allI (.impI (.allI (.impI ?_)))
  let P' := Syn.shift (Syn.shift P)
  let C' := Syn.shift (Syn.shift C)
  let K' := Syn.shift (Syn.shift K)
  let A' := Syn.shift (Syn.shift A)
  let n' := Syn.shift (Syn.shift n)
  let r' := Syn.shift (Syn.shift r)
  let c' := Syn.shift (Syn.shift c)
  let B' := residueMatrixProductRect P' C' K' A' n' r'
  let i : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  let Δ := lt l (Syn.shift (Syn.shift (width P))) :: (lt (var 0) (Syn.shift n) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i n' := by
    have raw : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift n)).shift := Prf.hyp0.wk
    simpa only [i, n', Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have hl : Δ ⊢[PRAAx] lt l (width P') := by
    simpa only [Δ, l, P', Syn.shift, width, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (Syn.shift (width P))))
  have hc' : Δ ⊢[PRAAx] lt c' r' := (Order.shift_lt (Order.shift_lt hc)).wk.wk
  have hq' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa only [Δ, List.map_cons, P', Syn.shift, modulus, subst_fstT, subst_sndT] using
      (Order.shift_one_le (Order.shift_one_le hq)).wk.wk
  let X := entry (entry (sourceColumn B' n' c') i) l
  have read := (entry_congr (source_column_at B' n' c' i hi) (.eqRefl l)).eqTrans
    (residue_matrix_product_rect_at P' C' K' A' n' r' i c' l hi hc' hl)
  have bound := lt_congr read.eqSymm (.eqRefl _) ((div_mod_at (Common.pos_of_one_le hq')).andE₂)
  simpa only [Δ, X, i, l, P', C', K', A', n', r', c', B', Syn.shift,
    subst_entry, subst_sourceColumn, subst_residueMatrixProductRect, modulus, width, subst_fstT,
    subst_sndT, Syn.subst_var, Fin.succ_zero_eq_one, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using Prf.andI bound (rem_one X)

/-- The computed prefix itself supplies the live pivot for the next
original projection coordinate. -/
theorem monic_rectangular_prefix_pivot_live (p D S A E n r H c : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hn : Γ ⊢[PRAAx] le one n) (hc : Γ ⊢[PRAAx] lt c r) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let K := rectangularCoefficientPrefix P C A p E n r c
    let R := residueMatrixProductRect P C K A n r
    Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn R n c) n) n := by
  intro q C P K R
  have hp := le_trans le_one_two (prime_of_test hpc).andE₁
  have hQ := raw_packet_modulus_positive q D C S (pw_one_le hp (succ H))
  exact monic_prescribed_source_pivot_live p D S R c n H hpc hD hn found
    (rectangular_product_source_column_reduced P C K A n r c hQ hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularPrefix
