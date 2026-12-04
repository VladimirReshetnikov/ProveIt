import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryCoefficientSupport
import IPRADerivations.Core.Fubini

/-! Sum the two exact carrying coefficients in the finite residue matrix product. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientSum

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (eqb_symmetric)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open HeckeColengthCarryCoefficientSupport (carryDotTerm subst_carryDotTerm fixed_pivot_coefficient_dot_support_on carry_dot_term_two_indices)
open HeckeColengthCarryPrefix (subst_carryColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn pivotMatrix subst_pivotMatrix)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot carryColumn)
open HeckeColengthResidueAlgebra (productVector subst_productVector)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def slotData (left : Bool) (x : PTm k) : PTm k := if left then fstT x else sndT x

private theorem subst_slotData {n : ℕ} (left : Bool) (σ : Fin k → PTm n) (x : PTm k) :
    Syn.subst σ (slotData left x) = slotData left (Syn.subst σ x) := by
  cases left <;> simp [slotData, subst_fstT, subst_sndT]

private def deltaBody (left : Bool) : PTm 2 :=
  inst2 (dB (var 1 : PTm 2)) (var 0) (slotData left (var 1))

private theorem delta_body_transport (left : Bool) (s x y : PTm k) (h : Γ ⊢[PRAAx] slotData left x ≐ y) :
    Γ ⊢[PRAAx] inst2 (deltaBody left) s x ≐ inst2 (dB (var 1 : PTm 2)) s y := by
  change Γ ⊢[PRAAx] Syn.subst ![s,x] (deltaBody left) ≐ _
  simp only [deltaBody, subst_inst2, subst_slotData, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 _ (.eqRefl s) h

private theorem delta_at (left : Bool) (s x i a : PTm k) (h : Γ ⊢[PRAAx] slotData left x ≐ pairT i a) :
    Γ ⊢[PRAAx] inst2 (deltaBody left) s x ≐ eqb s i * a := by
  refine (delta_body_transport left s x (pairT i a) h).eqTrans ?_
  rw [inst2_dB]
  exact congrMul ((Common.congrEqb (fst_pair i a) (.eqRefl _)).eqTrans (eqb_symmetric i s))
    (by change Γ ⊢[PRAAx] sndT (pairT i a) ≐ a; exact snd_pair i a)

private theorem sum_delta_body (left : Bool) (x i a n : PTm k)
    (h : Γ ⊢[PRAAx] slotData left x ≐ pairT i a) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] ap2 (sumF (deltaBody left)) n x ≐ a := by
  have bridge : Γ ⊢[PRAAx] ap2 (sumF (deltaBody left)) n x ≐
      ap2 (sumF (dB (var 1 : PTm 2))) n (pairT i a) := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let s : PTm (k+1) := var 0
    let Δ := lt s (Syn.shift n) :: Γ.map Fm.shift
    have h' : Δ ⊢[PRAAx] slotData left (Syn.shift x) ≐ pairT (Syn.shift i) (Syn.shift a) := by
      simpa only [Δ, Fm.shift, Fm.subst_eq, Syn.shift, subst_slotData, subst_pairT] using h.shift.wk
    simpa only [Δ, s, Syn.shift, subst_pairT] using
      delta_body_transport left s (Syn.shift x) (pairT (Syn.shift i) (Syn.shift a)) h'
  exact bridge.eqTrans (sum_delta (var 1 : PTm 2) (x := a) hi)

private theorem sum_two_delta (f : PTm 2) (x i j a b n : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (atSupport : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift n) ⟶ inst2 f (var 0) (Syn.shift x) ≐
      eqb (var 0) (Syn.shift i) * Syn.shift a + eqb (var 0) (Syn.shift j) * Syn.shift b)) :
    Γ ⊢[PRAAx] ap2 (sumF f) n x ≐ a + b := by
  let data := pairT (pairT i a) (pairT j b)
  have fstEq : Γ ⊢[PRAAx] slotData true data ≐ pairT i a := fst_pair ..
  have sndEq : Γ ⊢[PRAAx] slotData false data ≐ pairT j b := snd_pair ..
  have split : Γ ⊢[PRAAx] ap2 (sumF f) n x ≐
      ap2 (sumF (addBody (deltaBody true) (deltaBody false))) n data := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let s : PTm (k+1) := var 0
    let Δ := lt s (Syn.shift n) :: Γ.map Fm.shift
    have left : Δ ⊢[PRAAx] slotData true (Syn.shift data) ≐ pairT (Syn.shift i) (Syn.shift a) := by
      simpa only [Δ, Fm.shift, Fm.subst_eq, Syn.shift, subst_pairT, subst_slotData] using fstEq.shift.wk
    have right : Δ ⊢[PRAAx] slotData false (Syn.shift data) ≐ pairT (Syn.shift j) (Syn.shift b) := by
      simpa only [Δ, Fm.shift, Fm.subst_eq, Syn.shift, subst_pairT, subst_slotData] using sndEq.shift.wk
    rw [inst2_addBody]
    exact (atSupport.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt s (Syn.shift n))).eqTrans
      ((congrAdd (delta_at true s (Syn.shift data) (Syn.shift i) (Syn.shift a) left)
        (delta_at false s (Syn.shift data) (Syn.shift j) (Syn.shift b) right)).eqSymm)
  exact split.eqTrans ((sum_add (deltaBody true) (deltaBody false) n data).eqTrans
    (congrAdd (sum_delta_body true data i a n fstEq hi) (sum_delta_body false data j b n sndEq hj)))

/-- The fixed matrix entries and coordinate of a dot product. -/
def dotData (P C M A i j l : PTm k) : PTm k := pairVector 6 ![P,C,M,A,i,j,l]
ipra_subst dotData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

/-- The scalar coordinate term of the dot-product summand. -/
def dotBody : PTm 2 :=
  let x := var 1
  carryDotTerm (field x 0) (field x 1) (field x 2) (field x 3) (field x 4) (field x 5) (var 0) (field x 6)

/-- Read the scalar coordinate of the exact dot-product summand. -/
theorem dot_body_at (P C M A i j s l : PTm k) :
    Γ ⊢[PRAAx] inst2 dotBody s (dotData P C M A i j l) ≐ carryDotTerm P C M A i j s l := by
  simp only [dotBody, inst2, subst_carryDotTerm, subst_field, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let read (r : Fin 7) : Γ ⊢[PRAAx] field (dotData P C M A i j l) r ≐ ![P,C,M,A,i,j,l] r :=
    pairVectorField_eq 6 ![P,C,M,A,i,j,l] (.eqRefl _) r
  ipra_congr (carryDotTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [read 0, read 1, read 2, read 3, read 4, read 5, .eqRefl s, read 6]

/-- The same dot-product summand with all residue coordinates packed. -/
def dotVectorBody : PTm 2 :=
  let x := var 1
  let P := field x 0
  productVector (modulus P) (productTable P (field x 1)) (width P)
    (cell (field x 2) (field x 4) (var 0)) (cell (field x 3) (var 0) (field x 5))

/-- Read the original left and right tensor factors of the packed summand. -/
theorem dot_vector_body_at (P C M A i j s l : PTm k) :
    Γ ⊢[PRAAx] inst2 dotVectorBody s (dotData P C M A i j l) ≐
      productVector (modulus P) (productTable P C) (width P) (cell M i s) (cell A s j) := by
  simp only [dotVectorBody, inst2, subst_productVector, subst_productTable, modulus, width, subst_fstT,
    subst_sndT, subst_cell, subst_field, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let read (r : Fin 7) : Γ ⊢[PRAAx] field (dotData P C M A i j l) r ≐ ![P,C,M,A,i,j,l] r :=
    pairVectorField_eq 6 ![P,C,M,A,i,j,l] (.eqRefl _) r
  ipra_congr (productVector (modulus (var 0)) (productTable (var 0) (var 1)) (width (var 0))
    (cell (var 2) (var 4) (var 6)) (cell (var 3) (var 6) (var 5)) : PTm 7)
    with [read 0, read 1, read 2, read 3, read 4, read 5, .eqRefl s]

/-- The unreduced integer sum of the individual residue coefficients. -/
def carryDotSum (P C M A n i j l : PTm k) : PTm k := ap2 (sumF dotBody) n (dotData P C M A i j l)
ipra_subst carryDotSum [subst_ap2, subst_dotData]

/-- Only the diagonal and a specified pivot enter this coefficient
sum when every other literal dot-product summand is zero. -/
theorem carry_dot_sum_two_indices (P C M X n p i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hp : Γ ⊢[PRAAx] lt p n)
    (outside : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift n) ⟶ neg ((var 0) ≐ Syn.shift i) ⟶
      neg ((var 0) ≐ Syn.shift p) ⟶
        carryDotTerm (Syn.shift P) (Syn.shift C) (Syn.shift M) (Syn.shift X)
          (Syn.shift i) (Syn.shift j) (var 0) (Syn.shift l) ≐ zero)) :
    let atIndex t := carryDotTerm P C M X i j t l
    Γ ⊢[PRAAx] carryDotSum P C M X n i j l ≐ sel (eqb i p) zero (atIndex i) + atIndex p := by
  intro atIndex
  refine sum_two_delta dotBody (dotData P C M X i j l) i p (sel (eqb i p) zero (atIndex i)) (atIndex p) n
    hi hp (.allI (.impI ?_))
  let P' := Syn.shift P
  let C' := Syn.shift C
  let M' := Syn.shift M
  let X' := Syn.shift X
  let n' := Syn.shift n
  let p' := Syn.shift p
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l' := Syn.shift l
  let s : PTm (k+1) := var 0
  let Δ := lt s n' :: Γ.map Fm.shift
  have off : Δ ⊢[PRAAx] neg (s ≐ i') ⟶ neg (s ≐ p') ⟶ carryDotTerm P' C' M' X' i' j' s l' ≐ zero :=
    outside.allOpen.wk.impE Prf.hyp0
  have support := carry_dot_term_two_indices P' C' M' X' i' p' j' s l' off
  simpa only [Δ, s, M', P', C', X', n', p', i', j', l', atIndex, Syn.shift, subst_dotData, subst_carryDotTerm,
    PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_eqb, sel, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
    (dot_body_at P' C' M' X' i' j' s l').eqTrans support

/-- The exact finite coefficient dot product collapses to its two selected
entries, including the case where the pivot is the row itself. -/
theorem fixed_pivot_coefficient_dot_sum_on (P C F X a n p i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let M := pivotMatrix P C F a p n
    let atIndex t := carryDotTerm P C M X i j t l
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] carryDotSum P C M X n i j l ≐ sel (eqb i p) zero (atIndex i) + atIndex p) := by
  intro M atIndex hp
  refine sum_two_delta dotBody (dotData P C M X i j l) i p (sel (eqb i p) zero (atIndex i)) (atIndex p) n
    hi hp (.allI (.impI ?_))
  let P' := Syn.shift P
  let C' := Syn.shift C
  let F' := Syn.shift F
  let X' := Syn.shift X
  let a' := Syn.shift a
  let n' := Syn.shift n
  let p' := Syn.shift p
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l' := Syn.shift l
  let M' := pivotMatrix P' C' F' a' p' n'
  let s : PTm (k+1) := var 0
  let Δ := lt s n' :: Γ.map Fm.shift
  have hL : Δ ⊢[PRAAx] lt l' (width P') := by
    simpa only [Δ, l', P', Syn.shift, width, subst_fstT, subst_sndT] using (Order.shift_lt hl).wk
  have support := fixed_pivot_coefficient_dot_support_on P' C' F' X' a' n' p' i' j' s l' (Order.shift_lt hi).wk Prf.hyp0 hL
  simpa only [Δ, s, M', P', C', F', X', a', n', p', i', j', l', M, atIndex, Syn.shift, subst_dotData, subst_pivotMatrix, subst_carryDotTerm, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_eqb, sel, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using (dot_body_at P' C' M' X' i' j' s l').eqTrans support

/-- The exact finite coefficient dot product collapses to its two selected
entries, including the case where the pivot is the row itself. -/
theorem carry_coefficient_dot_sum_on (P C A X a n c i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let atIndex t := carryDotTerm P C M X i j t l
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] carryDotSum P C M X n i j l ≐ sel (eqb i p) zero (atIndex i) + atIndex p) := by
  intro p M atIndex live
  exact fixed_pivot_coefficient_dot_sum_on P C (sourceColumn A n c) X a n p i j l hi hl live

/-- The exact finite coefficient dot product collapses to its two selected
entries, including the case where the pivot is the row itself. -/
theorem carry_coefficient_dot_sum (P C A a n c i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let atIndex t := carryDotTerm P C M A i j t l
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] carryDotSum P C M A n i j l ≐ sel (eqb i p) zero (atIndex i) + atIndex p) :=
  carry_coefficient_dot_sum_on P C A A a n c i j l hi hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientSum
