import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryClearance
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitReading

/-!
# Complete the original Hecke carrying action at its pivot row

After the unscaled row corrections, the original carrying matrix's
pivot entry supplies the last scalar. The nonpivot rows stay cleared.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryScale

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count subst_count digit digit_bound checker_reflection retained_bound retained_valid)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (preimage subst_preimage preimage_spec digit_injective)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at pivot_diagonal_at updatedCoordinate)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot carryColumn chosen_pivot_clears_column)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthCarryPrefix
  (carryShearPrefix subst_carryShearPrefix subst_carryColumn monic_carry_prefix_preserves_determinant)
open HeckeColengthCarryPrefixCells (carry_shear_pivot_cell_at carry_shear_nonpivot_cell_at)
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthCarryClearance (monic_carry_shear_source_column_zero)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPivotUnitReading (scaled_unit_times_vector_at)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at)
open TerminalJetResidueProducts (product_coordinate_lt)
open HeckeColengthMonicFoldScale (monic_raw_product_fold_one_factor_scale)
open HeckeColengthResidueDeterminant
  (factorData subst_factorData factorBody factor_body_at productTerm residueDeterminant residue_determinant_scale_terms_at)

set_option autoImplicit false
set_option maxHeartbeats 490000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def scaleCell (P C B K p i j : PTm k) : PTm k :=
  sel (eqb i p) (productVector (modulus P) (productTable P C) (width P) K (cell B i j)) (cell B i j)

ipra_subst scaleCell [sel, subst_eqb, subst_productVector, modulus, width, subst_fstT, subst_sndT, subst_productTable,
  subst_cell]

private def scaleData (P C B K p : PTm k) : PTm k := pairVector 4 ![P,C,B,K,p]
ipra_subst scaleData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 5) : PTm k := pairVectorField 4 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 5) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 4 x i

private theorem field_at (P C B K p : PTm k) (i : Fin 5) :
    Γ ⊢[PRAAx] field (scaleData P C B K p) i ≐ ![P,C,B,K,p] i :=
  pairVectorField_eq 4 ![P,C,B,K,p] (.eqRefl _) i

private def scaleBody : PTm 3 :=
  scaleCell (field (var 2) 0) (field (var 2) 1) (field (var 2) 2)
    (field (var 2) 3) (field (var 2) 4) (var 0) (var 1)

/-- Multiply the designated row by a supplied packet residue vector. -/
def scaleResidueRow (P C B K m p : PTm k) : PTm k := table scaleBody m m (scaleData P C B K p)
ipra_subst scaleResidueRow [subst_table, subst_scaleData]

/-- Apply the original carry's scaled pivot entry to the pivot row
after the completed unscaled carrying operations. -/
def scaledCarryTable (P C A a m c : PTm k) : PTm k :=
  let B := carryShearPrefix P C A a m c m
  let p := choosePivot P C (sourceColumn A m c) m
  let K := cell (carryColumn P C A a m c) p p
  scaleResidueRow P C B K m p

ipra_subst scaledCarryTable
  [subst_scaleResidueRow, subst_carryShearPrefix, subst_choosePivot, subst_sourceColumn, subst_carryColumn, subst_cell]

private theorem scale_residue_row_cell (P C B K m p i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (scaleResidueRow P C B K m p) i j ≐ scaleCell P C B K p i j := by
  refine (table_lookup scaleBody m m (scaleData P C B K p) i j hi hj).eqTrans ?_
  simp only [scaleBody, subst_scaleCell, subst_field, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (scaleCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [field_at P C B K p 0, field_at P C B K p 1, field_at P C B K p 2, field_at P C B K p 3,
      field_at P C B K p 4, .eqRefl i, .eqRefl j]

theorem scale_residue_row_other_at (P C B K m p i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ p)) :
    Γ ⊢[PRAAx] cell (scaleResidueRow P C B K m p) i j ≐ cell B i j :=
  (scale_residue_row_cell P C B K m p i j hi hj).eqTrans (sel_zero (eqb_of_ne hne))

theorem scale_residue_row_pivot_at (P C B K m p i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (he : Γ ⊢[PRAAx] i ≐ p) :
    Γ ⊢[PRAAx] cell (scaleResidueRow P C B K m p) i j ≐
      productVector (modulus P) (productTable P C) (width P) K (cell B i j) :=
  (scale_residue_row_cell P C B K m p i j hi hj).eqTrans (sel_one (eqb_of_eq he))

private theorem scaled_carry_cell (P C A a m c i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    let B := carryShearPrefix P C A a m c m
    let p := choosePivot P C (sourceColumn A m c) m
    let K := cell (carryColumn P C A a m c) p p
    Γ ⊢[PRAAx] cell (scaledCarryTable P C A a m c) i j ≐ scaleCell P C B K p i j :=
  scale_residue_row_cell P C _ _ m _ i j hi hj

theorem scaled_carry_nonpivot_at (P C A a m c i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (i ≐ choosePivot P C (sourceColumn A m c) m)) :
    Γ ⊢[PRAAx] cell (scaledCarryTable P C A a m c) i j ≐ cell (carryShearPrefix P C A a m c m) i j :=
  (scaled_carry_cell P C A a m c i j hi hj).eqTrans (sel_zero (eqb_of_ne hne))

private theorem scaled_carry_factor_at (P C A a m c i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hp : Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn A m c) m) m)
    (he : Γ ⊢[PRAAx] i ≐ choosePivot P C (sourceColumn A m c) m) :
    Γ ⊢[PRAAx] cell (scaledCarryTable P C A a m c) i j ≐
      productVector (modulus P) (productTable P C) (width P) (scaledUnit P a)
        (cell (carryShearPrefix P C A a m c m) i j) := by
  let p := choosePivot P C (sourceColumn A m c) m
  let K := cell (carryColumn P C A a m c) p p
  let B := carryShearPrefix P C A a m c m
  have scalar : Γ ⊢[PRAAx] K ≐ scaledUnit P a := pivot_diagonal_at P C (sourceColumn A m c) a p m hp
  refine (scaled_carry_cell P C A a m c i j hi hj).eqTrans ((sel_one (eqb_of_eq he)).eqTrans ?_)
  change Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) K (cell B i j) ≐ _
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl (modulus P), .eqRefl (productTable P C), .eqRefl (width P), scalar, .eqRefl (cell B i j)]

/-- Both the scaled pivot row and every sheared row have canonical
residue coordinates, without a reduction premise on the input matrix. -/
theorem scaled_carry_coordinate_reduced (P C A a m c i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hl : Γ ⊢[PRAAx] lt l (width P))
    (hp : Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn A m c) m) m) :
    Γ ⊢[PRAAx] lt (entry (cell (scaledCarryTable P C A a m c) i j) l) (modulus P) := by
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let p := choosePivot P C (sourceColumn A m c) m
  let B := carryShearPrefix P C A a m c m
  refine .orE (eq_or_ne i p) ?_ ?_
  · let K := scaledUnit P a
    let X := cell B i j
    have scale := scaled_carry_factor_at P C A a m c i j hi.wk hj.wk hp.wk Prf.hyp0
    have read := (entry_congr scale (.eqRefl l)).eqTrans (product_vector_at Q T d K X l hl.wk)
    exact lt_congr read.eqSymm (.eqRefl Q) (product_coordinate_lt Q T d K X l hq.wk)
  · let K := cell (carryColumn P C A a m c) i p
    let Y := productVector Q T d K (cell A p j)
    have scale := scaled_carry_nonpivot_at P C A a m c i j hi.wk hj.wk Prf.hyp0
    have shear := carry_shear_nonpivot_cell_at P C A a m c i j hp.wk hi.wk hj.wk Prf.hyp0
    have read := (entry_congr (scale.eqTrans shear) (.eqRefl l)).eqTrans
      (sum_vector_at Q d (cell A i j) Y l hl.wk)
    exact lt_congr read.eqSymm (.eqRefl Q) (rem_lt _ _ hq.wk)

/-- The chosen pivot row is multiplied by the original scalar at
each cell and each live residue coordinate. -/
theorem monic_scaled_carry_pivot_at (q D F S A a m c j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hj : Γ ⊢[PRAAx] lt j m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A m c) m
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (scaledCarryTable P C A a m c) p j) l ≐
      rem (a * entry (cell A p j) l) (modulus P)) := by
  intro C P p hp hl
  let B := carryShearPrefix P C A a m c m
  have original : Γ ⊢[PRAAx] cell B p j ≐ cell A p j := carry_shear_pivot_cell_at P C A a m c j hp hj
  have read : Γ ⊢[PRAAx] cell (scaledCarryTable P C A a m c) p j ≐
      productVector (modulus P) (productTable P C) (width P) (scaledUnit P a) (cell A p j) := by
    refine (scaled_carry_factor_at P C A a m c p j hp hj hp (.eqRefl p)).eqTrans ?_
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl (modulus P), .eqRefl (productTable P C), .eqRefl (width P), .eqRefl (scaledUnit P a), original]
  have pos : Γ ⊢[PRAAx] le one (modulus P) := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have certified := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  exact (entry_congr read (.eqRefl l)).eqTrans (scaled_unit_times_vector_at P C a (cell A p j) l pos certified hl)

/-- The complete literal carrying action reads as the original
selected-pivot coordinate update on the entire chosen source column. -/
theorem monic_scaled_carry_source_column_at (q D F S A a m c i l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i m) (hc : Γ ⊢[PRAAx] lt c m) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Z := sourceColumn A m c
    let p := choosePivot P C Z m
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (scaledCarryTable P C A a m c) i c) l ≐ updatedCoordinate P C Z a p i l) := by
  intro C P Z p hp hl
  let M := scaledCarryTable P C A a m c
  have pos : Γ ⊢[PRAAx] le one (modulus P) := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  refine .orE (eq_or_ne i p) ?_ ?_
  · have same : (i ≐ p) :: Γ ⊢[PRAAx] entry (cell M i c) l ≐ entry (cell M p c) l :=
      entry_congr (entry_congr (entry_congr (.eqRefl M) Prf.hyp0) (.eqRefl c)) (.eqRefl l)
    have atPivot := monic_scaled_carry_pivot_at q D F S A a m c c l hq hD hF hc hp hl
    have source := source_column_at A m c p hp
    have eq := congrAp2 remF (congrMul (.eqRefl a) (entry_congr source.eqSymm (.eqRefl l))) (.eqRefl (modulus P))
    exact same.eqTrans (atPivot.wk.eqTrans (eq.wk.eqTrans (sel_one (eqb_of_eq Prf.hyp0)).eqSymm))
  · have same := scaled_carry_nonpivot_at P C A a m c i c hi.wk hc.wk
      (Prf.hyp0 : neg (i ≐ p) :: Γ ⊢[PRAAx] neg (i ≐ p))
    have clear := monic_carry_shear_source_column_zero q D F S A a m c i l hq.wk hD.wk hi.wk hc.wk hp.wk Prf.hyp0 hl.wk
    exact (entry_congr same (.eqRefl l)).eqTrans (clear.eqTrans
      (chosen_pivot_clears_column P C A a m c i l pos.wk hp.wk hi.wk hl.wk Prf.hyp0).eqSymm)

private theorem scaled_row_factor_at (P C B K m p s j : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hj : Γ ⊢[PRAAx] lt j m) :
    let w := wordCode m s
    let t := preimage m w p
    let G := scaleResidueRow P C B K m p
    let X := inst2 factorBody j (factorData G m w)
    let Y := inst2 factorBody j (factorData B m w)
    Γ ⊢[PRAAx] (((j ≐ t) ⟶ X ≐ productVector (modulus P) (productTable P C) (width P) K Y) ⋏
      (neg (j ≐ t) ⟶ X ≐ Y)) := by
  let w := wordCode m s
  let t := preimage m w p
  let G := scaleResidueRow P C B K m p
  let r := digit m w j
  have valid := (checker_reflection m w).iffMpr (retained_valid m s hs)
  have found := preimage_spec m w p (retained_bound m s hs) valid hp
  have live := digit_bound m w j hj
  have after : Γ ⊢[PRAAx] inst2 factorBody j (factorData G m w) ≐ cell G r j :=
    factor_body_at G m w j
  have before : Γ ⊢[PRAAx] inst2 factorBody j (factorData B m w) ≐ cell B r j :=
    factor_body_at B m w j
  refine .andI (.impI ?_) (.impI ?_)
  · have hit : (j ≐ t) :: Γ ⊢[PRAAx] r ≐ p :=
      (digit_congr (.eqRefl m) (.eqRefl w) Prf.hyp0).eqTrans found.andE₂.wk
    refine after.wk.eqTrans ((scale_residue_row_pivot_at P C B K m p r j live.wk hj.wk hit).eqTrans ?_)
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl (modulus P), .eqRefl (productTable P C), .eqRefl (width P), .eqRefl K, before.wk.eqSymm]
  · have away : neg (j ≐ t) :: Γ ⊢[PRAAx] neg (r ≐ p) := .impI (.impE Prf.hyp0.wk
      (digit_injective m w j t valid.wk.wk hj.wk.wk found.andE₁.wk.wk (Prf.hyp0.eqTrans found.andE₂.eqSymm.wk.wk)))
    exact after.wk.eqTrans ((scale_residue_row_other_at P C B K m p r j live.wk hj.wk away).eqTrans before.wk.eqSymm)

private theorem monic_scaled_row_product_coordinate (q D F S U B a m p s l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hs : Γ ⊢[PRAAx] lt s (count m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let G := scaleResidueRow P C B (scaledUnit P a) m p
    let term M := productTerm (modulus P) (productTable P C) (width P) U M m s
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (term G) l ≐ rem (a * entry (term B) l) (modulus P)) := by
  intro C P G term hp hl
  let w := wordCode m s
  let t := preimage m w p
  have found := preimage_spec m w p (retained_bound m s hs)
    ((checker_reflection m w).iffMpr (retained_valid m s hs)) hp
  have scale := monic_raw_product_fold_one_factor_scale factorBody factorBody q D F S U m t (scaledUnit P a)
    (factorData G m w) (factorData B m w) hq hD hF found.andE₁ (.allI (.impI (by
      let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
      let m' := Syn.shift m
      let s' := Syn.shift s
      let P' := Syn.shift P
      let C' := Syn.shift C
      let B' := Syn.shift B
      let a' := Syn.shift a
      let p' := Syn.shift p
      have hs' : Δ ⊢[PRAAx] lt s' (count m') := by
        simpa only [Δ, s', m', Syn.shift, subst_count] using (Order.shift_lt hs).wk
      have hp' : Δ ⊢[PRAAx] lt p' m' := (Order.shift_lt hp).wk
      have result := scaled_row_factor_at P' C' B' (scaledUnit P' a') m' p' s' (var 0) hp' hs' Prf.hyp0
      simpa only [Δ, t, w, G, P', C', B', a', p', m', s', Syn.shift, subst_preimage,
        subst_wordCode, subst_scaleResidueRow, subst_factorData,
        scaledUnit, modulus, width, subst_fstT, subst_sndT, HeckeColengthPackedMinor.subst_augmentedCell,
        subst_productTable, ConciseIPRA.PTm.subst_zero] using result)))
  have pos : Γ ⊢[PRAAx] le one (modulus P) := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  exact (entry_congr scale (.eqRefl l)).eqTrans (scaled_unit_times_vector_at P C a (term B) l pos cert hl)

/-- Scaling one residue row by a packet scalar scales the determinant by that scalar. -/
theorem monic_scaled_residue_row_determinant_at (q D F S U B a m p l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let det M := residueDeterminant (modulus P) (productTable P C) (width P) U M m
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (det (scaleResidueRow P C B (scaledUnit P a) m p)) l ≐ rem (a * entry (det B) l) (modulus P)) := by
  intro C P det hp hl
  let G := scaleResidueRow P C B (scaledUnit P a) m p
  have pos : Γ ⊢[PRAAx] le one (modulus P) := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  refine residue_determinant_scale_terms_at (modulus P) (productTable P C) (width P) U G B m l a pos hl ?_
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let m' := Syn.shift m
  let B' := Syn.shift B
  let p' := Syn.shift p
  let l' := Syn.shift l
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  have hs' : Δ ⊢[PRAAx] lt (var 0) (count m') := by
    simpa only [Δ, m', Syn.shift, subst_count] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (count m)))
  have hp' : Δ ⊢[PRAAx] lt p' m' := (Order.shift_lt hp).wk
  have hl' : Δ ⊢[PRAAx] lt l' (width P') := by
    simpa only [Δ, P', C', P, C, q', D', F', S', l', width, Syn.shift, subst_rawPacketFromTensor,
      subst_monicProductWord, subst_fstT, subst_sndT] using (Order.shift_lt hl).wk
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [Δ, q', D', F', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have result := monic_scaled_row_product_coordinate q' D' F' S' (Syn.shift U) B' (Syn.shift a) m' p' (var 0) l'
    (shift_two_le hq).wk (Order.shift_one_le hD).wk hF' hs' hp' hl'
  simpa only [Δ, G, P', C', P, C, q', D', F', S', B', m', p', l', modulus, width, Syn.shift,
    subst_rawPacketFromTensor, subst_monicProductWord, subst_scaleResidueRow, scaledUnit, HeckeColengthPackedMinor.subst_augmentedCell, ConciseIPRA.PTm.subst_zero,
    subst_productTable, subst_fstT, subst_sndT] using result

/-- The full chosen carrying action, including the literal diagonal
pivot entry, scales the original residue determinant by the original scalar. -/
theorem monic_scaled_carry_determinant_at (q D F S U A a m c l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A m c) m
    let det M := residueDeterminant (modulus P) (productTable P C) (width P) U M m
    (Γ ⊢[PRAAx] lt p m) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (det (scaledCarryTable P C A a m c)) l ≐ rem (a * entry (det A) l) (modulus P)) := by
  intro C P p det hp hl
  let B := carryShearPrefix P C A a m c m
  let M := carryColumn P C A a m c
  let V := scaleResidueRow P C B (scaledUnit P a) m p
  have scalar : Γ ⊢[PRAAx] cell M p p ≐ scaledUnit P a := pivot_diagonal_at P C (sourceColumn A m c) a p m hp
  have scale : Γ ⊢[PRAAx] scaledCarryTable P C A a m c ≐ V := by
    change Γ ⊢[PRAAx] scaleResidueRow P C B (cell M p p) m p ≐ scaleResidueRow P C B (scaledUnit P a) m p
    ipra_congr (scaleResidueRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl P, .eqRefl C, .eqRefl B, scalar, .eqRefl m, .eqRefl p]
  have transport : Γ ⊢[PRAAx] det (scaledCarryTable P C A a m c) ≐ det V := by
    unfold det
    ipra_congr (residueDeterminant (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl (modulus P), .eqRefl (productTable P C), .eqRefl (width P), .eqRefl U, scale, .eqRefl m]
  have scaled := monic_scaled_residue_row_determinant_at q D F S U B a m p l hq hD hF hp hl
  have shear := monic_carry_prefix_preserves_determinant q D F S U A a m c m l hq hD hF (le_refl m) hp hl
  exact (entry_congr transport (.eqRefl l)).eqTrans (scaled.eqTrans
    (congrAp2 remF (congrMul (.eqRefl a) shear) (.eqRefl (modulus P))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryScale
