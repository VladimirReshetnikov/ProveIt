import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthPivotSelection
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthProportionalRows

/-!
# The determinant of one row addition in the selected Hecke carry

The coefficient is read from the selected carrying matrix. Its product
with the original pivot row supplies the correction. Row linearity
splits the determinant of the updated matrix into the original
determinant and the determinant using the correction row.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryShear

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix
  (sourceColumn unitVector rowQuotient negativeWord pivot_column_at)
open HeckeColengthPivotSelection (choosePivot carryColumn)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueDeterminant
  (factorAddition rowAddition residueDeterminant residue_determinant_row_add_at residue_determinant_coordinate_reduced)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthProportionalRows (proportionalRows monic_determinant_zero_of_proportional_rows)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def updateCell (q T D A K r p b i j : PTm k) : PTm k :=
  let correction := productVector q T D K (cell A p j)
  sel (eqb i r) (sel b (sumVector q D (cell A i j) correction) correction) (cell A i j)

ipra_subst updateCell [sel, subst_eqb, subst_productVector, subst_sumVector, subst_cell]

private def updateData (q T D A K r p b : PTm k) : PTm k :=
  pairT (pairT q (pairT T D)) (pairT (pairT A K) (pairT r (pairT p b)))

ipra_subst updateData [subst_pairT]

private def updateBody : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  let rpb := sndT y
  let pb := sndT rpb
  updateCell (fstT x) (fstT (sndT x)) (sndT (sndT x)) (fstT (fstT y)) (sndT (fstT y))
    (fstT rpb) (fstT pb) (sndT pb) (var 0) (var 1)

private def updateMatrix (q T D A K n r p b : PTm k) : PTm k :=
  table updateBody n n (updateData q T D A K r p b)

ipra_subst updateMatrix [subst_table, subst_updateData]

/-- Add the source row `p` multiplied on the left by `K` to
row `r`, through the same residue tensor as the determinant. -/
abbrev shearedRow (q T D A K n r p : PTm k) : PTm k := updateMatrix q T D A K n r p one

ipra_subst shearedRow [subst_updateMatrix, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- Replace row `r` with the source row multiplied by the same
coefficient, leaving all other rows as in the original matrix. -/
abbrev rowCorrection (q T D A K n r p : PTm k) : PTm k := updateMatrix q T D A K n r p zero

private theorem update_at (q T D A K n r p b i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (updateMatrix q T D A K n r p b) i j ≐ updateCell q T D A K r p b i j := by
  refine (table_lookup updateBody n n (updateData q T D A K r p b) i j hi hj).eqTrans ?_
  simp only [updateBody, updateData, subst_updateCell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have x := fst_pair (Γ := Γ) (pairT q (pairT T D)) (pairT (pairT A K) (pairT r (pairT p b)))
  have y := snd_pair (Γ := Γ) (pairT q (pairT T D)) (pairT (pairT A K) (pairT r (pairT p b)))
  have td := x.sndE
  have ak := y.fstE
  have rpb := y.sndE
  have pb := rpb.sndE
  ipra_congr (updateCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) : PTm 10)
    with [x.fstE, td.fstE, td.sndE, ak.fstE, ak.sndE, rpb.fstE, pb.fstE, pb.sndE, .eqRefl i, .eqRefl j]

/-- Read the new target cell of the exact single shear. -/
theorem sheared_row_target_at (q T D A K n r p c : PTm k)
    (hr : Γ ⊢[PRAAx] lt r n) (hc : Γ ⊢[PRAAx] lt c n) :
    Γ ⊢[PRAAx] cell (shearedRow q T D A K n r p) r c ≐
      sumVector q D (cell A r c) (productVector q T D K (cell A p c)) :=
  (update_at q T D A K n r p one r c hr hc).eqTrans
    ((sel_one (eqb_of_eq (.eqRefl r))).eqTrans (sel_one (.eqRefl one)))

/-- Every other row of a single shear retains its original cells. -/
theorem sheared_row_other_at (q T D A K n r p i c : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hc : Γ ⊢[PRAAx] lt c n) (hne : Γ ⊢[PRAAx] neg (i ≐ r)) :
    Γ ⊢[PRAAx] cell (shearedRow q T D A K n r p) i c ≐ cell A i c :=
  (update_at q T D A K n r p one i c hi hc).eqTrans (sel_zero (eqb_of_ne hne))

private theorem update_factor_addition (q T D A K n r p i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] factorAddition q D r i (cell (shearedRow q T D A K n r p) i j)
      (cell A i j) (cell (rowCorrection q T D A K n r p) i j) := by
  let G := productVector q T D K (cell A p j)
  let S := sumVector q D (cell A i j) G
  have hs := update_at q T D A K n r p one i j hi hj
  have hb := update_at q T D A K n r p zero i j hi hj
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ := (i ≐ r) :: Γ
    have hit : Δ ⊢[PRAAx] eqb i r ≐ one := eqb_of_eq Prf.hyp0
    have atSum : Δ ⊢[PRAAx] cell (shearedRow q T D A K n r p) i j ≐ S :=
      hs.wk.eqTrans ((sel_one hit).eqTrans (sel_one (.eqRefl one)))
    have atCorrection : Δ ⊢[PRAAx] cell (rowCorrection q T D A K n r p) i j ≐ G :=
      hb.wk.eqTrans ((sel_one hit).eqTrans (sel_zero (.eqRefl zero)))
    refine atSum.eqTrans ?_
    unfold S
    ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q, .eqRefl D, .eqRefl (cell A i j), atCorrection.eqSymm]
  · have miss : neg (i ≐ r) :: Γ ⊢[PRAAx] eqb i r ≐ zero := eqb_of_ne Prf.hyp0
    have unchanged := hs.wk.eqTrans (sel_zero miss)
    exact .andI unchanged (unchanged.eqTrans (hb.wk.eqTrans (sel_zero miss)).eqSymm)

private theorem update_addition (q T D A K n r p : PTm k) :
    Γ ⊢[PRAAx] rowAddition q D (shearedRow q T D A K n r p) A (rowCorrection q T D A K n r p) n r := by
  refine .allI (.impI (.allI (.impI ?_)))
  let Δ := lt (var 0) (Syn.shift n) :: Γ.map Fm.shift
  let Λ := lt (var 0) (Syn.shift (Syn.shift n)) :: Δ.map Fm.shift
  let sh (t : PTm k) : PTm (k+2) := Syn.shift (Syn.shift t)
  let i : PTm (k+2) := Syn.shift (var 0)
  have hi : Λ ⊢[PRAAx] lt i (sh n) := by
    simpa only [Λ, Δ, i, sh, Fm.shift, Syn.shift, subst_lt] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift n)).shift.wk
  have hj : Λ ⊢[PRAAx] lt (var 0) (sh n) := Prf.hyp0
  simpa only [Λ, Δ, sh, i, shearedRow, rowCorrection, Syn.shift, subst_updateMatrix,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
    update_factor_addition (sh q) (sh T) (sh D) (sh A) (sh K) (sh n) (sh r) (sh p) i (var 0) hi hj

/-- The actual coefficient of the nonpivot row in the chosen carry
is the negative quotient word. -/
theorem chosen_carry_shear_coefficient (P C A a n c r : PTm k)
    (hr : Γ ⊢[PRAAx] lt r n)
    (hp : Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn A n c) n) n)
    (hne : Γ ⊢[PRAAx] neg (r ≐ choosePivot P C (sourceColumn A n c) n)) :
    let F := sourceColumn A n c
    let p := choosePivot P C F n
    Γ ⊢[PRAAx] cell (carryColumn P C A a n c) r p ≐ negativeWord P (rowQuotient P C F p r) :=
  pivot_column_at P C (sourceColumn A n c) a (choosePivot P C (sourceColumn A n c) n) n r hp hr hne

/-- On the literal selected carry coefficient, the determinant of one
nonpivot row addition splits off the same row correction. -/
theorem chosen_carry_shear_determinant_at (P C A a n c r l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) (hr : Γ ⊢[PRAAx] lt r n) :
    let q := modulus P
    let T := productTable P C
    let D := width P
    let p := choosePivot P C (sourceColumn A n c) n
    let K := cell (carryColumn P C A a n c) r p
    let det M := residueDeterminant q T D (unitVector P) M n
    Γ ⊢[PRAAx] entry (det (shearedRow q T D A K n r p)) l ≐
      rem (entry (det A) l + entry (det (rowCorrection q T D A K n r p)) l) q := by
  let q := modulus P
  let T := productTable P C
  let D := width P
  let p := choosePivot P C (sourceColumn A n c) n
  let K := cell (carryColumn P C A a n c) r p
  exact residue_determinant_row_add_at q T D (unitVector P) _ A _ n r l hq hl hr
    (update_addition q T D A K n r p)

/-- In the correction table the updated row is the stated multiple
of the unchanged pivot row. -/
theorem row_correction_proportional (q T D A K n r p : PTm k)
    (hr : Γ ⊢[PRAAx] lt r n) (hp : Γ ⊢[PRAAx] lt p n) (hne : Γ ⊢[PRAAx] neg (r ≐ p)) :
    Γ ⊢[PRAAx] proportionalRows q T D K (rowCorrection q T D A K n r p) n r p := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift n) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let K' := Syn.shift K
  let A' := Syn.shift A
  let n' := Syn.shift n
  let r' := Syn.shift r
  let p' := Syn.shift p
  let B := rowCorrection q' T' D' A' K' n' r' p'
  let c : PTm (k+1) := var 0
  have hc : Δ ⊢[PRAAx] lt c n' := Prf.hyp0
  have hne' : Δ ⊢[PRAAx] neg (p' ≐ r') := by
    simpa only [Δ, p', r', Fm.shift, Syn.shift, subst_neg, Fm.subst_eq] using (Order.ne_symm hne).shift.wk
  have target : Δ ⊢[PRAAx] cell B r' c ≐ productVector q' T' D' K' (cell A' p' c) :=
    (update_at q' T' D' A' K' n' r' p' zero r' c (Order.shift_lt hr).wk hc).eqTrans
      ((sel_one (eqb_of_eq (.eqRefl r'))).eqTrans (sel_zero (.eqRefl zero)))
  have source : Δ ⊢[PRAAx] cell B p' c ≐ cell A' p' c :=
    (update_at q' T' D' A' K' n' r' p' zero p' c (Order.shift_lt hp).wk hc).eqTrans (sel_zero (eqb_of_ne hne'))
  have scale : Δ ⊢[PRAAx] productVector q' T' D' K' (cell A' p' c) ≐ productVector q' T' D' K' (cell B p' c) := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q', .eqRefl T', .eqRefl D', .eqRefl K', source.eqSymm]
  simpa only [Δ, B, q', T', D', K', A', n', r', p', c, rowCorrection, Syn.shift, subst_updateMatrix,
    ConciseIPRA.PTm.subst_zero] using target.eqTrans scale

/-- Preserve the determinant under one exact shear with a fixed
multiplier, including a multiplier read from an earlier table. -/
theorem monic_carry_shear_preserves_determinant (q D F S U A K n r p l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r n) (hp : Γ ⊢[PRAAx] lt p n) (hne : Γ ⊢[PRAAx] neg (r ≐ p)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    let det M := residueDeterminant q₀ T D₀ U M n
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] entry (det (shearedRow q₀ T D₀ A K n r p)) l ≐ entry (det A) l) := by
  intro C P q₀ T D₀ det hl
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hq₀ : Γ ⊢[PRAAx] le one q₀ := le_congr (.eqRefl one) fields.andE₁.eqSymm (le_trans le_one_two hq)
  have vanishes := monic_determinant_zero_of_proportional_rows q D F S U K
    (rowCorrection q₀ T D₀ A K n r p) n r p l hq hD hF hr hp hne hl
    (row_correction_proportional q₀ T D₀ A K n r p hr hp hne)
  have split := residue_determinant_row_add_at q₀ T D₀ U
    (shearedRow q₀ T D₀ A K n r p) A (rowCorrection q₀ T D₀ A K n r p) n r l hq₀ hl hr
    (update_addition q₀ T D₀ A K n r p)
  have reduced := residue_determinant_coordinate_reduced q₀ T D₀ U A n l hq₀ hl
  exact split.eqTrans ((congrAp2 remF ((congrAdd (.eqRefl (entry (det A) l)) vanishes).eqTrans (add_zero _))
    (.eqRefl q₀)).eqTrans reduced)

/-- The original chosen nonpivot shear preserves the determinant
coordinate for the generated monic residue tensor. -/
theorem chosen_monic_carry_shear_preserves_determinant (q D F S A a n c r l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    let p := choosePivot P C (sourceColumn A n c) n
    let K := cell (carryColumn P C A a n c) r p
    let det M := residueDeterminant q₀ T D₀ (unitVector P) M n
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] neg (r ≐ p)) →
    (Γ ⊢[PRAAx] entry (det (shearedRow q₀ T D₀ A K n r p)) l ≐ entry (det A) l) := by
  intro C P q₀ T D₀ p K det hl hp hne
  exact monic_carry_shear_preserves_determinant q D F S (unitVector P) A K n r p l hq hD hF hr hp hne hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryShear
