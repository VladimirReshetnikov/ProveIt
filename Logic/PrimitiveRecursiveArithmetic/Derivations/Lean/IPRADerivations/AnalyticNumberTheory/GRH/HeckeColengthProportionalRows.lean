import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthMonicFoldScale
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueRowMovement

/-!
# Proportional rows in the original monic residue determinant

For each retained permutation, the scaled row is selected exactly
once. Extracting the scalar leaves the product of the table in
which that row is an exact copy of the source row.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthProportionalRows

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count subst_count digit retained_valid digit_bound retained_bound checker_reflection)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (preimage subst_preimage preimage_spec digit_injective)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthMonicFoldScale (monic_raw_product_fold_one_factor_scale)
open HeckeColengthResidueDeterminant
  (factorData subst_factorData factorBody factor_body_at productTerm subst_productTerm residueDeterminant)
open HeckeColengthResidueRowPair
  (equalResidueRows subst_equalResidueRows adjacent_equal_row_product_pair rowSwapRank
    row_swap_rank_bound residue_determinant_zero_of_adjacent_paired_products)
open HeckeColengthResidueRowMovement (moveResidueRow subst_moveResidueRow move_residue_row_cells move_residue_row_zero_iff)

set_option autoImplicit false
set_option maxHeartbeats 630000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The target row is the same residue multiple of the source row
in every live column. -/
def proportionalRows (q T D K A m r p : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift A) (Syn.shift r) (var 0) ≐
    productVector (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift K)
      (cell (Syn.shift A) (Syn.shift p) (var 0)))

ipra_subst proportionalRows [subst_cell, subst_productVector, Syn.subst_shift, Syn.shift_subst]

private def copyBody : PTm 3 :=
  let A := fstT (var 2)
  let rp := sndT (var 2)
  cell A (sel (eqb (var 0) (fstT rp)) (sndT rp) (var 0)) (var 1)

private def copyResidueRow (A m r p : PTm k) : PTm k := table copyBody m m (pairT A (pairT r p))

ipra_subst copyResidueRow [subst_table, subst_pairT]

private theorem cell_row_congr (A c : PTm k) {i j : PTm k} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell A i c ≐ cell A j c :=
  entry_congr (entry_congr (.eqRefl A) h) (.eqRefl c)

private theorem product_right_congr (q T D K : PTm k) {A B : PTm k} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] productVector q T D K A ≐ productVector q T D K B := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q, .eqRefl T, .eqRefl D, .eqRefl K, h]

private theorem copy_residue_cell (A m r p i c : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] cell (copyResidueRow A m r p) i c ≐ cell A (sel (eqb i r) p i) c := by
  refine (table_lookup copyBody m m (pairT A (pairT r p)) i c hi hc).eqTrans ?_
  simp only [copyBody, sel, subst_cell, subst_fstT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have rp := snd_pair (Γ := Γ) A (pairT r p)
  ipra_congr (cell (var 0) (sel (eqb (var 1) (var 2)) (var 3) (var 1)) (var 4) : PTm 5)
    with [fst_pair A (pairT r p), .eqRefl i, rp.fstE, rp.sndE, .eqRefl c]

private theorem proportional_at (q T D K A m r p c : PTm k)
    (h : Γ ⊢[PRAAx] proportionalRows q T D K A m r p) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] cell A r c ≐ productVector q T D K (cell A p c) := by
  have atColumn : Γ ⊢[PRAAx] lt c m ⟶ cell A r c ≐ productVector q T D K (cell A p c) := by
    ipra_simpa_inst [proportionalRows, Fm.subst_imp, Fm.subst_eq, subst_productVector, subst_lt, subst_cell] using
      Prf.allE c h
  exact atColumn.impE hc

private theorem copied_factor_scale (q T D K A m r p s c : PTm k)
    (agree : Γ ⊢[PRAAx] proportionalRows q T D K A m r p)
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) :
    let w := wordCode m s
    let j := preimage m w r
    let a := inst2 factorBody c (factorData A m w)
    let b := inst2 factorBody c (factorData (copyResidueRow A m r p) m w)
    Γ ⊢[PRAAx] (((c ≐ j) ⟶ a ≐ productVector q T D K b) ⋏ (neg (c ≐ j) ⟶ a ≐ b)) := by
  let w := wordCode m s
  let j := preimage m w r
  let i := digit m w c
  let B := copyResidueRow A m r p
  have valid := (checker_reflection m w).iffMpr (retained_valid m s hs)
  have found := preimage_spec m w r (retained_bound m s hs) valid hr
  have a := factor_body_at (Γ := Γ) A m w c
  have b := (factor_body_at (Γ := Γ) B m w c).eqTrans (copy_residue_cell A m r p i c (digit_bound m w c hc) hc)
  refine .andI (.impI ?_) (.impI ?_)
  · have hit : (c ≐ j) :: Γ ⊢[PRAAx] i ≐ r :=
      (digit_congr (.eqRefl m) (.eqRefl w) Prf.hyp0).eqTrans found.andE₂.wk
    have unchanged : (c ≐ j) :: Γ ⊢[PRAAx] cell A (sel (eqb i r) p i) c ≐ cell A p c :=
      cell_row_congr A c (sel_one (eqb_of_eq hit))
    exact a.wk.eqTrans ((cell_row_congr A c hit).eqTrans ((proportional_at q T D K A m r p c agree hc).wk.eqTrans
      (product_right_congr q T D K (b.wk.eqTrans unchanged).eqSymm)))
  · have away : neg (c ≐ j) :: Γ ⊢[PRAAx] neg (i ≐ r) := by
      refine .impI (.impE Prf.hyp0.wk ?_)
      exact digit_injective m w c j valid.wk.wk hc.wk.wk found.andE₁.wk.wk
        (Prf.hyp0.eqTrans found.andE₂.eqSymm.wk.wk)
    exact a.wk.eqTrans ((b.wk.eqTrans (cell_row_congr A c (sel_zero (eqb_of_ne away)))).eqSymm)

/-- Extract the identical multiplier from every retained product of a
proportional-row table. The product left inside uses the copied row. -/
private theorem monic_proportional_row_product (q D F S U K A m r p s : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hs : Γ ⊢[PRAAx] lt s (count m)) (hr : Γ ⊢[PRAAx] lt r m) :
    let tensor := monicProductWord q D F
    let P := rawPacketFromTensor q D tensor S
    let q₀ := modulus P
    let T := productTable P tensor
    let D₀ := width P
    (Γ ⊢[PRAAx] proportionalRows q₀ T D₀ K A m r p) →
    (Γ ⊢[PRAAx] productTerm q₀ T D₀ U A m s ≐
      productVector q₀ T D₀ K (productTerm q₀ T D₀ U (copyResidueRow A m r p) m s)) := by
  intro tensor P q₀ T D₀ agree
  let w := wordCode m s
  let j := preimage m w r
  have found := preimage_spec m w r (retained_bound m s hs)
    ((checker_reflection m w).iffMpr (retained_valid m s hs)) hr
  refine monic_raw_product_fold_one_factor_scale factorBody factorBody q D F S U m j K (factorData A m w)
    (factorData (copyResidueRow A m r p) m w) hq hD hF found.andE₁ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let m' := Syn.shift m
  let r' := Syn.shift r
  let p' := Syn.shift p
  let s' := Syn.shift s
  have hs' : Δ ⊢[PRAAx] lt s' (count m') := by
    simpa only [Δ, s', m', Fm.shift, Syn.shift, subst_lt, subst_count] using hs.shift.wk
  have hr' : Δ ⊢[PRAAx] lt r' m' := (Order.shift_lt hr).wk
  have agree' : Δ ⊢[PRAAx] proportionalRows (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀)
      (Syn.shift K) (Syn.shift A) m' r' p' := by
    simpa only [Δ, m', r', p', Fm.shift, Syn.shift, subst_proportionalRows] using agree.shift.wk
  simpa only [Δ, m', r', p', s', j, w, Syn.shift, subst_preimage, subst_wordCode, subst_factorData, subst_copyResidueRow]
    using copied_factor_scale (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) (Syn.shift K) (Syn.shift A)
      m' r' p' s' (var 0) agree' hs' hr' Prf.hyp0

private theorem copied_rows_equal_at (A m r p c : PTm k)
    (hr : Γ ⊢[PRAAx] lt r m) (hp : Γ ⊢[PRAAx] lt p m) (hc : Γ ⊢[PRAAx] lt c m)
    (hne : Γ ⊢[PRAAx] neg (r ≐ p)) :
    Γ ⊢[PRAAx] cell (copyResidueRow A m r p) r c ≐ cell (copyResidueRow A m r p) p c := by
  have left := (copy_residue_cell A m r p r c hr hc).eqTrans (cell_row_congr A c (sel_one (eqb_of_eq (.eqRefl r))))
  have right := (copy_residue_cell A m r p p c hp hc).eqTrans
    (cell_row_congr A c (sel_zero (eqb_of_ne (Order.ne_symm hne))))
  exact left.eqTrans right.eqSymm

private theorem copied_adjacent_rows (A m r p j : PTm k)
    (hr : Γ ⊢[PRAAx] lt r m) (hp : Γ ⊢[PRAAx] lt p m) (hne : Γ ⊢[PRAAx] neg (r ≐ p))
    (adjacent : Γ ⊢[PRAAx] ((r ≐ j) ⋏ (p ≐ succ j)) ⋎ ((p ≐ j) ⋏ (r ≐ succ j))) :
    Γ ⊢[PRAAx] equalResidueRows (copyResidueRow A m r p) m j (succ j) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let m' := Syn.shift m
  let r' := Syn.shift r
  let p' := Syn.shift p
  let j' := Syn.shift j
  let c : PTm (k+1) := var 0
  let B' := copyResidueRow A' m' r' p'
  have hne' : Δ ⊢[PRAAx] neg (r' ≐ p') := by
    simpa only [Δ, r', p', Fm.shift, Fm.subst_eq, Syn.shift, subst_neg] using hne.shift.wk
  have ordered : Δ ⊢[PRAAx] ((r' ≐ j') ⋏ (p' ≐ succ j')) ⋎ ((p' ≐ j') ⋏ (r' ≐ succ j')) := by
    simpa only [Δ, r', p', j', Fm.shift, Fm.subst_or, Fm.subst_and, Fm.subst_eq, Syn.shift,
      ConciseIPRA.PTm.subst_succ] using adjacent.shift.wk
  have eq := copied_rows_equal_at A' m' r' p' c (Order.shift_lt hr).wk (Order.shift_lt hp).wk Prf.hyp0 hne'
  have same : Δ ⊢[PRAAx] cell B' j' c ≐ cell B' (succ j') c :=
    .orE ordered
      ((cell_row_congr B' c Prf.hyp0.andE₁.eqSymm).eqTrans
        (eq.wk.eqTrans (cell_row_congr B' c Prf.hyp0.andE₂)))
      ((cell_row_congr B' c Prf.hyp0.andE₁.eqSymm).eqTrans
        (eq.wk.eqSymm.eqTrans (cell_row_congr B' c Prf.hyp0.andE₂)))
  simpa only [Δ, B', A', m', r', p', j', c, Syn.shift, subst_copyResidueRow, ConciseIPRA.PTm.subst_succ] using same

/-- Opposite-parity terms cancel for adjacent proportional rows on the
generated monic tensor. The left factor is shared by the paired terms. -/
theorem monic_determinant_zero_of_adjacent_proportional_rows (q D F S U K A m r p j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r m) (hp : Γ ⊢[PRAAx] lt p m) (hj : Γ ⊢[PRAAx] lt (succ j) m)
    (hne : Γ ⊢[PRAAx] neg (r ≐ p))
    (adjacent : Γ ⊢[PRAAx] ((r ≐ j) ⋏ (p ≐ succ j)) ⋎ ((p ≐ j) ⋏ (r ≐ succ j))) :
    let tensor := monicProductWord q D F
    let P := rawPacketFromTensor q D tensor S
    let q₀ := modulus P
    let T := productTable P tensor
    let D₀ := width P
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] proportionalRows q₀ T D₀ K A m r p) →
    (Γ ⊢[PRAAx] entry (residueDeterminant q₀ T D₀ U A m) l ≐ zero) := by
  intro tensor P q₀ T D₀ hl agree
  let B := copyResidueRow A m r p
  have equal := copied_adjacent_rows A m r p j hr hp hne adjacent
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D tensor S
  have hq₀ : Γ ⊢[PRAAx] le one q₀ := le_congr (.eqRefl one) fields.andE₁.eqSymm (le_trans le_one_two hq)
  refine residue_determinant_zero_of_adjacent_paired_products q₀ T D₀ U A m j l hq₀ hl hj (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let U' := Syn.shift U
  let K' := Syn.shift K
  let A' := Syn.shift A
  let r' := Syn.shift r
  let p' := Syn.shift p
  let m' := Syn.shift m
  let j' := Syn.shift j
  let tensor' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' tensor' S'
  let q₀' := modulus P'
  let T' := productTable P' tensor'
  let D₀' := width P'
  let s : PTm (k+1) := var 0
  let t := rowSwapRank m' j' s
  let B' := copyResidueRow A' m' r' p'
  have hs : Δ ⊢[PRAAx] lt s (count m') := by
    simpa only [Δ, m', s, Syn.shift, subst_count] using (Prf.hyp0 : Δ ⊢[PRAAx] lt s (Syn.shift (count m)))
  have hj' : Δ ⊢[PRAAx] lt (succ j') m' := by
    simpa only [Δ, m', j', Fm.shift, Syn.shift, subst_lt, ConciseIPRA.PTm.subst_succ] using hj.shift.wk
  have hq' : Δ ⊢[PRAAx] le two q' := (shift_two_le hq).wk
  have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [Δ, q', D', F', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have hr' : Δ ⊢[PRAAx] lt r' m' := (Order.shift_lt hr).wk
  have agree' : Δ ⊢[PRAAx] proportionalRows q₀' T' D₀' K' A' m' r' p' := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_proportionalRows, tensor, P, q₀, T, D₀, q', D', F', S', U', K', A',
      r', p', m', tensor', P', q₀', T', D₀', modulus, width, subst_monicProductWord, subst_rawPacketFromTensor,
      subst_productTable, subst_fstT, subst_sndT] using agree.shift.wk
  have equal' : Δ ⊢[PRAAx] equalResidueRows B' m' j' (succ j') := by
    simpa only [Δ, B, B', A', r', p', m', j', Fm.shift, Syn.shift, subst_equalResidueRows, subst_copyResidueRow,
      ConciseIPRA.PTm.subst_succ] using equal.shift.wk
  have pair := adjacent_equal_row_product_pair q₀' T' D₀' U' B' m' j' s hs hj' equal'
  have scale (i : PTm (k+1)) (h : Δ ⊢[PRAAx] lt i (count m')) :=
    monic_proportional_row_product q' D' F' S' U' K' A' m' r' p' i hq' hD' hF' h hr' agree'
  have result := (scale t (row_swap_rank_bound m' j' s hs hj')).eqTrans
    ((product_right_congr q₀' T' D₀' K' pair).eqTrans (scale s hs).eqSymm)
  simpa only [Δ, t, s, Syn.shift, tensor, P, q₀, T, D₀, q', D', F', S', U', A', m', j', tensor', P', q₀', T', D₀',
    modulus, width, subst_monicProductWord, subst_rawPacketFromTensor, subst_productTable, subst_fstT, subst_sndT] using result

private theorem monic_determinant_zero_of_ordered_proportional_rows (q D F S U K A m i j l : PTm k)
    (reverse : Bool) (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j m) :
    let tensor := monicProductWord q D F
    let P := rawPacketFromTensor q D tensor S
    let q₀ := modulus P
    let T := productTable P tensor
    let D₀ := width P
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] proportionalRows q₀ T D₀ K A m (if reverse then j else i) (if reverse then i else j)) →
    (Γ ⊢[PRAAx] entry (residueDeterminant q₀ T D₀ U A m) l ≐ zero) := by
  intro tensor P q₀ T D₀ hl agree
  let N := monus j (succ i)
  let B := moveResidueRow A m i N
  let r := i+N
  have eq : Γ ⊢[PRAAx] succ r ≐ j := (succ_add i N).eqSymm.eqTrans (eq_add_of_le hij).eqSymm
  have hN : Γ ⊢[PRAAx] le (succ r) j := le_congr eq.eqSymm (.eqRefl j) (le_refl j)
  have hUpper : Γ ⊢[PRAAx] lt (succ r) m := lt_congr eq.eqSymm (.eqRefl m) hj
  have hLower : Γ ⊢[PRAAx] lt r m := le_trans (le_succ_self (succ r)) hUpper
  have distinct : Γ ⊢[PRAAx] neg (r ≐ succ r) := Common.ne_of_lt (Order.lt_succ_of_le (le_refl r))
  have moved : Γ ⊢[PRAAx] proportionalRows q₀ T D₀ K B m
      (if reverse then succ r else r) (if reverse then r else succ r) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A' := Syn.shift A
    let m' := Syn.shift m
    let i' := Syn.shift i
    let j' := Syn.shift j
    let N' := Syn.shift N
    let c : PTm (k+1) := var 0
    have hN' : Δ ⊢[PRAAx] le (succ (i'+N')) j' := by
      simpa only [Δ, r, i', j', N', Syn.shift, subst_le, PTm.subst_add, ConciseIPRA.PTm.subst_succ] using
        (Order.shift_le hN).wk
    have eq' : Δ ⊢[PRAAx] succ (i'+N') ≐ j' := by
      simpa only [Δ, r, i', j', N', Syn.shift, PTm.subst_add, ConciseIPRA.PTm.subst_succ] using (Order.shift_eq eq).wk
    have cells := move_residue_row_cells A' m' i' j' N' c hN' (Order.shift_lt hj).wk
      (Prf.hyp0 : Δ ⊢[PRAAx] lt c m')
    have left := cells.andE₁
    have right := (cell_row_congr (moveResidueRow A' m' i' N') c eq').eqTrans cells.andE₂
    have hc : Δ ⊢[PRAAx] lt c m' := Prf.hyp0
    cases reverse
    · have original := agree.allOpen.wk.impE hc
      simpa only [Δ, A', m', i', j', N', c, r, B, Syn.shift, subst_moveResidueRow, PTm.subst_add,
        ConciseIPRA.PTm.subst_succ, Bool.false_eq_true, if_false] using left.eqTrans (original.eqTrans
          (product_right_congr (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) (Syn.shift K) right.eqSymm))
    · have original := agree.allOpen.wk.impE hc
      simpa only [Δ, A', m', i', j', N', c, r, B, Syn.shift, subst_moveResidueRow, PTm.subst_add,
        ConciseIPRA.PTm.subst_succ, if_true] using right.eqTrans (original.eqTrans
          (product_right_congr (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) (Syn.shift K) left.eqSymm))
  have vanishes : Γ ⊢[PRAAx] entry (residueDeterminant q₀ T D₀ U B m) l ≐ zero := by
    cases reverse
    · exact monic_determinant_zero_of_adjacent_proportional_rows q D F S U K B m r (succ r) r l hq hD hF
        hLower hUpper hUpper distinct (.orI₁ (.andI (.eqRefl _) (.eqRefl _))) hl moved
    · exact monic_determinant_zero_of_adjacent_proportional_rows q D F S U K B m (succ r) r r l hq hD hF
        hUpper hLower hUpper (Order.ne_symm distinct) (.orI₂ (.andI (.eqRefl _) (.eqRefl _))) hl moved
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D tensor S
  have hq₀ : Γ ⊢[PRAAx] le one q₀ := le_congr (.eqRefl one) fields.andE₁.eqSymm (le_trans le_one_two hq)
  exact (move_residue_row_zero_iff q₀ T D₀ U A m i N l hq₀ hl hLower).iffMpr vanishes

/-- Any live row that is a fixed residue multiple of a distinct
live row forces the original monic determinant coordinate to vanish. -/
theorem monic_determinant_zero_of_proportional_rows (q D F S U K A m r p l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r m) (hp : Γ ⊢[PRAAx] lt p m) (hne : Γ ⊢[PRAAx] neg (r ≐ p)) :
    let tensor := monicProductWord q D F
    let P := rawPacketFromTensor q D tensor S
    let q₀ := modulus P
    let T := productTable P tensor
    let D₀ := width P
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] proportionalRows q₀ T D₀ K A m r p) →
    (Γ ⊢[PRAAx] entry (residueDeterminant q₀ T D₀ U A m) l ≐ zero) := by
  intro tensor P q₀ T D₀ hl agree
  refine .orE (Order.lt_or_gt_of_ne hne) ?_ ?_
  · exact monic_determinant_zero_of_ordered_proportional_rows q D F S U K A m r p l false
      hq.wk hD.wk hF.wk Prf.hyp0 hp.wk hl.wk agree.wk
  · exact monic_determinant_zero_of_ordered_proportional_rows q D F S U K A m p r l true
      hq.wk hD.wk hF.wk Prf.hyp0 hr.wk hl.wk agree.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthProportionalRows
