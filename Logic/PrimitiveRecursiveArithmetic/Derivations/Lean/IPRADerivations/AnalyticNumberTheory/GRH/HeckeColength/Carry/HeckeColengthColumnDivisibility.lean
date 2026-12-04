import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryDivisibility

/-!
# Keep a full original column divisible through the computed carry
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnDivisibility

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryDivisibility (monic_scaled_carry_preserves_divisibility_at)
open HeckeColengthCarryScale (scaledCarryTable subst_scaledCarryTable scaled_carry_coordinate_reduced)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthNormalizedColumn
  (divisibleResidueRow subst_divisibleResidueRow divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Extract the divisibility formula on the actual packed matrix cell. -/
theorem divisible_source_column_cell_at (q D b A m j i : PTm k)
    (hi : Γ ⊢[PRAAx] lt i m)
    (known : Γ ⊢[PRAAx] divisibleSourceColumn q D b (sourceColumn A m j) m) :
    Γ ⊢[PRAAx] divisibleResidueRow q D b (cell A i j) := by
  let Z := sourceColumn A m j
  have row : Γ ⊢[PRAAx] lt i m ⟶ divisibleResidueRow q D b (entry Z i) := by
    ipra_simpa_inst [divisibleSourceColumn, Fm.subst_imp, subst_lt, subst_entry, subst_divisibleResidueRow, Z] using
      Prf.allE i known
  let Φ := divisibleResidueRow (Syn.shift q) (Syn.shift D) (Syn.shift b) (var 0)
  have older : Γ ⊢[PRAAx] Φ.subst (Syn.inst (entry Z i)) := by
    simpa only [Φ, subst_divisibleResidueRow, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using row.impE hi
  simpa only [Φ, subst_divisibleResidueRow, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
    Prf.eqSubst1 Φ (source_column_at A m j i hi) older

/-- The literal full carried column preserves the prior source divisibility
formula at the same modulus. -/
theorem monic_scaled_carry_preserves_column (q D F S A a n c j b t : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hj : Γ ⊢[PRAAx] lt j n) (hb : Γ ⊢[PRAAx] le one b) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let r := choosePivot P C (sourceColumn A n c) n
    let B := scaledCarryTable P C A a n c
    (Γ ⊢[PRAAx] Q ≐ b*t) →
    (Γ ⊢[PRAAx] lt r n) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d b (sourceColumn A n j) n) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d b (sourceColumn B n j) n) := by
  intro C P Q d r B precision live old
  refine .allI (.impI (.allI (.impI ?_)))
  let q' := Syn.shift (Syn.shift q)
  let D' := Syn.shift (Syn.shift D)
  let F' := Syn.shift (Syn.shift F)
  let S' := Syn.shift (Syn.shift S)
  let A' := Syn.shift (Syn.shift A)
  let a' := Syn.shift (Syn.shift a)
  let n' := Syn.shift (Syn.shift n)
  let c' := Syn.shift (Syn.shift c)
  let j' := Syn.shift (Syn.shift j)
  let b' := Syn.shift (Syn.shift b)
  let t' := Syn.shift (Syn.shift t)
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let Q' := modulus P'
  let d' := width P'
  let r' := choosePivot P' C' (sourceColumn A' n' c') n'
  let B' := scaledCarryTable P' C' A' a' n' c'
  let i : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  let Δ := lt l (Syn.shift (Syn.shift d)) :: (lt (var 0) (Syn.shift n) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i n' := by
    have raw : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift n)).shift := Prf.hyp0.wk
    simpa only [i, n', Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have hl : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, d', P', C', q', D', F', S', d, P, C, Syn.shift, width,
      subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (Syn.shift d)))
  have hq' : Δ ⊢[PRAAx] le two q' := by
    change Δ ⊢[PRAAx] le (num 2) q'
    simpa only [Δ, q', List.map_cons] using (shift_two_le (shift_two_le hq)).wk.wk
  have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le (Order.shift_one_le hD)).wk.wk
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [Δ, F', q', D', Syn.shift, pw, subst_ap2, List.map_cons] using (Order.shift_lt (Order.shift_lt hF)).wk.wk
  have hj' : Δ ⊢[PRAAx] lt j' n' := (Order.shift_lt (Order.shift_lt hj)).wk.wk
  have hb' : Δ ⊢[PRAAx] le one b' := (Order.shift_one_le (Order.shift_one_le hb)).wk.wk
  have prec : Δ ⊢[PRAAx] Q' ≐ b'*t' := by
    simpa only [Δ, Q', P', C', q', D', F', S', Q, P, C, b', t', Fm.shift, Fm.subst_eq, Syn.shift,
      modulus, subst_fstT, subst_sndT, PTm.subst_mul, subst_rawPacketFromTensor, subst_monicProductWord, List.map_cons] using
      precision.shift.shift.wk.wk
  have live' : Δ ⊢[PRAAx] lt r' n' := by
    simpa only [Δ, r', r, n', c', A', P', C', q', D', F', S', P, C, Syn.shift, subst_choosePivot, subst_sourceColumn,
      subst_rawPacketFromTensor, subst_monicProductWord, List.map_cons] using (Order.shift_lt (Order.shift_lt live)).wk.wk
  have before : Δ ⊢[PRAAx] divisibleSourceColumn Q' d' b' (sourceColumn A' n' j') n' := by
    simpa only [Δ, Q', d', P', C', q', D', F', S', Q, d, P, C, b', j', n', A', Fm.shift, Syn.shift, modulus, width,
      subst_fstT, subst_sndT, subst_divisibleSourceColumn, subst_sourceColumn, subst_rawPacketFromTensor,
      subst_monicProductWord, List.map_cons] using old.shift.shift.wk.wk
  have row := divisible_source_column_cell_at Q' d' b' A' n' j' i hi before
  have pivot := divisible_source_column_cell_at Q' d' b' A' n' j' r' live' before
  have divisible := monic_scaled_carry_preserves_divisibility_at q' D' F' S' A' a' n' c' i j' l b' t'
    hq' hD' hF' hi hj' hb' prec live' hl row pivot
  have positive := raw_packet_modulus_positive q' D' C' S' (le_trans le_one_two hq')
  have reduced := scaled_carry_coordinate_reduced P' C' A' a' n' c' i j' l positive hi hj' hl live'
  have read := entry_congr (source_column_at B' n' j' i hi) (.eqRefl l)
  have bound := lt_congr read.eqSymm (.eqRefl Q') reduced
  have remZero := (congrAp2 remF read (.eqRefl b')).eqTrans divisible
  simpa only [Δ, Q', d', P', C', q', D', F', S', Q, d, P, C, i, l, A', a', n', c', j', b', B', B, Syn.shift,
    subst_entry, subst_sourceColumn, subst_scaledCarryTable, subst_rawPacketFromTensor, subst_monicProductWord,
    modulus, width, subst_fstT, subst_sndT, Syn.subst_var, Fin.succ_zero_eq_one] using Prf.andI bound remZero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnDivisibility
