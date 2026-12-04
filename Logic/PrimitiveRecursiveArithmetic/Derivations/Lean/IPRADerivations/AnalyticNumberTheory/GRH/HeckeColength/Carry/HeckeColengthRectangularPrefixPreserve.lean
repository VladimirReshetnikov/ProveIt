import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularPrefixStep
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnDivisibility

/-! Keep the earlier Smith restrictions under the actual rectangular coefficient action. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularPrefixPreserve

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryDivisibility (monic_carry_dot_preserves_divisibility_at)
open HeckeColengthColumnDivisibility (divisible_source_column_cell_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthPivotSelection (choosePivot carryColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix subst_rectangularCoefficientPrefix
  monic_rectangular_prefix_pivot_live)
open HeckeColengthRectangularPrefixStep (monic_rectangular_prefix_next_product_at monic_rectangular_prefix_step_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A previously established prime-power restriction still holds
after the literal next rectangular coefficient update. -/
theorem monic_rectangular_prefix_preserves_at (p D S A E n r H c j i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hi : Γ ⊢[PRAAx] lt i n) (hc : Γ ⊢[PRAAx] lt c r) (hj : Γ ⊢[PRAAx] lt j r)
    (he : Γ ⊢[PRAAx] le (entry E j) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let K := rectangularCoefficientPrefix P C A p E n r c
    let L := rectangularCoefficientPrefix P C A p E n r (succ c)
    let B := residueMatrixProductRect P C K A n r
    let b := pw p (entry E j)
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) b (sourceColumn B n j) n) →
    (Γ ⊢[PRAAx] rem (entry (cell (residueMatrixProductRect P C L A n r) i j) l) b ≐ zero) := by
  intro q C P K L B b hl old
  let F := prescribedMonicWord p (succ H) D
  let a := pw p (entry E c)
  let M := carryColumn P C B a n c
  let t := pw p (monus (succ H) (entry E j))
  let pivot := choosePivot P C (sourceColumn B n c) n
  have hp := (prime_of_test hpc).andE₁
  have hq := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have positive := pw_one_le (le_trans le_one_two hp) (entry E j)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have precise : Γ ⊢[PRAAx] modulus P ≐ b*t :=
    fields.andE₁.eqTrans ((congrAp2 powF (eq_add_of_le he) (.eqRefl p)).eqTrans (pw_add _ _ _))
  have hn : Γ ⊢[PRAAx] le one n := le_trans (Order.succ_le_succ (zero_le i)) hi
  have live := monic_rectangular_prefix_pivot_live p D S A E n r H c hpc hD found hn hc
  have row := divisible_source_column_cell_at (modulus P) (width P) b B n j i hi old
  have pivotRow := divisible_source_column_cell_at (modulus P) (width P) b B n j pivot live old
  have kept := monic_carry_dot_preserves_divisibility_at q D F S B B a n c i j l b t
    hq hD fit hi positive precise live hl row pivotRow
  have action := monic_rectangular_prefix_next_product_at q D F S A p E n r c i j l hq hD fit hi hj hl
  have read := residue_matrix_product_rect_at P C M B n r i j l hi hj hl
  exact (congrAp2 remF (action.eqTrans read) (.eqRefl b)).eqTrans kept

/-- At a live projection coordinate, the next actual prefix either
establishes its own restriction or preserves the earlier one. -/
theorem monic_rectangular_prefix_column_advance (p D S A E n r H c j : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hc : Γ ⊢[PRAAx] lt c r) (hj : Γ ⊢[PRAAx] lt j r) (he : Γ ⊢[PRAAx] le (entry E j) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let B := residueMatrixProductRect P C (rectangularCoefficientPrefix P C A p E n r c) A n r
    let L := residueMatrixProductRect P C (rectangularCoefficientPrefix P C A p E n r (succ c)) A n r
    let b := pw p (entry E j)
    (Γ ⊢[PRAAx] c ≐ j ⋎ divisibleSourceColumn (modulus P) (width P) b (sourceColumn B n j) n) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) b (sourceColumn L n j) n) := by
  intro q C P B L b previous
  refine .allI (.impI (.allI (.impI ?_)))
  let p' := Syn.shift (Syn.shift p)
  let D' := Syn.shift (Syn.shift D)
  let S' := Syn.shift (Syn.shift S)
  let A' := Syn.shift (Syn.shift A)
  let E' := Syn.shift (Syn.shift E)
  let n' := Syn.shift (Syn.shift n)
  let r' := Syn.shift (Syn.shift r)
  let H' := Syn.shift (Syn.shift H)
  let c' := Syn.shift (Syn.shift c)
  let j' := Syn.shift (Syn.shift j)
  let q' := pw p' (succ H')
  let C' := monicProductWord q' D' (prescribedMonicWord p' (succ H') D')
  let P' := rawPacketFromTensor q' D' C' S'
  let K' := rectangularCoefficientPrefix P' C' A' p' E' n' r' c'
  let U' := rectangularCoefficientPrefix P' C' A' p' E' n' r' (succ c')
  let B' := residueMatrixProductRect P' C' K' A' n' r'
  let L' := residueMatrixProductRect P' C' U' A' n' r'
  let b' := pw p' (entry E' j')
  let i : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  let Δ := lt l (Syn.shift (Syn.shift (width P))) :: (lt (var 0) (Syn.shift n) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i n' := by
    have raw : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift n)).shift := Prf.hyp0.wk
    simpa only [i, n', Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have hl : Δ ⊢[PRAAx] lt l (width P') := by
    simpa only [Δ, l, P', C', q', p', H', D', S', P, C, q, Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
      ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (Syn.shift (width P))))
  have hpc' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
    simpa only [Δ, p', Syn.shift, subst_ap1, List.map_cons] using (Order.shift_one_le (Order.shift_one_le hpc)).wk.wk
  have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le (Order.shift_one_le hD)).wk.wk
  have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
    simpa only [Δ, p', D', Syn.shift, pw, subst_ap2, subst_firstMonicIrreducibleWord, List.map_cons] using
      (Order.shift_lt (Order.shift_lt found)).wk.wk
  have hc' : Δ ⊢[PRAAx] lt c' r' := (Order.shift_lt (Order.shift_lt hc)).wk.wk
  have hj' : Δ ⊢[PRAAx] lt j' r' := (Order.shift_lt (Order.shift_lt hj)).wk.wk
  have he' : Δ ⊢[PRAAx] le (entry E' j') (succ H') := by
    simpa only [Δ, E', j', H', Syn.shift, subst_entry, ConciseIPRA.PTm.subst_succ, List.map_cons] using
      (Order.shift_le (Order.shift_le he)).wk.wk
  have prior : Δ ⊢[PRAAx] c' ≐ j' ⋎
      divisibleSourceColumn (modulus P') (width P') b' (sourceColumn B' n' j') n' := by
    simpa only [Δ, q', C', P', p', D', S', A', E', n', r', H', c', j', q, C, P, B', B, K', b', b, Fm.shift, Syn.shift,
      Fm.subst_or, Fm.subst_eq, subst_divisibleSourceColumn, subst_sourceColumn, subst_rectangularCoefficientPrefix,
      subst_residueMatrixProductRect, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
      width, modulus, subst_fstT, subst_sndT, subst_entry, pw, subst_ap2, List.map_cons,
      ConciseIPRA.PTm.subst_succ] using previous.shift.shift.wk.wk
  have divisible : Δ ⊢[PRAAx] rem (entry (cell L' i j') l) b' ≐ zero := by
    refine .orE prior ?_ ?_
    · let Ξ := (c' ≐ j') :: Δ
      have same : Ξ ⊢[PRAAx] c' ≐ j' := Prf.hyp0
      have exponent := entry_congr (.eqRefl E') same
      have fit : Ξ ⊢[PRAAx] le (entry E' c') (succ H') :=
        le_congr exponent.eqSymm (.eqRefl (succ H')) he'.wk
      have activated := (monic_rectangular_prefix_step_at p' D' S' A' E' n' r' H' c' i l hpc'.wk hD'.wk
        found'.wk hi.wk hc'.wk fit hl.wk).andE₁
      have changeColumn := entry_congr (entry_congr (entry_congr (.eqRefl L') (.eqRefl i)) same) (.eqRefl l)
      have shiftDivisor := congrAp2 powF exponent (.eqRefl p')
      exact (congrAp2 remF changeColumn shiftDivisor).eqSymm.eqTrans activated
    · exact monic_rectangular_prefix_preserves_at p' D' S' A' E' n' r' H' c' j' i l hpc'.wk hD'.wk
        found'.wk hi.wk hc'.wk hj'.wk he'.wk hl.wk Prf.hyp0
  have hp := le_trans le_one_two (prime_of_test hpc').andE₁
  have pos : Δ ⊢[PRAAx] le one (modulus P') := by
    have fields := raw_packet_tensor_unit_fields (Γ := Δ) q' D' C' S'
    exact le_congr (.eqRefl one) fields.andE₁.eqSymm (pw_one_le hp (succ H'))
  have cellRead := residue_matrix_product_rect_at P' C' U' A' n' r' i j' l hi hj' hl
  have read := entry_congr (source_column_at L' n' j' i hi) (.eqRefl l)
  have bound := lt_congr (read.eqTrans cellRead).eqSymm (.eqRefl _) ((div_mod_at (Common.pos_of_one_le pos)).andE₂)
  have remZero := (congrAp2 remF read (.eqRefl b')).eqTrans divisible
  simpa only [Δ, q', C', P', p', D', S', A', E', n', r', H', c', j', q, C, P, L', L, U', b', b, i, l, Syn.shift,
    subst_entry, subst_sourceColumn, subst_rectangularCoefficientPrefix, subst_residueMatrixProductRect,
    subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, modulus, width, subst_fstT,
    subst_sndT, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Fin.succ_zero_eq_one] using
    Prf.andI bound remZero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularPrefixPreserve
