import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowVaryingSupport
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalPrefixSpanRankBound

/-!
# Ambient support cuts in a presented coordinate frame

Restrict the ambient row table to the first `N` coordinates. The
rejected subset is chosen in the restricted table, while the cuts
and their weights are computed on the ambient table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowCoordinateSupport

open_ipra exports
open TerminalRowRejectedMask
  (rejectedMask subst_rejectedMask rejected_mask_rows_member rejected_mask_bound rejected_mask_omission_at)
open TerminalRowSupportMinimum
  (maskedRows subst_maskedRows retained_cases masked_row_retained masked_row_omitted zero_row_at
    eligible masked_rows_shape omega subst_omega omittedBody omitted_body_at omittedWeight omega_le_omitted)
open TerminalRowMinor (rowSelectionTable subst_rowSelectionTable)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowSpanWeight (validityData)
open TerminalRowSpanMass (extensionRowMass row_sum_le_extension_mass rowMassLower extension_bounds_of_row_mass_lower)
open TerminalRowRankInduction (path_extension_product_bound)
open TerminalRowExtensionBound (selectionData)
open TerminalRowMinorSupport (minorSupportWeightB)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
  (table table_lookup table_row table_length table_row_length subst_table row subst_row)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape subst_shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (membership subst_membership membership_at)
open LeanProofs.IPRA.Analysis.GaussianRationalSpanRankBound (rowsInSpan)
open LeanProofs.IPRA.Analysis.GaussianRationalPrefixSpanRankBound (rank_le_prefix_span)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality
  (recode_equal_of_equal_values equal_values_of_recode_equal)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr)
open LeanProofs.IPRA.Analysis.GaussianSuperellipticSubspaceFromSpan (hasCoefficients subst_hasCoefficients)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def coordinateBody : PTm 3 := cell (var 2) (var 0) (var 1)

/-- The table obtained by keeping the first `N` columns of the ambient rows. -/
def coordinateTable (B b N : PTm n) : PTm n := table coordinateBody b N B

ipra_subst coordinateTable [subst_table]

/-- The corresponding row program produces just the selected coordinates. -/
def coordinateRow (B i N : PTm n) : PTm n := row coordinateBody N B i

ipra_subst coordinateRow [subst_row]

/-- A row of the first-coordinate table is the checked coordinate row. -/
theorem coordinate_row_at (B b N i : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] entry (coordinateTable B b N) i ≐ coordinateRow B i N :=
  table_row coordinateBody b N B i hi

/-- The coordinate presentation reads the unmodified ambient cell. -/
theorem coordinate_at (B b N : PTm n) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (coordinateTable B b N) i j ≐ cell B i j := by
  refine (table_lookup coordinateBody b N B i j hi hj).eqTrans ?_
  simp only [coordinateBody, subst_cell, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact .eqRefl _

/-- The first-coordinate cut is always of the declared rectangular shape. -/
theorem coordinate_shape (B b N : PTm n) : Γ ⊢[PRAAx] shape (coordinateTable B b N) b N := by
  refine .andI (table_length _ _ _ _) (.allI (.impI ?_))
  simp only [Syn.shift, subst_coordinateTable]
  exact table_row_length _ _ _ _ _ Prf.hyp0

private theorem masked_coordinate_at (B b V N m : PTm n) {i j : PTm n}
    (hNV : Γ ⊢[PRAAx] le N V) (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (maskedRows B b V m) i j ≐ cell (maskedRows (coordinateTable B b N) b N m) i j := by
  let A := coordinateTable B b N
  refine .orE (retained_cases m i) ?_ ?_
  · have ambient := entry_congr (masked_row_omitted B b V m i hi.wk Prf.hyp0) (.eqRefl j)
    have restricted := entry_congr (masked_row_omitted A b N m i hi.wk Prf.hyp0) (.eqRefl j)
    exact (ambient.eqTrans (zero_row_at V j (lt_of_lt_of_le hj.wk hNV.wk))).eqTrans
      ((restricted.eqTrans (zero_row_at N j hj.wk)).eqSymm)
  · have ambient := entry_congr (masked_row_retained B b V m i hi.wk Prf.hyp0) (.eqRefl j)
    have restricted := entry_congr (masked_row_retained A b N m i hi.wk Prf.hyp0) (.eqRefl j)
    exact ambient.eqTrans ((coordinate_at B b N hi.wk hj.wk).eqSymm.eqTrans restricted.eqSymm)

private def prefixEntriesEqual (u v N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift u) (var 0) ≐ entry (Syn.shift v) (var 0))

ipra_subst prefixEntriesEqual [subst_entry, Syn.subst_shift, Syn.shift_subst]

private theorem coefficients_of_prefix (T R N u v : PTm n)
    (same : Γ ⊢[PRAAx] prefixEntriesEqual u v N)
    (h : Γ ⊢[PRAAx] hasCoefficients T R N v) : Γ ⊢[PRAAx] hasCoefficients T R N u := by
  let T' := Syn.shift T
  let R' := Syn.shift R
  let N' := Syn.shift N
  let u' := Syn.shift u
  let v' := Syn.shift v
  let premise := (length (var 0) ≐ R') ⋏ membership T' R' N' (var 0) v'
  let Γ' := premise :: Γ.map Fm.shift
  have same1 : Γ.map Fm.shift ⊢[PRAAx] prefixEntriesEqual u' v' N' := by
    simpa only [u', v', N', Fm.shift, Syn.shift, subst_prefixEntriesEqual] using same.shift
  refine .exE h ?_
  have witness : Γ' ⊢[PRAAx] premise := Prf.hyp0
  have mem : Γ' ⊢[PRAAx] membership T' R' N' (var 0) u' := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N') :: Γ'.map Fm.shift
    have hm : Δ ⊢[PRAAx] membership (Syn.shift T') (Syn.shift R') (Syn.shift N') (var 1) (Syn.shift v') := by
      simpa only [Δ, Fm.shift, Syn.shift, subst_membership, Syn.subst_var, Fin.succ_zero_eq_one] using
        witness.andE₂.shift.wk
    have inContext : Γ' ⊢[PRAAx] prefixEntriesEqual u' v' N' := same1.wk
    have matchAt : Δ ⊢[PRAAx] entry (Syn.shift u') (var 0) ≐ entry (Syn.shift v') (var 0) :=
      .impE inContext.allOpen.wk Prf.hyp0
    have value := membership_at _ _ _ _ _ (var 0) hm Prf.hyp0
    simpa only [Δ, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using
      equal_values_of_recode_equal _ _ ((recode_congr matchAt).eqTrans (recode_equal_of_equal_values _ _ value))
  refine .exI (var 0) ?_
  simpa only [Γ', premise, T', R', N', u', v', Fm.shift, hasCoefficients, Fm.subst_and, Fm.subst_eq,
    subst_length, subst_membership, Syn.subst_var, Syn.up_zero, Syn.inst_zero, Syn.subst_inst_shift,
    Foundations.BoundedSyntaxBackwardInduction.shifted_shift_inst] using
    Prf.andI witness.andE₁ mem

/-- The first coordinates of every padded ambient row in the rejected mask lie in the prefix span. -/
theorem rejected_ambient_prefix_span (B P b V N R : PTm n)
    (hNV : Γ ⊢[PRAAx] le N V) :
    Γ ⊢[PRAAx] rowsInSpan (maskedRows B b V (rejectedMask (coordinateTable B b N) P b R N))
      (rowSelectionTable (coordinateTable B b N) P R N) b R N := by
  refine .allI (.impI ?_)
  simp only [Syn.shift, subst_coordinateTable, subst_maskedRows, subst_rejectedMask, subst_rowSelectionTable]
  let B' := Syn.shift B
  let b' := Syn.shift b
  let V' := Syn.shift V
  let N' := Syn.shift N
  let R' := Syn.shift R
  let P' := Syn.shift P
  let A' := coordinateTable B' b' N'
  let m := rejectedMask A' P' b' R' N'
  let i : PTm (n+1) := var 0
  let Δ := lt i b' :: Γ.map Fm.shift
  let T := rowSelectionTable A' P' R' N'
  have hi : Δ ⊢[PRAAx] lt i b' := Prf.hyp0
  have hv : Δ ⊢[PRAAx] hasCoefficients T R' N' (entry (maskedRows A' b' N' m) i) := by
    have point := (rejected_mask_rows_member (Γ := Δ) A' P' b' R' N').allE i
    have rule : Δ ⊢[PRAAx] lt i b' ⟶ hasCoefficients T R' N' (entry (maskedRows A' b' N' m) i) := by
      simpa only [Fm.subst_imp, subst_lt, subst_hasCoefficients, subst_entry, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using point
    exact .impE rule hi
  refine coefficients_of_prefix T R' N' _ _ (.allI (.impI ?_)) hv
  let Θ := lt (var 0) (Syn.shift N') :: Δ.map Fm.shift
  have atCell := masked_coordinate_at (Γ := Θ) (Syn.shift B') (Syn.shift b') (Syn.shift V') (Syn.shift N')
    (Syn.shift m) (j := var 0) (Order.shift_le (Order.shift_le hNV).wk).wk (Order.shift_lt hi).wk Prf.hyp0
  simpa only [Θ, Δ, A', B', b', N', V', R', P', m, i, cell, Syn.shift, subst_coordinateTable, subst_maskedRows, subst_entry, subst_rejectedMask] using atCell

private theorem ambient_codimension (V N R : PTm n)
    (hNV : Γ ⊢[PRAAx] le N V) (hR : Γ ⊢[PRAAx] le R N) :
    Γ ⊢[PRAAx] monus V (monus N R) ≐ R + monus V N := by
  let q := monus N R
  let d := monus V N
  have bound : Γ ⊢[PRAAx] V ≐ (R+d)+q := by
    refine (eq_add_of_le hNV).eqTrans ((congrAdd (eq_add_of_le hR) (.eqRefl d)).eqTrans ?_)
    ipra_ring
  exact (congrMonus bound (zero_add q).eqSymm).eqTrans
    ((monus_add_add (R+d) zero q).eqTrans (monus_zero _))

/-- The rejected mask satisfies the remaining-dimension cut on the ambient table. -/
theorem rejected_ambient_eligible (B P b V N R : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hNV : Γ ⊢[PRAAx] le N V) (hR : Γ ⊢[PRAAx] le R N) :
    Γ ⊢[PRAAx] eligible B b V (monus N R) (rejectedMask (coordinateTable B b N) P b R N) := by
  let A := coordinateTable B b N
  let m := rejectedMask A P b R N
  let T := rowSelectionTable A P R N
  have bound := rank_le_prefix_span (maskedRows B b V m) T b R N V
    (masked_rows_shape B b V m hB) (rejected_ambient_prefix_span B P b V N R hNV)
  exact le_congr (.eqRefl _) (ambient_codimension V N R hNV hR).eqSymm bound

/-- The original weight data and ambient table travel together through every prefix. -/
def ambientData (B V x : PTm n) : PTm n := pairT B (pairT V x)

ipra_subst ambientData [subst_pairT]

private def ambientPayload (d : PTm n) : PTm n := sndT (sndT (sndT d))

ipra_subst ambientPayload [subst_sndT]

private theorem ambient_payload_at (A B b V N x : PTm n) :
    Γ ⊢[PRAAx] ambientPayload (validityData A b N (ambientData B V x)) ≐ ambientData B V x := by
  let y := ambientData B V x
  let d := validityData A b N y
  have h : Γ ⊢[PRAAx] sndT d ≐ pairT N (pairT A y) := snd_pair b _
  exact (congrSnd ((congrSnd h).eqTrans (snd_pair N (pairT A y)))).eqTrans (snd_pair A y)

/-- Use the original weight data with each row index of the restricted table. -/
def ambientWeightB (w : PTm 2) : PTm 2 := inst2 w (var 0) (sndT (sndT (ambientPayload (var 1))))

theorem ambient_weight_at (w : PTm 2) (A B b V N x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (ambientWeightB w) i (validityData A b N (ambientData B V x)) ≐ inst2 w i x := by
  have h := (congrSnd (ambient_payload_at (Γ := Γ) A B b V N x)).eqTrans (snd_pair B (pairT V x))
  have data := (congrSnd h).eqTrans (snd_pair V x)
  change Γ ⊢[PRAAx] Syn.subst ![i, validityData A b N (ambientData B V x)] (ambientWeightB w) ≐ _
  simp only [ambientWeightB, subst_inst2, subst_ambientPayload, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 w (.eqRefl i) data

/-- The extension mass in the coordinate cut is bounded below by the ambient cut. -/
theorem ambient_omega_le_extension_mass (w : PTm 2) (B b V N x R v : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hNV : Γ ⊢[PRAAx] le N V) (hR : Γ ⊢[PRAAx] le R N) :
    Γ ⊢[PRAAx] le (omega w B b V (monus N R) x)
      (extensionRowMass (ambientWeightB w) (coordinateTable B b N) b N (ambientData B V x) R v) := by
  let A := coordinateTable B b N
  let P := digitRows b R v
  let m := rejectedMask A P b R N
  have minimum := omega_le_omitted w B b V (monus N R) x m (rejected_mask_bound A P b R N)
    (rejected_ambient_eligible B P b V N R hB hNV hR)
  refine le_trans minimum (row_sum_le_extension_mass (omittedBody w) (ambientWeightB w)
    A b N (ambientData B V x) R v (pairT m x) (.allI (.impI ?_)))
  let B' := Syn.shift B
  let b' := Syn.shift b
  let V' := Syn.shift V
  let N' := Syn.shift N
  let x' := Syn.shift x
  let R' := Syn.shift R
  let A' := coordinateTable B' b' N'
  let P' := digitRows b' R' (Syn.shift v)
  let m' := rejectedMask A' P' b' R' N'
  let i : PTm (n+1) := var 0
  let Δ := lt i b' :: Γ.map Fm.shift
  have hbit := rejected_mask_omission_at (Γ := Δ) A' P' b' R' N' i Prf.hyp0
  have read := omitted_body_at (Γ := Δ) w x' m' i
  have weight := ambient_weight_at (Γ := Δ) w A' B' b' V' N' x' i
  have same := read.eqTrans (congrMul weight.eqSymm hbit)
  simpa only [Δ, m, A, P, i, m', A', P', B', b', V', N', x', R', Syn.shift, subst_pairT, subst_coordinateTable, subst_ambientData,
    subst_rejectedMask, subst_digitRows] using
    le_congr same.eqSymm (.eqRefl _) (le_refl _)

/-- The bound program reads only the ambient rows, the weight data, and the remaining dimension. -/
def ambientCutB (w : PTm 2) : PTm 2 :=
  let d := sndT (sndT (var 1))
  let y := ambientPayload d
  omega w (fstT y) (fstT d) (fstT (sndT y)) (monus (fstT (sndT d)) (var 0)) (sndT (sndT y))

/-- Read the ambient cut without referring to the contents of the restricted table. -/
theorem ambient_cut_at (w : PTm 2) (A B b V N x R : PTm n) :
    Γ ⊢[PRAAx] inst2 (ambientCutB w) R (pairT b (pairT b (validityData A b N (ambientData B V x)))) ≐
      omega w B b V (monus N R) x := by
  let y := ambientData B V x
  let d := validityData A b N y
  let input := pairT b (pairT b d)
  let z := sndT (sndT input)
  have outer : Γ ⊢[PRAAx] sndT input ≐ pairT b d := snd_pair b _
  have data : Γ ⊢[PRAAx] z ≐ d := (congrSnd outer).eqTrans (snd_pair b d)
  have raw : Γ ⊢[PRAAx] ambientPayload z ≐ y := by
    refine Prf.eqTrans ?_ (ambient_payload_at A B b V N x)
    ipra_congr (ambientPayload (var 0) : PTm 1) with [data] using [subst_ambientPayload]
  have hN : Γ ⊢[PRAAx] fstT (sndT z) ≐ N :=
    (congrFst ((congrSnd data).eqTrans (snd_pair b (pairT N (pairT A y))))).eqTrans (fst_pair _ _)
  have tail := (congrSnd raw).eqTrans (snd_pair B (pairT V x))
  change Γ ⊢[PRAAx] Syn.subst ![R, input] (ambientCutB w) ≐ _
  simp only [ambientCutB, subst_ambientPayload, subst_omega, subst_sndT, subst_fstT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, PTm.subst_monus]
  ipra_congr (omega w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst raw).eqTrans (fst_pair B _), (congrFst data).eqTrans (fst_pair b _),
      (congrFst tail).eqTrans (fst_pair V x), congrMonus hN (.eqRefl R),
      (congrSnd tail).eqTrans (snd_pair V x)] using [subst_omega]

/-- The product of the ambient cuts, with no selected row table as an input. -/
def ambientOmegaProduct (w : PTm 2) (B b V N x : PTm n) : PTm n :=
  ap2 (prodF (ambientCutB w)) N (pairT b (pairT b (validityData zero b N (ambientData B V x))))

theorem ambient_product_at (w : PTm 2) (A B b V N x : PTm n) :
    Γ ⊢[PRAAx] ambientOmegaProduct w B b V N x ≐
      ap2 (prodF (ambientCutB w)) N (pairT b (pairT b (validityData A b N (ambientData B V x)))) := by
  refine prod_congr_bounded (ambientCutB w) (ambientCutB w) _ _ N (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have h := ambient_cut_at (Γ := Δ) w zero (Syn.shift B) (Syn.shift b) (Syn.shift V) (Syn.shift N)
    (Syn.shift x) (var 0)
  have t := ambient_cut_at (Γ := Δ) w (Syn.shift A) (Syn.shift B) (Syn.shift b) (Syn.shift V) (Syn.shift N)
    (Syn.shift x) (var 0)
  simpa only [Δ, Syn.shift, validityData, subst_pairT, subst_ambientData, ConciseIPRA.PTm.subst_zero]
    using h.eqTrans t.eqSymm

/-- The ambient product bounds the weighted nonzero minors of the selected coordinates. -/
theorem ambient_product_le_coordinate_support (w : PTm 2) (B b V N x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hNV : Γ ⊢[PRAAx] le N V) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (ambientOmegaProduct w B b V N x)
      (factorial N * ap2 (sumF (minorSupportWeightB (ambientWeightB w))) (pw b N)
        (pairT (coordinateTable B b N)
          (selectionData b N (validityData (coordinateTable B b N) b N (ambientData B V x))))) := by
  let A := coordinateTable B b N
  let y := ambientData B V x
  let b' := Syn.shift b
  let N' := Syn.shift N
  let B' := Syn.shift B
  let V' := Syn.shift V
  let x' := Syn.shift x
  have shape1 : Γ.map Fm.shift ⊢[PRAAx] shape B' b' V' := by
    simpa only [Fm.shift, Syn.shift, subst_shape, B', b', V'] using hB.shift
  have rowBounds : Γ ⊢[PRAAx] .all (lt (var 0) N' ⟶
      rowMassLower (ambientWeightB w) (ambientCutB w) (Syn.shift A) b' N' (Syn.shift y) (var 0)) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let Δ := lt (var 0) N' :: Γ.map Fm.shift
    have hr : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
    have shape2 : Δ.map Fm.shift ⊢[PRAAx] shape (Syn.shift B') (Syn.shift b') (Syn.shift V') := by
      simpa only [Fm.shift, Syn.shift, subst_shape] using shape1.wk.shift
    let R' := Syn.shift (var 0 : PTm (n+1))
    let Δ' := lt (var 0) (pw (Syn.shift b') R') :: Δ.map Fm.shift
    have lower := ambient_omega_le_extension_mass (Γ := Δ') w (Syn.shift B') (Syn.shift b') (Syn.shift V')
      (Syn.shift N') (Syn.shift x') R' (var 0) shape2.wk (Order.shift_le (Order.shift_le hNV).wk).wk
      (le_of_lt (Order.shift_lt hr)).wk
    have read := ambient_cut_at (Γ := Δ') w (coordinateTable (Syn.shift B') (Syn.shift b') (Syn.shift N'))
      (Syn.shift B') (Syn.shift b') (Syn.shift V') (Syn.shift N') (Syn.shift x') R'
    simpa only [Δ', Δ, R', B', b', V', N', x', A, y, pw, Syn.shift, subst_coordinateTable,
      subst_inst2, subst_pairT, subst_ap2, validityData, subst_ambientData, Syn.subst_var, Syn.subst_subst]
      using le_congr read.eqSymm (.eqRefl _) lower
  have support := path_extension_product_bound (ambientWeightB w) (ambientCutB w) A b N y hb
    (extension_bounds_of_row_mass_lower (ambientWeightB w) (ambientCutB w) A b N y hb rowBounds)
  exact le_congr (ambient_product_at w A B b V N x).eqSymm (.eqRefl _) support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowCoordinateSupport
