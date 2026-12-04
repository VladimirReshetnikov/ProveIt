import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSubspaceGram
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantDenominator

/-!
# A computed denominator cost for restricted terminal rows

An explicit common cell denominator of the actual restricted table gives
an integer Gaussian numerator over `E^N` for every selected minor.
The existing real Gram bound accepts the product of the reduced scalar
denominators, bounded by `(E^N)^2`. The result concerns finite Gaussian
rational arithmetic and carries a numerical denominator cost.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorDenominator

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalCommonDenominator
  (hasDen has_den_congr recode_has_den raw_den_le_square)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantDenominator
  (cellsHaveDen subst_cellsHaveDen cell_has_den_at determinant_has_den
    tableCommonDen table_common_den_positive table_cells_have_den
    tableLcmDen table_lcm_den_positive table_cells_have_lcm_den)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Analysis.GaussianRationalL1 (rawDen)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap right_map_shape)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)
open TerminalRowMinor (rowMinor subst_rowMinor row_minor_at)
open TerminalRowGramDenominatorBound (minorDenominatorBound minorCommonDenominator)
open TerminalRowCoordinateSupport (ambientOmegaProduct)
open TerminalRowSubspaceGram
  (ambient_product_fraction_le_subspace_gram ambient_product_fraction_le_subspace_gram_at_common_denominator)
open TerminalRowWeightedGram (weightedGram)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Square of the common Gaussian denominator `E^N`, allowing both reduced scalar components. -/
def minorRawBound (E N : PTm n) : PTm n := pw E N * pw E N

theorem minor_raw_bound_positive (E N : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le one (minorRawBound E N) :=
  Common.one_le_mul _ _ (pw_one_le hE N) (pw_one_le hE N)

private theorem selected_cells_have_den (A b N u E : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] cellsHaveDen A b N E) :
    Γ ⊢[PRAAx] cellsHaveDen (rowMinor A (digitRows b N u) N) N N E := by
  refine .allI (.impI (.allI (.impI ?_)))
  let A' := Syn.shift (Syn.shift A)
  let b' := Syn.shift (Syn.shift b)
  let N' := Syn.shift (Syn.shift N)
  let u' := Syn.shift (Syn.shift u)
  let E' := Syn.shift (Syn.shift E)
  let Δ := lt (var 0) N' :: List.map Fm.shift (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
  have hb' : Δ ⊢[PRAAx] le one b' := (Order.shift_one_le (Order.shift_one_le hb).wk).wk
  have hE' : Δ ⊢[PRAAx] le one E' := (Order.shift_one_le (Order.shift_one_le hE).wk).wk
  have hi : Δ ⊢[PRAAx] lt (var 1) N' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  have cells : Δ ⊢[PRAAx] cellsHaveDen A' b' N' E' := by
    simpa only [Δ, A', b', N', E', Fm.shift, Syn.shift, subst_cellsHaveDen, List.map_cons] using
      h.shift.wk.shift.wk
  let r := LeanProofs.IPRA.Foundations.MasterCertificate.entry (digitRows b' N' u') (var 1)
  have hr : Δ ⊢[PRAAx] lt r b' :=
    lt_congr (digit_rows_at b' u' hi).eqSymm (.eqRefl _) (Prf.andE₂ (div_mod_at (x := quo u' (pw b' (var 1))) (Common.pos_of_one_le hb')))
  have den := recode_has_den _ E' hE' (cell_has_den_at A' b' N' E' r (var 0) cells hr hj)
  simpa only [Δ, A', b', N', E', u', Syn.shift, subst_rowMinor, subst_digitRows, Syn.subst_var,
    Fin.succ_zero_eq_one] using
    has_den_congr (row_minor_at A' (digitRows b' N' u') hi hj).eqSymm (.eqRefl _) den

/-- The common entry denominator contributes one power per column to each actual minor. -/
theorem minor_common_denominator_of_cells (A b N E : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] cellsHaveDen A b N E) :
    Γ ⊢[PRAAx] minorCommonDenominator A b N (pw E N) := by
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let E' := Syn.shift E
  let Δ := lt (var 0) (Syn.shift (pw b N)) :: Γ.map Fm.shift
  have cells : Δ ⊢[PRAAx] cellsHaveDen A' b' N' E' := by
    simpa only [Δ, A', b', N', E', Fm.shift, Syn.shift, subst_cellsHaveDen] using h.shift.wk
  have hE' : Δ ⊢[PRAAx] le one E' := (Order.shift_one_le hE).wk
  have minor := selected_cells_have_den A' b' N' (var 0) E' (Order.shift_one_le hb).wk hE' cells
  change Δ ⊢[PRAAx] hasDen (scalarDet (rowMinor A' (digitRows b' N' (var 0)) N') N') (Syn.shift (pw E N))
  simpa only [N', E', pw, Syn.shift, subst_ap2] using
    determinant_has_den (rowMinor A' (digitRows b' N' (var 0)) N') N' E' hE' minor

/-- One common cell denominator supplies a raw denominator bound for every actual minor. -/
theorem minor_denominator_bound_of_cells (A b N E : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] cellsHaveDen A b N E) :
    Γ ⊢[PRAAx] minorDenominatorBound A b N (minorRawBound E N) := by
  have common := minor_common_denominator_of_cells A b N E hb hE h
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let Δ := lt (var 0) (Syn.shift (pw b N)) :: Γ.map Fm.shift
  let d := scalarDet (rowMinor A' (digitRows b' N' (var 0)) N') N'
  have det : Δ ⊢[PRAAx] hasDen d (Syn.shift (pw E N)) := Prf.impE common.allOpen.wk Prf.hyp0
  have pos : Δ ⊢[PRAAx] le one (Syn.shift (pw E N)) := (Order.shift_one_le (pw_one_le hE N)).wk
  refine .impI ?_
  change _ ⊢[PRAAx] le (rawDen d) (Syn.shift (minorRawBound E N))
  simpa only [Δ, minorRawBound, Syn.shift, PTm.subst_mul] using (raw_den_le_square d _ pos det).wk

/-- The finite ambient determinant bound using a single common denominator
of the actual restricted cells. -/
theorem ambient_product_fraction_le_subspace_gram_of_cells (w : PTm 2) (B W b N V x E : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] cellsHaveDen (rightMap B (transpose W N V) b V N) b N E) :
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (minorRawBound E N * minorRawBound E N)))
      (fstT (scalarDet (weightedGram w (rightMap B (transpose W N V) b V N) b N x) N)) :=
  ambient_product_fraction_le_subspace_gram w B W b N V x (minorRawBound E N) hB hW hRank hb
    (minor_raw_bound_positive E N hE) (minor_denominator_bound_of_cells _ b N E hb hE h)

/-- A computed finite ambient Gram bound from the actual restricted table.
Its denominator cost uses the product of the entry denominators. -/
theorem ambient_product_fraction_le_subspace_gram_computed (w : PTm 2) (B W b N V x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b) :
    let A := rightMap B (transpose W N V) b V N
    let D := minorRawBound (tableCommonDen A) N
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w A b N x) N)) :=
  ambient_product_fraction_le_subspace_gram_of_cells w B W b N V x _ hB hW hRank hb
    (table_common_den_positive _) (table_cells_have_den _ b N (right_map_shape B (transpose W N V) b V N))

/-- A common entry denominator E gives the finite factor N! · E^(2N). -/
theorem ambient_product_fraction_le_subspace_gram_of_common_cells (w : PTm 2) (B W b N V x E : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b)
    (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] cellsHaveDen (rightMap B (transpose W N V) b V N) b N E) :
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (pw E N * pw E N)))
      (fstT (scalarDet (weightedGram w (rightMap B (transpose W N V) b V N) b N x) N)) :=
  ambient_product_fraction_le_subspace_gram_at_common_denominator w B W b N V x (pw E N) hB hW hRank hb
    (pw_one_le hE N) (minor_common_denominator_of_cells _ b N E hb hE h)

/-- The computed common-scale estimate on the original weighted restricted table. -/
theorem ambient_product_fraction_le_subspace_gram_computed_at_common_denominator
    (w : PTm 2) (B W b N V x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b) :
    let A := rightMap B (transpose W N V) b V N
    let D := pw (tableCommonDen A) N
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w A b N x) N)) :=
  ambient_product_fraction_le_subspace_gram_of_common_cells w B W b N V x _ hB hW hRank hb
    (table_common_den_positive _) (table_cells_have_den _ b N (right_map_shape B (transpose W N V) b V N))

/-- The finite ambient Gram bound using the computed lcm of the scalar
denominators in the actual restricted table. -/
theorem ambient_product_fraction_le_subspace_gram_computed_lcm
    (w : PTm 2) (B W b N V x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hW : Γ ⊢[PRAAx] shape W N V)
    (hRank : Γ ⊢[PRAAx] rank W N V ≐ N) (hb : Γ ⊢[PRAAx] le one b) :
    let A := rightMap B (transpose W N V) b V N
    let D := pw (tableLcmDen A) N
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B b V N x)) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w A b N x) N)) :=
  ambient_product_fraction_le_subspace_gram_of_common_cells w B W b N V x _ hB hW hRank hb
    (table_lcm_den_positive _) (table_cells_have_lcm_den _ b N (right_map_shape B (transpose W N V) b V N))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorDenominator
