import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramVariation

/-!
# Bounds on the actual stacked Weyl filling values

Each stacked row belongs to its actual source class and filling index.
The finite filling multiplication sends uniform coordinate bounds and
distances to uniform bounds and distances on those original value rows.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortRowsVariation

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalRowGramVariation (entriesBounded subst_entriesBounded entriesClose subst_entriesClose
  entry_bound_at entry_close_at)
open TerminalSourceShortNorm (classRows stackedRows subst_stackedRows stacked_row_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianNameArithmetic (product_distance)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Uniform magnitude bound on each class's table of Weyl coordinates. -/
def classEntriesBounded (X c N k R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift c) ⟶
    entriesBounded (entry (Syn.shift X) (var 0)) (Syn.shift N) (Syn.shift k) (Syn.shift R))

ipra_subst classEntriesBounded [subst_lt, subst_entry, subst_entriesBounded, Syn.subst_shift, Syn.shift_subst]

/-- Uniform rational entry distance on corresponding class coordinate tables. -/
def classEntriesClose (X Y c N k C D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift c) ⟶
    entriesClose (entry (Syn.shift X) (var 0)) (entry (Syn.shift Y) (var 0))
      (Syn.shift N) (Syn.shift k) (Syn.shift C) (Syn.shift D))

ipra_subst classEntriesClose [subst_lt, subst_entry, subst_entriesClose, Syn.subst_shift, Syn.shift_subst]

theorem class_entry_bounds_at (X c N k R p : PTm n) (h : Γ ⊢[PRAAx] classEntriesBounded X c N k R)
    (hp : Γ ⊢[PRAAx] lt p c) : Γ ⊢[PRAAx] entriesBounded (entry X p) N k R := by
  have rule : Γ ⊢[PRAAx] lt p c ⟶ entriesBounded (entry X p) N k R := by
    simpa only [classEntriesBounded, Fm.subst_imp, subst_lt, subst_entry, subst_entriesBounded,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE p
  exact .impE rule hp

theorem class_entry_distances_at (X Y c N k C D p : PTm n) (h : Γ ⊢[PRAAx] classEntriesClose X Y c N k C D)
    (hp : Γ ⊢[PRAAx] lt p c) : Γ ⊢[PRAAx] entriesClose (entry X p) (entry Y p) N k C D := by
  have rule : Γ ⊢[PRAAx] lt p c ⟶ entriesClose (entry X p) (entry Y p) N k C D := by
    simpa only [classEntriesClose, Fm.subst_imp, subst_lt, subst_entry, subst_entriesClose,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE p
  exact .impE rule hp

/-- Uniform bounds on the two rectangular factors bound each entry of the actual product. -/
theorem map_cell_bound (F X b N k S R r j : PTm n)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S) (hx : Γ ⊢[PRAAx] entriesBounded X N k R)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (cell (rightMap F X b N k) r j) (N*(S*R)) one := by
  refine bound_congr (right_map_cell F X b N k r j hr hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine uniform_sum_bound scalarBody N (scalarData F X r j) (S*R) one (le_refl one) ?_
  refine .allI (.impI ?_)
  let a : PTm (n+1) := var 0
  let Δ := lt a (Syn.shift N) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let X' := Syn.shift X
  let b' := Syn.shift b
  let N' := Syn.shift N
  let k' := Syn.shift k
  let S' := Syn.shift S
  let R' := Syn.shift R
  let r' := Syn.shift r
  let j' := Syn.shift j
  have hf' : Δ ⊢[PRAAx] entriesBounded F' b' N' S' := by
    simpa only [Δ, F', b', N', S', Fm.shift, Syn.shift, subst_entriesBounded] using hf.shift.wk
  have hx' : Δ ⊢[PRAAx] entriesBounded X' N' k' R' := by
    simpa only [Δ, X', N', k', R', Fm.shift, Syn.shift, subst_entriesBounded] using hx.shift.wk
  have ha : Δ ⊢[PRAAx] lt a N' := Prf.hyp0
  have f := entry_bound_at F' b' N' S' r' a hf' (Order.shift_lt hr).wk ha
  have x := entry_bound_at X' N' k' R' a j' hx' ha (Order.shift_lt hj).wk
  simpa only [Δ, a, F', X', b', N', k', S', R', r', j', Syn.shift, subst_scalarData, PTm.subst_mul,
    PTm.subst_succ, PTm.subst_zero] using
    bound_congr (scalar_body_at F' X' r' j' a).eqSymm (.eqRefl _) (.eqRefl _) (bounded_product_one f x)

/-- Entry distances of two rectangular factors bound the actual product entry at the same denominator. -/
theorem map_cell_distance (F G X Y b N k S R P C D r j : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hg : Γ ⊢[PRAAx] entriesBounded G b N S)
    (hx : Γ ⊢[PRAAx] entriesBounded X N k R) (hf : Γ ⊢[PRAAx] entriesClose F G b N P D)
    (hy : Γ ⊢[PRAAx] entriesClose X Y N k C D)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] distanceBounded (cell (rightMap F X b N k) r j) (cell (rightMap G Y b N k) r j)
      (N*(P*R+S*C)) D := by
  refine distance_congr (right_map_cell F X b N k r j hr hj).eqSymm
    (right_map_cell G Y b N k r j hr hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine sum_distance scalarBody scalarBody N (scalarData F X r j) (scalarData G Y r j) (P*R+S*C) D hD ?_
  refine .allI (.impI ?_)
  let a : PTm (n+1) := var 0
  let Δ := lt a (Syn.shift N) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let G' := Syn.shift G
  let X' := Syn.shift X
  let Y' := Syn.shift Y
  let b' := Syn.shift b
  let N' := Syn.shift N
  let k' := Syn.shift k
  let S' := Syn.shift S
  let R' := Syn.shift R
  let P' := Syn.shift P
  let C' := Syn.shift C
  let D' := Syn.shift D
  let r' := Syn.shift r
  let j' := Syn.shift j
  have hg' : Δ ⊢[PRAAx] entriesBounded G' b' N' S' := by
    simpa only [Δ, G', b', N', S', Fm.shift, Syn.shift, subst_entriesBounded] using hg.shift.wk
  have hx' : Δ ⊢[PRAAx] entriesBounded X' N' k' R' := by
    simpa only [Δ, X', N', k', R', Fm.shift, Syn.shift, subst_entriesBounded] using hx.shift.wk
  have hf' : Δ ⊢[PRAAx] entriesClose F' G' b' N' P' D' := by
    simpa only [Δ, F', G', b', N', P', D', Fm.shift, Syn.shift, subst_entriesClose] using hf.shift.wk
  have hy' : Δ ⊢[PRAAx] entriesClose X' Y' N' k' C' D' := by
    simpa only [Δ, X', Y', N', k', C', D', Fm.shift, Syn.shift, subst_entriesClose] using hy.shift.wk
  have ha : Δ ⊢[PRAAx] lt a N' := Prf.hyp0
  have d : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
  have rBound : Δ ⊢[PRAAx] lt r' b' := (Order.shift_lt hr).wk
  have jBound : Δ ⊢[PRAAx] lt j' k' := (Order.shift_lt hj).wk
  have g := entry_bound_at G' b' N' S' r' a hg' rBound ha
  have x := entry_bound_at X' N' k' R' a j' hx' ha jBound
  have f := entry_close_at F' G' b' N' P' D' r' a hf' rBound ha
  have y := entry_close_at X' Y' N' k' C' D' a j' hy' ha jBound
  simpa only [Δ, a, F', G', X', Y', b', N', k', S', R', P', C', D', r', j', Syn.shift,
    subst_scalarData, PTm.subst_mul, PTm.subst_add] using
    distance_congr (scalar_body_at F' X' r' j' a).eqSymm (scalar_body_at G' Y' r' j' a).eqSymm
      (.eqRefl _) (.eqRefl _) (product_distance _ _ _ _ P' C' D' R' S' d f y x g)

/-- Decode any valid stacked row as its actual class and filling index. -/
theorem stacked_address_at (F X c b N k r j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r (b*c)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (stackedRows F X c b N k) r j ≐
      cell (classRows F X b N k (quo r b)) (rem r b) j := by
  have pos := Common.pos_of_one_le hb
  have d := div_mod_at (x := r) pos
  exact (cell_congr (.eqRefl _) d.andE₁ (.eqRefl _)).eqTrans
    (stacked_row_at F X c b N k (quo r b) (rem r b) j hb (Division.quo_lt_of_lt_mul pos hr) d.andE₂ hj)

private theorem stacked_bound_at (F X c b N k S R r j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S) (hx : Γ ⊢[PRAAx] classEntriesBounded X c N k R)
    (hr : Γ ⊢[PRAAx] lt r (b*c)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (cell (stackedRows F X c b N k) r j) (N*(S*R)) one := by
  have pos := Common.pos_of_one_le hb
  have classBound := class_entry_bounds_at X c N k R (quo r b) hx (Division.quo_lt_of_lt_mul pos hr)
  exact bound_congr (stacked_address_at F X c b N k r j hb hr hj).eqSymm (.eqRefl _) (.eqRefl _)
    (map_cell_bound F (entry X (quo r b)) b N k S R (rem r b) j hf classBound (div_mod_at (x := r) pos).andE₂ hj)

private theorem stacked_distance_at (F G X Y c b N k S R P C D r j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) (hg : Γ ⊢[PRAAx] entriesBounded G b N S)
    (hx : Γ ⊢[PRAAx] classEntriesBounded X c N k R) (hf : Γ ⊢[PRAAx] entriesClose F G b N P D)
    (hy : Γ ⊢[PRAAx] classEntriesClose X Y c N k C D)
    (hr : Γ ⊢[PRAAx] lt r (b*c)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] distanceBounded (cell (stackedRows F X c b N k) r j) (cell (stackedRows G Y c b N k) r j)
      (N*(P*R+S*C)) D := by
  have pos := Common.pos_of_one_le hb
  have hp := Division.quo_lt_of_lt_mul pos hr
  have classBound := class_entry_bounds_at X c N k R (quo r b) hx hp
  have classDist := class_entry_distances_at X Y c N k C D (quo r b) hy hp
  exact distance_congr (stacked_address_at F X c b N k r j hb hr hj).eqSymm
    (stacked_address_at G Y c b N k r j hb hr hj).eqSymm (.eqRefl _) (.eqRefl _)
    (map_cell_distance F G (entry X (quo r b)) (entry Y (quo r b)) b N k S R P C D (rem r b) j hD hg
      classBound hf classDist (div_mod_at (x := r) pos).andE₂ hj)

/-- A uniform bound on the actual stacked filling values. -/
theorem stacked_entries_bounded (F X c b N k S R : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S) (hx : Γ ⊢[PRAAx] classEntriesBounded X c N k R) :
    Γ ⊢[PRAAx] entriesBounded (stackedRows F X c b N k) (b*c) k (N*(S*R)) := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (t : PTm n) := Syn.shift (Syn.shift t)
  let Δ := lt (var 0) (sh k) :: (lt (var 0) (Syn.shift (b*c)) :: Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] lt (var 1) (sh (b*c)) :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift (b*c)) Prf.hyp0).wk
  have hr' : Δ ⊢[PRAAx] lt (var 1) (sh b*sh c) := by simpa only [sh, Syn.shift, PTm.subst_mul] using hr
  have hj : Δ ⊢[PRAAx] lt (var 0) (sh k) := Prf.hyp0
  have hb' : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le (Order.shift_one_le hb).wk).wk
  have hf' : Δ ⊢[PRAAx] entriesBounded (sh F) (sh b) (sh N) (sh S) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_entriesBounded, List.map_cons] using hf.shift.wk.shift.wk
  have hx' : Δ ⊢[PRAAx] classEntriesBounded (sh X) (sh c) (sh N) (sh k) (sh R) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_classEntriesBounded, List.map_cons] using hx.shift.wk.shift.wk
  simpa only [Δ, sh, Syn.shift, subst_stackedRows, PTm.subst_mul, PTm.subst_zero, PTm.subst_succ,
    Syn.subst_var, Fin.succ_zero_eq_one] using
    stacked_bound_at (sh F) (sh X) (sh c) (sh b) (sh N) (sh k) (sh S) (sh R) (var 1) (var 0) hb' hf' hx' hr' hj

/-- Corresponding stacked filling values vary at the same rational denominator when both factors vary. -/
theorem stacked_entries_close (F G X Y c b N k S R P C D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) (hg : Γ ⊢[PRAAx] entriesBounded G b N S)
    (hx : Γ ⊢[PRAAx] classEntriesBounded X c N k R) (hf : Γ ⊢[PRAAx] entriesClose F G b N P D)
    (hy : Γ ⊢[PRAAx] classEntriesClose X Y c N k C D) :
    Γ ⊢[PRAAx] entriesClose (stackedRows F X c b N k) (stackedRows G Y c b N k) (b*c) k (N*(P*R+S*C)) D := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (t : PTm n) := Syn.shift (Syn.shift t)
  let Δ := lt (var 0) (sh k) :: (lt (var 0) (Syn.shift (b*c)) :: Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] lt (var 1) (sh (b*c)) :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift (b*c)) Prf.hyp0).wk
  have hr' : Δ ⊢[PRAAx] lt (var 1) (sh b*sh c) := by simpa only [sh, Syn.shift, PTm.subst_mul] using hr
  have hj : Δ ⊢[PRAAx] lt (var 0) (sh k) := Prf.hyp0
  have hb' : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le (Order.shift_one_le hb).wk).wk
  have hD' : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le (Order.shift_one_le hD).wk).wk
  have hg' : Δ ⊢[PRAAx] entriesBounded (sh G) (sh b) (sh N) (sh S) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_entriesBounded, List.map_cons] using hg.shift.wk.shift.wk
  have hx' : Δ ⊢[PRAAx] classEntriesBounded (sh X) (sh c) (sh N) (sh k) (sh R) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_classEntriesBounded, List.map_cons] using hx.shift.wk.shift.wk
  have hf' : Δ ⊢[PRAAx] entriesClose (sh F) (sh G) (sh b) (sh N) (sh P) (sh D) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_entriesClose, List.map_cons] using hf.shift.wk.shift.wk
  have hy' : Δ ⊢[PRAAx] classEntriesClose (sh X) (sh Y) (sh c) (sh N) (sh k) (sh C) (sh D) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_classEntriesClose, List.map_cons] using hy.shift.wk.shift.wk
  simpa only [Δ, sh, Syn.shift, subst_stackedRows, PTm.subst_mul, PTm.subst_add,
    Syn.subst_var, Fin.succ_zero_eq_one] using
    stacked_distance_at (sh F) (sh G) (sh X) (sh Y) (sh c) (sh b) (sh N) (sh k) (sh S) (sh R)
      (sh P) (sh C) (sh D) (var 1) (var 0) hb' hD' hg' hx' hf' hy' hr' hj

private theorem same_entries_close (F b N D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] entriesClose F F b N zero D := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (t : PTm n) := Syn.shift (Syn.shift t)
  let Δ := lt (var 0) (sh N) :: (lt (var 0) (Syn.shift b) :: Γ.map Fm.shift).map Fm.shift
  have d : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le (Order.shift_one_le hD).wk).wk
  simpa only [Δ, sh, Syn.shift, subst_cell, PTm.subst_zero, Syn.subst_var, Fin.succ_zero_eq_one] using
    distance_refl_zero (cell (sh F) (var 1) (var 0)) (sh D) d

/-- Transport an entry bound along an equality of coded matrices. -/
theorem entries_bounded_congr {A B b N R : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B) (bound : Γ ⊢[PRAAx] entriesBounded A b N R) :
    Γ ⊢[PRAAx] entriesBounded B b N R := by
  simpa [subst_entriesBounded] using
    Prf.eqSubst (entriesBounded (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
      ![A, b, N, R] ![B, b, N, R]
      (fun i => by fin_cases i <;> first | exact h | exact .eqRefl _)
      (by simpa [subst_entriesBounded] using bound)

/-- Transport an entry distance bound along equal matrices and equal numerators. -/
theorem entries_close_congr {A A' B B' b N C C' D : PTm n}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') (hc : Γ ⊢[PRAAx] C ≐ C')
    (bound : Γ ⊢[PRAAx] entriesClose A B b N C D) :
    Γ ⊢[PRAAx] entriesClose A' B' b N C' D := by
  simpa [subst_entriesClose, vec6_5] using
    Prf.eqSubst (entriesClose (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Fm PTm 6)
      ![A, B, b, N, C, D] ![A', B', b, N, C', D]
      (fun i => by fin_cases i <;> first | exact ha | exact hb | exact hc | exact .eqRefl _)
      (by simpa [subst_entriesClose, vec6_5] using bound)

/-- When the integral filling matrix is fixed, only the coordinate variation contributes. -/
theorem fixed_filling_entries_close (F X Y c b N k S R C D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (hx : Γ ⊢[PRAAx] classEntriesBounded X c N k R) (hy : Γ ⊢[PRAAx] classEntriesClose X Y c N k C D) :
    Γ ⊢[PRAAx] entriesClose (stackedRows F X c b N k) (stackedRows F Y c b N k) (b*c) k (N*(S*C)) D :=
  entries_close_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (stacked_entries_close F F X Y c b N k S R zero C D hb hD hf hx (same_entries_close F b N D hD) hy)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortRowsVariation
