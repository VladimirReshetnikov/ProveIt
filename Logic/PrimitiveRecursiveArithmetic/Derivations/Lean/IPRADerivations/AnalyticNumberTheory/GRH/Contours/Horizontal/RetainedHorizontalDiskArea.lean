import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalPoleArea
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalFiniteAverage

/-!
# Area of the literal disk-masked horizontal pole score

Exchange the sums over mesh height, real node, and root occurrence. The
original disk selection bit is constant on a pole grid for each occurrence,
so its contribution is bounded by its bit times the per-occurrence area.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskArea

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalPassingMark (quadratureCount valueRounding)
open RetainedHorizontalCostBoxCount (subst_quadratureCount subst_valueRounding subst_poleAt)
open RetainedHorizontalForbiddenHeight (subst_reportHeightDivisions)
open RetainedHorizontalCostBoxes (poleAt)
open RetainedHorizontalCostFold (diskData countBody count_body_at diskCount rowTotal row_body_at sideTotal
  side_body_at subst_diskData)
open RetainedHorizontalCostSample (reportPoint subst_reportPoint)
open RetainedHorizontalCostDiskMask (diskBit)
open RetainedHorizontalFiniteAverage (markedPoleTotal pole_body_at poleMass)
open RetainedHorizontalPoleArea (original_pole_grid_mass_le)
open RetainedHorizontalCostDyadicLayers (poleMatrix poleData subst_poleData pole_matrix_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def maskMatrix (A : PTm 3) (B : PTm 2) : PTm 3 :=
  inst2 B (var 1) (fstT (var 2))*inst3 A (var 0) (var 1) (sndT (var 2))

private theorem mask_matrix_at (A : PTm 3) (B : PTm 2) (i j x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (maskMatrix A B) i j (pairT x y) ≐ inst2 B j x*inst3 A i j y := by
  have expose : inst3 (maskMatrix A B) i j (pairT x y) =
      inst2 B j (fstT (pairT x y))*inst3 A i j (sndT (pairT x y)) := by
    change Syn.subst ![i, j, pairT x y]
      (inst2 B (var 1) (fstT (var 2))*inst3 A (var 0) (var 1) (sndT (var 2))) = _
    simp only [PTm.subst_mul, subst_inst2, subst_inst3, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [expose]
  exact congrMul (congrInst2 B (.eqRefl _) (fst_pair x y))
    (congrInst3 A (.eqRefl _) (.eqRefl _) (snd_pair x y))

private theorem row_at (A : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB A) j (pairT i x) ≐ inst3 A i j x := by
  rw [inst2_rowB]
  exact congrInst3 A (fst_pair i x) (.eqRefl j) (snd_pair i x)

private theorem col_at (A : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB A) i (pairT j x) ≐ inst3 A i j x := by
  rw [inst2_colB]
  exact congrInst3 A (.eqRefl i) (fst_pair j x) (snd_pair j x)

/-- A fixed column mask factors out after summing the column. -/
private theorem mask_column_sum (A : PTm 3) (B : PTm 2) (j I x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (maskMatrix A B)) j (pairT I (pairT x y)) ≐
      inst2 B j x*inst2 (pB A) j (pairT I y) := by
  refine (pB_at _ j I (pairT x y)).eqTrans ?_
  refine (sum_scale_bounded (colB (maskMatrix A B)) (colB A) I (inst2 B j x)
    (pairT j y) (pairT j (pairT x y)) (.allI (.impI ?_))).eqTrans
    (congrMul (.eqRefl _) (pB_at A j I y).eqSymm)
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (sh I) :: Γ.map Fm.shift
  have read := (col_at (Γ := Δ) (maskMatrix A B) (var 0) (sh j) (pairT (sh x) (sh y))).eqTrans
    (mask_matrix_at A B (var 0) (sh j) (sh x) (sh y))
  simpa only [sh, Δ, Syn.shift, subst_pairT, subst_inst2] using
    read.eqTrans (congrMul (.eqRefl _) (col_at A (var 0) (sh j) (sh y)).eqSymm)

private def nodeTable (top : Bool) : PTm 3 :=
  let x := sndT (var 2)
  let R := sndT x
  poleAt (fstT x) R (fstT (var 2)) (var 0) (entry R (var 1)) top

private theorem node_at (J R b i k : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (nodeTable top) i k (pairT b (pairT J R)) ≐
      poleAt J R b i (entry R k) top := by
  simp only [nodeTable, inst3, subst_poleAt, subst_fstT, subst_sndT, subst_entry, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have x := snd_pair (Γ := Γ) b (pairT J R)
  ipra_congr (poleAt (var 0) (var 1) (var 2) (var 3) (entry (var 1) (var 4)) top : PTm 5)
    with [x.fstE, x.sndE, fst_pair b (pairT J R), .eqRefl i, .eqRefl k]
    using [subst_poleAt]

private def heightTable (top : Bool) : PTm 3 :=
  let R := sndT (var 2)
  inst2 (oB (poleMatrix top)) (var 0)
    (pairT (quadratureCount R) (poleData (fstT (var 2)) R (entry R (var 1))))

private theorem height_at (J R b k : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (heightTable top) b k (pairT J R) ≐
      inst2 (oB (poleMatrix top)) b (pairT (quadratureCount R) (poleData J R (entry R k))) := by
  simp only [heightTable, inst3, subst_inst2, subst_pairT, subst_quadratureCount, subst_poleData,
    subst_fstT, subst_sndT, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  ipra_congr (inst2 (oB (poleMatrix top)) (var 0)
      (pairT (quadratureCount (var 2)) (poleData (var 1) (var 2) (entry (var 2) (var 3)))) : PTm 4)
    with [.eqRefl b, fst_pair J R, snd_pair J R, .eqRefl k]
    using [subst_inst2, subst_quadratureCount, subst_poleData]

private theorem node_column_eq_height (J R b k : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (pB (nodeTable top)) k (pairT (quadratureCount R) (pairT b (pairT J R))) ≐
      inst3 (heightTable top) b k (pairT J R) := by
  let Q := quadratureCount R
  let A := nodeTable top
  let D := poleMatrix top
  refine (pB_at A k Q (pairT b (pairT J R))).eqTrans ?_
  refine (sum_congr_bounded (colB A) (rowB D) (pairT k (pairT b (pairT J R)))
    (pairT b (poleData J R (entry R k))) Q (.allI (.impI ?_))).eqTrans
    ((oB_at D b Q (poleData J R (entry R k))).eqSymm.eqTrans (height_at J R b k top).eqSymm)
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (sh Q) :: Γ.map Fm.shift
  have left := (col_at (Γ := Δ) A (var 0) (sh k) (pairT (sh b) (pairT (sh J) (sh R)))).eqTrans
    (node_at (sh J) (sh R) (sh b) (var 0) (sh k) top)
  let r := entry (sh R) (sh k)
  have right := (row_at (Γ := Δ) D (sh b) (var 0) (poleData (sh J) (sh R) r)).eqTrans
    (pole_matrix_at (sh J) (sh R) r (sh b) (var 0) top)
  simpa only [sh, Δ, r, Syn.shift, subst_pairT, subst_poleData, subst_entry] using left.eqTrans right.eqSymm

private theorem height_column_eq_grid (J R k : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (pB (heightTable top)) k
      (pairT (succ (reportHeightDivisions R)) (pairT J R)) ≐
      RetainedHorizontalCostDyadicLayers.poleMass J R (entry R k) top := by
  let N := succ (reportHeightDivisions R)
  let A := heightTable top
  let D := poleMatrix top
  refine (pB_at A k N (pairT J R)).eqTrans ?_
  refine sum_congr_bounded (colB A) (oB D) (pairT k (pairT J R))
    (pairT (quadratureCount R) (poleData J R (entry R k))) N (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  have read := (col_at (Γ := Δ) A (var 0) (sh k) (pairT (sh J) (sh R))).eqTrans
    (height_at (sh J) (sh R) (var 0) (sh k) top)
  simpa only [sh, Δ, Syn.shift, subst_pairT, subst_poleData, subst_entry, subst_quadratureCount] using read

private theorem literal_row_eq_node_row (J R a b i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] rowTotal J R a (valueRounding R) (reportPoint J R b (quadratureCount R) i top) top ≐
      inst2 (oB (maskMatrix (nodeTable top) (countBody top))) i
        (pairT (length R) (pairT (diskData J R a) (pairT b (pairT J R)))) := by
  let S := length R
  let A := nodeTable top
  let B := countBody top
  let x := diskData J R a
  let y := pairT b (pairT J R)
  refine (Prf.eqTrans ?_ (oB_at (maskMatrix A B) i S (pairT x y)).eqSymm)
  unfold rowTotal
  refine sum_congr_bounded _ (rowB (maskMatrix A B)) _ (pairT i (pairT x y)) S (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh S) :: Γ.map Fm.shift
  let X := diskData (sh J) (sh R) (sh a)
  let Y := pairT (sh b) (pairT (sh J) (sh R))
  have left := row_body_at (Γ := Δ) (sh J) (sh R) (sh a) (valueRounding (sh R))
    (reportPoint (sh J) (sh R) (sh b) (quadratureCount (sh R)) (sh i) top) j top
  have right := (row_at (Γ := Δ) (maskMatrix A B) (sh i) j (pairT X Y)).eqTrans
    ((mask_matrix_at A B (sh i) j X Y).eqTrans
      (congrMul (count_body_at (sh J) (sh R) (sh a) j top) (node_at (sh J) (sh R) (sh b) (sh i) j top)))
  simpa only [A, B, x, y, X, Y, sh, Δ, j, Syn.shift, subst_pairT, subst_diskData,
    RetainedHorizontalCostFold.subst_rowData, subst_valueRounding, subst_reportPoint,
    subst_quadratureCount] using left.eqTrans right.eqSymm

private theorem literal_side_eq_height_row (J R a b : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] sideTotal J R a b (quadratureCount R) (valueRounding R) top ≐
      inst2 (oB (maskMatrix (heightTable top) (countBody top))) b
        (pairT (length R) (pairT (diskData J R a) (pairT J R))) := by
  let S := length R
  let Q := quadratureCount R
  let A := nodeTable top
  let H := heightTable top
  let B := countBody top
  let x := diskData J R a
  let y := pairT J R
  let z := pairT b y
  let L := maskMatrix A B
  let M := maskMatrix H B
  have rows : Γ ⊢[PRAAx] sideTotal J R a b Q (valueRounding R) top ≐
      ap2 (sumF (oB L)) Q (pairT S (pairT x z)) := by
    unfold sideTotal
    refine sum_congr_bounded _ _ _ _ Q (.allI (.impI ?_))
    let sh (t : PTm n) := Syn.shift t
    let Δ := lt (var 0) (sh Q) :: Γ.map Fm.shift
    have read := (side_body_at (Γ := Δ) (sh J) (sh R) (sh a) (sh b)
      (quadratureCount (sh R)) (valueRounding (sh R)) (var 0) top).eqTrans
      (literal_row_eq_node_row (sh J) (sh R) (sh a) (sh b) (var 0) top)
    simpa only [L, A, B, S, Q, x, y, z, sh, Δ, Syn.shift, subst_pairT,
      subst_diskData, subst_length, subst_quadratureCount, subst_valueRounding,
      RetainedHorizontalCostFold.subst_sideData] using read
  refine rows.eqTrans ((fubini L Q S (pairT x z)).eqTrans ?_)
  refine (sum_congr_bounded (pB L) (rowB M) (pairT Q (pairT x z))
    (pairT b (pairT x y)) S (.allI (.impI ?_))).eqTrans (oB_at M b S (pairT x y)).eqSymm
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (sh S) :: Γ.map Fm.shift
  let X := diskData (sh J) (sh R) (sh a)
  let Y := pairT (sh J) (sh R)
  have left := (mask_column_sum (Γ := Δ) A B (var 0) (quadratureCount (sh R)) X (pairT (sh b) Y)).eqTrans
    (congrMul (.eqRefl _) (node_column_eq_height (sh J) (sh R) (sh b) (var 0) top))
  have right := (row_at (Γ := Δ) M (sh b) (var 0) (pairT X Y)).eqTrans
    (mask_matrix_at H B (sh b) (var 0) X Y)
  simpa only [A, H, B, x, y, z, X, Y, sh, Δ, Q, L, M, Syn.shift, subst_pairT,
    subst_diskData, subst_quadratureCount] using left.eqTrans right.eqSymm

private def signMass (J R a : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (oB (maskMatrix (heightTable top) (countBody top))))
    (succ (reportHeightDivisions R)) (pairT (length R) (pairT (diskData J R a) (pairT J R)))

private theorem literal_mass_split (J R a c : PTm n) :
    Γ ⊢[PRAAx] poleMass J R a c ≐ signMass J R a true+signMass J R c false := by
  let N := succ (reportHeightDivisions R)
  let A (top : Bool) := oB (maskMatrix (heightTable top) (countBody top))
  let x (a : PTm n) := pairT (length R) (pairT (diskData J R a) (pairT J R))
  refine (Prf.eqTrans ?_ (PairedSum.sum_mix (A true) (A false) N (x a) (x c)))
  unfold poleMass
  refine sum_congr_bounded _ _ _ _ N (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  let X (h : PTm (n+1)) := pairT (length (sh R)) (pairT (diskData (sh J) (sh R) h) (pairT (sh J) (sh R)))
  have left := pole_body_at (Γ := Δ) (sh J) (sh R) (sh a) (sh c) (var 0)
  have pair := congrAdd (literal_side_eq_height_row (Γ := Δ) (sh J) (sh R) (sh a) (var 0) true)
    (literal_side_eq_height_row (sh J) (sh R) (sh c) (var 0) false)
  have read := PairedSum.mix_at (Γ := Δ) (A true) (A false) (var 0) (X (sh a)) (X (sh c))
  simpa only [markedPoleTotal, Δ, sh, x, X, A, Syn.shift, subst_pairT, subst_diskData, subst_length,
    RetainedHorizontalFiniteAverage.subst_poleData] using left.eqTrans (pair.eqTrans read.eqSymm)

private def capBody (B : PTm 2) : PTm 2 :=
  fstT (var 1)*inst2 B (var 0) (sndT (var 1))

private theorem cap_at (B : PTm 2) (i K x : PTm n) :
    Γ ⊢[PRAAx] inst2 (capBody B) i (pairT K x) ≐ K*inst2 B i x := by
  simp only [capBody, inst2, PTm.subst_mul, subst_sndT, subst_fstT, Syn.subst_var, Syn.subst_subst,
    subst_vecCons, subst_vecEmpty, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (fst_pair K x) (congrInst2 B (.eqRefl _) (snd_pair K x))

private theorem sign_mass_le (J R a : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] le (signMass J R a top)
      ((num 19*(succ (reportHeightDivisions R)*quadratureCount R*valueRounding R))*diskCount J R a top) := by
  let N := succ (reportHeightDivisions R)
  let S := length R
  let B := countBody top
  let H := heightTable top
  let M := maskMatrix H B
  let x := diskData J R a
  let y := pairT J R
  let K := num 19*(N*quadratureCount R*valueRounding R)
  have total : Γ ⊢[PRAAx] ap2 (sumF (capBody B)) S (pairT K x) ≐ K*diskCount J R a top := by
    refine sum_scale_bounded (capBody B) B S K x (pairT K x) (.allI (.impI ?_))
    simpa only [Syn.shift, subst_pairT] using cap_at B (var 0) (Syn.shift K) (Syn.shift x)
  apply le_congr (fubini M N S (pairT x y)).eqSymm total
  refine sum_le_params (pB M) (capBody B) (pairT N (pairT x y)) (pairT K x) S (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh S) :: Γ.map Fm.shift
  let X := diskData (sh J) (sh R) (sh a)
  let Y := pairT (sh J) (sh R)
  let P := succ (reportHeightDivisions (sh R))
  let C := num 19*(P*quadratureCount (sh R)*valueRounding (sh R))
  have area := original_pole_grid_mass_le (Γ := Δ) (sh J) (sh R) (entry (sh R) j) top
  have read := (mask_column_sum (Γ := Δ) H B j P X Y).eqTrans
    (congrMul (.eqRefl _) (height_column_eq_grid (sh J) (sh R) j top))
  have bound := le_congr read.eqSymm ((mul_comm _ C).eqTrans (cap_at B j C X).eqSymm)
    (mul_le_mul_left (inst2 B j X) area)
  simpa only [sh, Δ, j, X, Y, P, C, K, N, x, y, Syn.shift, subst_pairT, subst_diskData,
    PTm.subst_mul, PTm.subst_num, PTm.subst_succ, subst_reportHeightDivisions,
    subst_quadratureCount, subst_valueRounding] using bound

/-- The literal signed disk-masked pole mass is at most nineteen units of
grid area per selected root occurrence. -/
theorem marked_pole_mass_le_nineteen (J R a c : PTm n) :
    Γ ⊢[PRAAx] le (poleMass J R a c)
      (num 19*(diskCount J R a true+diskCount J R c false)*
        (succ (reportHeightDivisions R)*quadratureCount R*valueRounding R)) :=
  le_congr (literal_mass_split J R a c).eqSymm (by ipra_ring)
    (add_le_add₂ (sign_mass_le J R a true) (sign_mass_le J R c false))

/-- The disk-count area allowance in the original horizontal score bound. -/
theorem marked_pole_mass_le (J R a c : PTm n) :
    Γ ⊢[PRAAx] le (poleMass J R a c)
      (num 20*(diskCount J R a true+diskCount J R c false)*
        (succ (reportHeightDivisions R)*quadratureCount R*valueRounding R)) := by
  refine le_trans (marked_pole_mass_le_nineteen J R a c) ?_
  exact le_congr (.eqRefl _) (by ipra_ring) (le_add_right _
    ((diskCount J R a true+diskCount J R c false)*
      (succ (reportHeightDivisions R)*quadratureCount R*valueRounding R)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskArea
