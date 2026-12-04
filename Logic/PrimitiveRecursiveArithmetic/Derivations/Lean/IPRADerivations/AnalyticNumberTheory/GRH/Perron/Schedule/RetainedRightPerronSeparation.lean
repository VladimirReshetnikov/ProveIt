import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightContourEulerRows
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows

/-! Exact interchange of the original sampled right-contour window
and the literal positive prime-power indices in the Euler observation. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qnegative subst_qnegative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum sum_congr_bounded termsEqual multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (row rowBody row_entry rowFirst rowSumBody row_sum_at
  column columnBody column_entry columnFirst columnSumBody column_sum_at fubini)
open GaussianRationalSumSegments (segment segment_lookup subst_segment)
open ComplexQuarticVariation (weightedPhase subst_weightedPhase)
open ComplexQuarticDyadicTail (dyadic subst_dyadic)
open RetainedPrimePowerEulerName (clock charClock shell subst_clock subst_charClock subst_shell sample_at)
open RetainedPrimePowerEulerLine (prefixSample body body_at term subst_term)
open RetainedPrimePowerCoefficients (coefficient subst_coefficient)
open RetainedRightContourRootSum (rowWeight weightRows weight_lookup subst_weightRows)
open RetainedRightContourValueTransfer (productBody product_at window_index)
open RetainedRightContourEulerRows (signedEulerWindow signedEulerValue signedEulerRows subst_signedEulerRows
  signed_euler_row_at)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (s q ordinal S H a W : PTm n) : PTm n := pack ![s,q,ordinal,S,H,a,W]
private def field (k : Fin 7) (x : PTm n) : PTm n := at1 (projections 7 k) x
private theorem subst_field {m : ℕ} (σ : Fin n → PTm m) (k : Fin 7) (x : PTm n) :
    Syn.subst σ (field k x) = field k (Syn.subst σ x) := at1_subst _ _ _

ipra_subst data [subst_pack]

private theorem field_at (s q ordinal S H a W : PTm n) (k : Fin 7) :
    Γ ⊢[PRAAx] field k (data s q ordinal S H a W) ≐ (![s,q,ordinal,S,H,a,W] : Fin 7 → PTm n) k :=
  projections_pack _ k

private def cellValue (s q ordinal S H j w N : PTm n) : PTm n :=
  qmul (qnegative w) (term q ordinal (charClock s) (clock s) (clock s) (clock s) j (S*H) S N)

ipra_subst cellValue

private def cell : PTm 3 :=
  let x := var 2
  cellValue (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x)
    (field 5 x+var 0) (entry (field 6 x) (var 0)) (succ (var 1))

private theorem cell_at (s q ordinal S H a W i j : PTm n) :
    Γ ⊢[PRAAx] inst3 cell i j (data s q ordinal S H a W) ≐
      cellValue s q ordinal S H (a+i) (entry W i) (succ j) := by
  simp only [cell,inst3,subst_cellValue,subst_field,subst_entry,PTm.subst_add,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  let get := field_at (Γ := Γ) s q ordinal S H a W
  ipra_congr (cellValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) : PTm 8)
    with [get 0,get 1,get 2,get 3,get 4,congrAdd (get 5) (.eqRefl i),
      LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (get 6) (.eqRefl i),.eqRefl (succ j)]

private theorem row_factor (s q ordinal S H a W i X : PTm n) :
    Γ ⊢[PRAAx] row cell i X (data s q ordinal S H a W) ≐ qmul (qnegative (entry W i))
      (prefixSample X q ordinal (charClock s) (clock s) (clock s) (clock s) (a+i) (S*H) S) := by
  let T := RetainedPrimePowerEulerLine.data q ordinal (charClock s) (clock s) (clock s) (clock s) (a+i) (S*H) S
  let w := qnegative (entry W i)
  refine (GaussianRationalFiniteSum.sum_congr_bounded (rowBody cell) (multiplyBody body) X
    (pairT i (data s q ordinal S H a W)) (pairT w T) (.allI (.impI ?_))).eqTrans
    (sum_multiply body w X T)
  let sh (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh X) :: Γ.map Fm.shift
  let c := clock (sh s)
  let d := charClock (sh s)
  let y := data (sh s) (sh q) (sh ordinal) (sh S) (sh H) (sh a) (sh W)
  let v := qnegative (entry (sh W) (sh i))
  let B := RetainedPrimePowerEulerLine.data (sh q) (sh ordinal) d c c c (sh a+sh i) (sh S*sh H) (sh S)
  have e := (row_entry (Γ := Δ) cell (sh i) j y).eqTrans
    (cell_at (sh s) (sh q) (sh ordinal) (sh S) (sh H) (sh a) (sh W) (sh i) j)
  have f := (multiply_body_at (Γ := Δ) body v j B).eqTrans (qmul_congr (.eqRefl _)
    (body_at (sh q) (sh ordinal) d c c c (sh a+sh i) (sh S*sh H) (sh S) j))
  simpa only [termsEqual,Δ,j,sh,Syn.shift,T,w,y,v,B,d,c,subst_pairT,subst_data,
    subst_qnegative,subst_entry,RetainedPrimePowerEulerLine.subst_data,subst_clock,subst_charClock,
    PTm.subst_add,PTm.subst_mul] using e.eqTrans f.eqSymm

/-- The exact weighted Euler sample equals the coefficient-first fold with
its prescribed cutoff `4^(s+5)` and no ordinate-dependent retiming. -/
private theorem euler_window_columns (p s y h q ordinal S H U : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    let a := monus (S*H) U
    let M := two*U
    let X := dyadic (shell s)
    let W := segment (weightRows p y h S H) a M
    Γ ⊢[PRAAx] signedEulerWindow p s y h q ordinal S H U ≐
      columnFirst cell M X (data s q ordinal S H a W) := by
  let a := monus (S*H) U
  let M := two*U
  let X := dyadic (shell s)
  let W := segment (weightRows p y h S H) a M
  let A := segment (signedEulerRows s q ordinal S H) a M
  let T := data s q ordinal S H a W
  refine (GaussianRationalFiniteSum.sum_congr_bounded productBody (rowSumBody cell) M (pairT W A) (pairT X T)
    (.allI (.impI ?_))).eqTrans (GaussianRationalFubini.fubini cell M X T)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (two*sh U) :: Γ.map Fm.shift
  let a' := monus (sh S*sh H) (sh U)
  let W' := segment (weightRows (sh p) (sh y) (sh h) (sh S) (sh H)) a' (two*sh U)
  let E := signedEulerRows (sh s) (sh q) (sh ordinal) (sh S) (sh H)
  let A' := segment E a' (two*sh U)
  let C := dyadic (shell (sh s))
  let T' := data (sh s) (sh q) (sh ordinal) (sh S) (sh H) a' W'
  have hUs : Δ ⊢[PRAAx] le (sh U) (sh S*sh H) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hU.shift.wk
  have hi : Δ ⊢[PRAAx] lt i (two*sh U) := Prf.hyp0
  have hj := window_index (sh S) (sh H) (sh U) i hUs hi
  have ea := (segment_lookup E a' (two*sh U) i hi).eqTrans
    ((signed_euler_row_at (sh s) (sh q) (sh ordinal) (sh S) (sh H) (a'+i) hj).eqTrans
      (negative_congr (sample_at (sh s) (sh q) (sh ordinal) (a'+i) (sh S*sh H) (sh S))))
  let v := entry W' i
  let P := RetainedPrimePowerEulerName.sample (sh s) (sh q) (sh ordinal) (a'+i) (sh S*sh H) (sh S)
  have swap : Δ ⊢[PRAAx] qmul v (qnegative P) ≐ qmul (qnegative v) P :=
    (qmul_commutative _ _).eqTrans ((negative_product P v).eqSymm.eqTrans
      ((negative_congr (qmul_commutative _ _)).eqTrans (negative_product v P)))
  have e := (product_at W' A' i).eqTrans ((qmul_congr (.eqRefl _) ea).eqTrans swap)
  have f := (row_sum_at (Γ := Δ) cell i C T').eqTrans
    (row_factor (sh s) (sh q) (sh ordinal) (sh S) (sh H) a' W' i C)
  simpa only [termsEqual,T,W,A,a,M,X,Δ,i,sh,Syn.shift,T',C,W',A',a',E,
    subst_data,subst_pairT,subst_segment,subst_weightRows,subst_signedEulerRows,subst_dyadic,subst_shell,
    PTm.subst_monus,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero] using e.eqTrans f.eqSymm

/-- The original oriented weight at a row times the sampled factor
`N^(-2-it)`, before multiplication by its character and logarithm. -/
def scalarCell (s S H j w N : PTm n) : PTm n :=
  qmul w (weightedPhase (clock s) (clock s) two one j (S*H) S N)

ipra_subst scalarCell [two,one,PTm.subst_succ,PTm.subst_zero]

def scalarBody : PTm 2 :=
  let x := sndT (var 1)
  scalarCell (field 0 x) (field 3 x) (field 4 x) (field 5 x+var 0)
    (entry (field 6 x) (var 0)) (fstT (var 1))

private def scalarSum (s q ordinal S H a W M N : PTm n) : PTm n :=
  sum scalarBody M (pairT N (data s q ordinal S H a W))

ipra_subst scalarSum

private theorem scalar_body_at (s q ordinal S H a W i N : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarBody i (pairT N (data s q ordinal S H a W)) ≐
      scalarCell s S H (a+i) (entry W i) N := by
  simp only [scalarBody,inst2,subst_scalarCell,subst_field,subst_entry,PTm.subst_add,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let D := data s q ordinal S H a W
  have get (k : Fin 7) : Γ ⊢[PRAAx] field k (sndT (pairT N D)) ≐ (![s,q,ordinal,S,H,a,W] : Fin 7 → PTm n) k := by
    have p : Γ ⊢[PRAAx] field k (sndT (pairT N D)) ≐ field k D := by
      ipra_congr (field k (var 0) : PTm 1) with [snd_pair N D] using [subst_field]
    exact p.eqTrans (field_at s q ordinal S H a W k)
  ipra_congr (scalarCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [get 0,get 3,get 4,congrAdd (get 5) (.eqRefl i),
      LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (get 6) (.eqRefl i),fst_pair N D]

private theorem cell_factor (s q ordinal S H j w N : PTm n) :
    Γ ⊢[PRAAx] cellValue s q ordinal S H j w N ≐
      qmul (qnegative (coefficient q ordinal (charClock s) (clock s) N)) (scalarCell s S H j w N) := by
  let c := coefficient q ordinal (charClock s) (clock s) N
  let phase := weightedPhase (clock s) (clock s) two one j (S*H) S N
  have swap := (qmul_associative (Γ := Γ) w c phase).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative w c) (.eqRefl phase)).eqTrans (qmul_associative c w phase))
  exact (negative_product w (qmul c phase)).eqSymm.eqTrans
    ((negative_congr swap).eqTrans (negative_product c (qmul w phase)))

private theorem column_factor (s q ordinal S H a W M j : PTm n) :
    Γ ⊢[PRAAx] column cell j M (data s q ordinal S H a W) ≐
      qmul (qnegative (coefficient q ordinal (charClock s) (clock s) (succ j)))
        (scalarSum s q ordinal S H a W M (succ j)) := by
  let T := data s q ordinal S H a W
  let C := qnegative (coefficient q ordinal (charClock s) (clock s) (succ j))
  refine (GaussianRationalFiniteSum.sum_congr_bounded (columnBody cell) (multiplyBody scalarBody)
    M (pairT j T) (pairT C (pairT (succ j) T)) (.allI (.impI ?_))).eqTrans
    (sum_multiply scalarBody C M (pairT (succ j) T))
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh M) :: Γ.map Fm.shift
  let T' := data (sh s) (sh q) (sh ordinal) (sh S) (sh H) (sh a) (sh W)
  let N := succ (sh j)
  let C' := qnegative (coefficient (sh q) (sh ordinal) (charClock (sh s)) (clock (sh s)) N)
  have e := (column_entry (Γ := Δ) cell i (sh j) T').eqTrans
    ((cell_at (sh s) (sh q) (sh ordinal) (sh S) (sh H) (sh a) (sh W) i (sh j)).eqTrans
      (cell_factor (sh s) (sh q) (sh ordinal) (sh S) (sh H) (sh a+i) (entry (sh W) i) N))
  have f := (multiply_body_at (Γ := Δ) scalarBody C' i (pairT N T')).eqTrans
    (qmul_congr (.eqRefl _) (scalar_body_at (sh s) (sh q) (sh ordinal) (sh S) (sh H) (sh a) (sh W) i N))
  simpa only [termsEqual,T,C,Δ,i,sh,Syn.shift,T',N,C',subst_data,subst_pairT,subst_qnegative,
    subst_coefficient,subst_charClock,subst_clock,PTm.subst_succ] using e.eqTrans f.eqSymm

/-- Scalar sampled Perron multiplier at coefficient index N, on the
same selected window and original kernel clock as the signed Euler fold. -/
def scalarPerronWindow (p s y h S H U N : PTm n) : PTm n :=
  let a := monus (S*H) U
  let M := two*U
  scalarSum s zero zero S H a (segment (weightRows p y h S H) a M) M N

/-- Original scalar quadrature row, read at its full-mesh ordinate. -/
theorem scalar_perron_row_at (p s y h S H U N i : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hi : Γ ⊢[PRAAx] lt i (two*U)) :
    let a := monus (S*H) U
    let j := a+i
    let W := segment (weightRows p y h S H) a (two*U)
    Γ ⊢[PRAAx] inst2 scalarBody i (pairT N (data s zero zero S H a W)) ≐
      scalarCell s S H j (rowWeight p y h S H j) N := by
  let a := monus (S*H) U
  let j := a+i
  let W := segment (weightRows p y h S H) a (two*U)
  have hj := window_index S H U i hU hi
  have w : Γ ⊢[PRAAx] entry W i ≐ rowWeight p y h S H j :=
    (segment_lookup _ _ _ _ hi).eqTrans (weight_lookup p y h S H j hj)
  refine (scalar_body_at s zero zero S H a W i N).eqTrans ?_
  ipra_congr (scalarCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl s,.eqRefl S,.eqRefl H,.eqRefl j,w,.eqRefl N]

private theorem scalar_sum_remove_character (s q ordinal S H a W M N : PTm n) :
    Γ ⊢[PRAAx] scalarSum s q ordinal S H a W M N ≐ scalarSum s zero zero S H a W M N := by
  refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody M
    (pairT N (data s q ordinal S H a W)) (pairT N (data s zero zero S H a W)) (.allI (.impI ?_))
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh M) :: Γ.map Fm.shift
  have e := scalar_body_at (Γ := Δ) (sh s) (sh q) (sh ordinal) (sh S) (sh H) (sh a) (sh W) i (sh N)
  have f := scalar_body_at (Γ := Δ) (sh s) zero zero (sh S) (sh H) (sh a) (sh W) i (sh N)
  simpa only [termsEqual,Δ,i,sh,Syn.shift,subst_pairT,subst_data,PTm.subst_zero] using e.eqTrans f.eqSymm

def coefficientBody : PTm 2 :=
  let T := sndT (var 1)
  let s := field 0 T
  let N := succ (var 0)
  qmul (qnegative (coefficient (field 1 T) (field 2 T) (charClock s) (clock s) N))
    (sum scalarBody (fstT (var 1)) (pairT N T))

private theorem coefficient_body_at (s q ordinal S H a W M j : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficientBody j (pairT M (data s q ordinal S H a W)) ≐
      qmul (qnegative (coefficient q ordinal (charClock s) (clock s) (succ j)))
        (scalarSum s q ordinal S H a W M (succ j)) := by
  simp only [coefficientBody,inst2,subst_qmul,subst_qnegative,subst_coefficient,subst_charClock,subst_clock,
    subst_field,subst_fstT,subst_sndT,GaussianRationalFiniteSum.subst_sum,subst_pairT,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let D := data s q ordinal S H a W
  have get (k : Fin 7) : Γ ⊢[PRAAx] field k (sndT (pairT M D)) ≐ (![s,q,ordinal,S,H,a,W] : Fin 7 → PTm n) k := by
    have p : Γ ⊢[PRAAx] field k (sndT (pairT M D)) ≐ field k D := by
      ipra_congr (field k (var 0) : PTm 1) with [snd_pair M D] using [subst_field]
    exact p.eqTrans (field_at s q ordinal S H a W k)
  apply qmul_congr
  · ipra_congr (qnegative (coefficient (var 0) (var 1) (charClock (var 2)) (clock (var 2)) (var 3)) : PTm 4)
      with [get 1,get 2,get 0,.eqRefl (succ j)]
  · exact GaussianRationalFiniteSum.sum_index_congr scalarBody (fst_pair M D)
      (congrPairT (.eqRefl _) (snd_pair M D))

/-- Data of the exact coefficient-first right contour fold. -/
def perronData (p s y h q ordinal S H U : PTm n) : PTm n :=
  let a := monus (S*H) U
  let M := two*U
  pairT M (data s q ordinal S H a (segment (weightRows p y h S H) a M))

ipra_subst perronData [two,one,PTm.subst_succ,PTm.subst_zero]

/-- Each successive outer index reads the original character/log
coefficient times the scalar sampled Perron multiplier. -/
theorem perron_summand_at (p s y h q ordinal S H U j : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficientBody j (perronData p s y h q ordinal S H U) ≐
      qmul (qnegative (coefficient q ordinal (charClock s) (clock s) (succ j)))
        (scalarPerronWindow p s y h S H U (succ j)) :=
  (coefficient_body_at _ _ _ _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (scalar_sum_remove_character _ _ _ _ _ _ _ _ _))

/-- The coefficient-first finite Perron expression with the original
prime-power indices and literal character/log sample at each index. -/
def primePowerPerronFold (p s y h q ordinal S H U : PTm n) : PTm n :=
  sum coefficientBody (dyadic (shell s)) (perronData p s y h q ordinal S H U)

/-- Bounded iPRA Fubini and finite multiplication identify the original
signed Euler window with its coefficient-first sampled Perron sum. -/
theorem euler_window_prime_power_fold (p s y h q ordinal S H U : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] signedEulerWindow p s y h q ordinal S H U ≐ primePowerPerronFold p s y h q ordinal S H U := by
  let a := monus (S*H) U
  let M := two*U
  let X := dyadic (shell s)
  let W := segment (weightRows p y h S H) a M
  let T := data s q ordinal S H a W
  refine (euler_window_columns p s y h q ordinal S H U hU).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded (columnSumBody cell) coefficientBody X
      (pairT M T) (pairT M T) (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Δ := lt j (dyadic (shell (sh s))) :: Γ.map Fm.shift
  let a' := monus (sh S*sh H) (sh U)
  let M' := two*sh U
  let W' := segment (weightRows (sh p) (sh y) (sh h) (sh S) (sh H)) a' M'
  let T' := data (sh s) (sh q) (sh ordinal) (sh S) (sh H) a' W'
  have e := (column_sum_at (Γ := Δ) cell j M' T').eqTrans
    (column_factor (sh s) (sh q) (sh ordinal) (sh S) (sh H) a' W' M' j)
  have f := coefficient_body_at (Γ := Δ) (sh s) (sh q) (sh ordinal) (sh S) (sh H) a' W' M' j
  simpa only [termsEqual,T,W,M,a,X,Δ,j,sh,Syn.shift,T',W',M',a',subst_data,subst_pairT,subst_segment,
    subst_weightRows,subst_dyadic,subst_shell,PTm.subst_monus,PTm.subst_mul,two,one,
    PTm.subst_succ,PTm.subst_zero] using e.eqTrans f.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronSeparation
