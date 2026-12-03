import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicShiftedOrbit

/-!
# Distribute the computed coefficient convolution over the original orbit

Each contribution to a stored convolution coefficient is acted on by
the original cyclic vector at that coefficient's exponent. Finite
Fubini turns the result into contributions grouped by the original
left factor's coefficient.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicConvolutionOrbit

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData)
open GaussianRationalFiniteSum (sum sum_congr_bounded multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini
  (rowFirst columnFirst columnSumBody column_sum_at column columnBody column_entry fubini)
open GaussianRationalFiberVandermonde (fields productData field_at subst_fields subst_productData)
open GaussianRationalPolynomialProduct
  (product subst_product product_lookup contribution subst_contribution contributionBody contribution_body_at)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot)
open GaussianMonicCyclicBasis (orbit subst_orbit)
open GaussianMonicShiftedOrbit
  (weighted weighted_cell weighted_term_at subst_orbitTable subst_column)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def exponentValue (F m c x j L r k : PTm n) : PTm n :=
  entry (orbit F m c x (j+slot L k)) r

ipra_subst exponentValue [subst_orbit,subst_entry,subst_slot,PTm.subst_add]

private def datum (F m c x j L r P Q M : PTm n) : PTm n :=
  pairT (productData F m c x j) (productData L r P Q M)

ipra_subst datum [subst_pairT,subst_productData]

private def contributionTerm (F m c x j L r P Q M i k : PTm n) : PTm n :=
  qmul (exponentValue F m c x j L r k) (contribution P Q M k i)

ipra_subst contributionTerm [GaussianRationalHorner.subst_qmul,subst_exponentValue,subst_contribution]

private def contributionGrid : PTm 3 :=
  contributionTerm (fields (fstT (var 2)) 0) (fields (fstT (var 2)) 1)
    (fields (fstT (var 2)) 2) (fields (fstT (var 2)) 3) (fields (fstT (var 2)) 4)
    (fields (sndT (var 2)) 0) (fields (sndT (var 2)) 1) (fields (sndT (var 2)) 2)
    (fields (sndT (var 2)) 3) (fields (sndT (var 2)) 4) (var 0) (var 1)

private theorem fields_congr_at {b b' : PTm n} (h : Γ ⊢[PRAAx] b ≐ b') (f : Fin 5) :
    Γ ⊢[PRAAx] fields b f ≐ fields b' f := by
  simpa only [subst_fields,Syn.subst_var,Syn.inst_zero] using
    Prf.eqCongr1 (fields (var 0 : PTm (n+1)) f) h

private theorem data_left_at (F m c x j L r P Q M : PTm n) (f : Fin 5) :
    Γ ⊢[PRAAx] fields (fstT (datum F m c x j L r P Q M)) f ≐
      (![F,m,c,x,j] : Fin 5 → PTm n) f :=
  (fields_congr_at (fst_pair _ _) f).eqTrans (field_at F m c x j f)

private theorem data_right_at (F m c x j L r P Q M : PTm n) (f : Fin 5) :
    Γ ⊢[PRAAx] fields (sndT (datum F m c x j L r P Q M)) f ≐
      (![L,r,P,Q,M] : Fin 5 → PTm n) f :=
  (fields_congr_at (snd_pair _ _) f).eqTrans (field_at L r P Q M f)

private theorem grid_term_at (F m c x j L r P Q M i k : PTm n) : Γ ⊢[PRAAx]
    inst3 contributionGrid i k (datum F m c x j L r P Q M) ≐ contributionTerm F m c x j L r P Q M i k := by
  simp only [inst3,contributionGrid,subst_contributionTerm,subst_fields,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have lh := data_left_at (Γ := Γ) F m c x j L r P Q M
  have rh := data_right_at (Γ := Γ) F m c x j L r P Q M
  ipra_congr (contributionTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) (var 11) : PTm 12)
    with [lh 0,lh 1,lh 2,lh 3,lh 4,rh 0,rh 1,rh 2,rh 3,rh 4,.eqRefl i,.eqRefl k]

private theorem one_column (F m c x j L r P Q N M k : PTm n) : Γ ⊢[PRAAx]
    column contributionGrid k N (datum F m c x j L r P Q M) ≐
      qmul (exponentValue F m c x j L r k) (GaussianRationalPolynomialProduct.coefficient P Q M N k) := by
  let Z := datum F m c x j L r P Q M
  let A := exponentValue F m c x j L r k
  let Y := GaussianRationalPolynomialProduct.data P Q M k
  unfold column GaussianRationalPolynomialProduct.coefficient
  refine (GaussianRationalFiniteSum.sum_congr_bounded (columnBody contributionGrid)
    (multiplyBody contributionBody) N (pairT k Z) (pairT A Y) (.allI (.impI ?_))).eqTrans
      (sum_multiply contributionBody A N Y)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let m' := Syn.shift m
  let c' := Syn.shift c
  let x' := Syn.shift x
  let j' := Syn.shift j
  let L' := Syn.shift L
  let r' := Syn.shift r
  let P' := Syn.shift P
  let Q' := Syn.shift Q
  let M' := Syn.shift M
  let k' := Syn.shift k
  let i : PTm (n+1) := var 0
  let A' := exponentValue F' m' c' x' j' L' r' k'
  let Y' := GaussianRationalPolynomialProduct.data P' Q' M' k'
  have low := (column_entry (Γ := Δ) contributionGrid i k' (datum F' m' c' x' j' L' r' P' Q' M')).eqTrans
    (grid_term_at F' m' c' x' j' L' r' P' Q' M' i k')
  have high := (multiply_body_at (Γ := Δ) contributionBody A' i Y').eqTrans
    (qmul_congr (.eqRefl _) (contribution_body_at P' Q' M' k' i))
  simpa only [Δ,Z,A,Y,F',m',c',x',j',L',r',P',Q',M',k',i,A',Y',Syn.shift,subst_pairT,subst_datum,
    subst_exponentValue,GaussianRationalPolynomialProduct.subst_data] using low.eqTrans high.eqSymm

/-- The original convolution, with each contribution grouped by the
original coefficient of the first factor. -/
def groupedOrbit (F m c x j r P Q N M : PTm n) : PTm n :=
  rowFirst contributionGrid (succ N) (succ (N+M)) (datum F m c x j (succ (N+M)) r P Q M)

theorem product_orbit_exchange (F m c x j r P Q N M : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] cell (weighted F m c x (succ (N+M)) j (product P Q N M)) r zero ≐
      groupedOrbit F m c x j r P Q N M := by
  let L := succ (N+M)
  let X := datum F m c x j L r P Q M
  let C := product P Q N M
  have e : Γ ⊢[PRAAx] scalarDot (GaussianMonicShiftedOrbit.orbitTable F m c x L j)
      (GaussianMonicCompanionAction.column C L) L r zero ≐ columnFirst contributionGrid (succ N) L X := by
    unfold scalarDot columnFirst
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let m' := Syn.shift m
    let c' := Syn.shift c
    let x' := Syn.shift x
    let j' := Syn.shift j
    let r' := Syn.shift r
    let P' := Syn.shift P
    let Q' := Syn.shift Q
    let N' := Syn.shift N
    let M' := Syn.shift M
    let L' := succ (N'+M')
    let X' := datum F' m' c' x' j' L' r' P' Q' M'
    let C' := product P' Q' N' M'
    let k : PTm (n+1) := var 0
    have kk : Δ ⊢[PRAAx] lt k L' := by
      simpa only [Δ,L,L',N',M',k,Syn.shift,PTm.subst_add,ConciseIPRA.PTm.subst_succ] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt k (Syn.shift L))
    have low := (weighted_term_at (Γ := Δ) F' m' c' x' L' j' C' r' k (Order.shift_lt hr).wk kk).eqTrans
      (qmul_congr (.eqRefl _) (product_lookup P' Q' N' M' k (Order.le_of_lt_succ kk)))
    have high := (column_sum_at (Γ := Δ) contributionGrid k (succ N') X').eqTrans
      (one_column F' m' c' x' j' L' r' P' Q' (succ N') M' k)
    simpa only [Δ,L,X,C,F',m',c',x',j',r',P',Q',N',M',L',X',C',k,Syn.shift,subst_pairT,subst_datum,
      subst_scalarData,subst_orbitTable,subst_column,subst_product,PTm.subst_add,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using low.eqTrans high.eqSymm
  exact (weighted_cell F m c x L j C r hr).eqTrans
    (e.eqTrans (GaussianRationalFubini.fubini contributionGrid (succ N) L X).eqSymm)

open GaussianRationalHorner (qzero qadd subst_qzero)
open GaussianRationalSyntheticDivision (qmul_zero_right qadd_congr qzero_add)
open GaussianRationalFiniteSum (sum_canonical sum_index_congr subst_sum)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms)
open GaussianRationalFubini (row rowBody row_entry row_sum_at rowSumBody subst_row)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalLinearProduct (padded_inside padded_outside padded_congr)
open GaussianPolynomialMultiplicationMatrix (slot_range)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qadd_zero_right)
open GaussianPolynomialMonicCompanion (subst_values)

private theorem slot_add (N M i k : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ N))
    (hk : Γ ⊢[PRAAx] lt k (succ M)) : Γ ⊢[PRAAx]
    slot (succ (N+M)) (i+k) ≐ slot (succ N) i+slot (succ M) k := by
  have ni : Γ ⊢[PRAAx] N ≐ i+slot (succ N) i := by
    unfold slot
    exact (succ_inj ((eq_add_of_le hi).eqTrans (by ipra_ring)))
  have mk : Γ ⊢[PRAAx] M ≐ k+slot (succ M) k := by
    unfold slot
    exact (succ_inj ((eq_add_of_le hk).eqTrans (by ipra_ring)))
  have e : Γ ⊢[PRAAx] succ (N+M) ≐ succ (i+k)+(slot (succ N) i+slot (succ M) k) := by
    exact (congrSucc (congrAdd ni mk)).eqTrans (by ipra_ring)
  exact Common.monus_of_eq e

private theorem contribution_left_zero (F m c x j r P Q N M i k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k i) : Γ ⊢[PRAAx]
    contributionTerm F m c x j (succ (N+M)) r P Q M i k ≐ qzero :=
  (qmul_congr (.eqRefl _) (GaussianRationalPolynomialProduct.contribution_outside _ _ _ _ _ hk)).eqTrans
    (qmul_zero_right _)

private theorem contribution_right_zero (F m c x j r P Q N M i k : PTm n) : Γ ⊢[PRAAx]
    contributionTerm F m c x j (succ (N+M)) r P Q M i (i+(succ M+k)) ≐ qzero := by
  have left : Γ ⊢[PRAAx] le i (i+(succ M+k)) := le_add_right _ _
  have tail : Γ ⊢[PRAAx] le (succ M) (succ M+k) := le_add_right _ _
  have e := (GaussianRationalPolynomialProduct.contribution_inside (Γ := Γ) P Q M (i+(succ M+k)) i left).eqTrans
    ((qmul_congr (.eqRefl _) ((padded_congr (.eqRefl _) (.eqRefl _) (add_monus' (succ M+k) i)).eqTrans
      (padded_outside Q (succ M) (succ M+k) tail))).eqTrans (qmul_zero_right _))
  exact (qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _)

private theorem contribution_middle (F m c x j r P Q N M i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ N)) (hk : Γ ⊢[PRAAx] lt k (succ M)) : Γ ⊢[PRAAx]
    contributionTerm F m c x j (succ (N+M)) r P Q M i (i+k) ≐
      qmul (entry P i) (qmul (exponentValue F m c x (j+slot (succ N) i) (succ M) r k) (entry Q k)) := by
  have arg : Γ ⊢[PRAAx] j+slot (succ (N+M)) (i+k) ≐ (j+slot (succ N) i)+slot (succ M) k :=
    (congrAdd (.eqRefl _) (slot_add N M i k hi hk)).eqTrans (add_assoc _ _ _).eqSymm
  have orbitMatch : Γ ⊢[PRAAx] exponentValue F m c x j (succ (N+M)) r (i+k) ≐
      exponentValue F m c x (j+slot (succ N) i) (succ M) r k := by
    unfold exponentValue
    ipra_congr (entry (orbit (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
      with [.eqRefl F,.eqRefl m,.eqRefl c,.eqRefl x,arg,.eqRefl r]
  have a := (GaussianRationalPolynomialProduct.contribution_inside (Γ := Γ) P Q M (i+k) i (le_add_right _ _)).eqTrans
    (qmul_congr (.eqRefl _) ((padded_congr (.eqRefl _) (.eqRefl _) (add_monus' k i)).eqTrans
      (padded_inside Q (succ M) k hk)))
  exact (qmul_congr orbitMatch a).eqTrans ((qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _)))

private theorem row_at_offset (F m c x j L r P Q M i a k : PTm n) : Γ ⊢[PRAAx]
    inst2 (offB (rowBody contributionGrid)) k (pairT a (pairT i (datum F m c x j L r P Q M))) ≐
      contributionTerm F m c x j L r P Q M i (a+k) :=
  (offset_at _ _ _ _).eqTrans ((row_entry _ _ _ _).eqTrans (grid_term_at _ _ _ _ _ _ _ _ _ _ _ _))

/-- Each grouped row is the original coefficient times the orbit
evaluation of the second factor, with its precise exponent shift. -/
theorem grouped_row (F m c x j r P Q N M i : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] row contributionGrid i (succ (N+M)) (datum F m c x j (succ (N+M)) r P Q M) ≐
      qmul (entry P i) (cell (weighted F m c x (succ M) (j+slot (succ N) i) Q) r zero) := by
  let L := succ (N+M)
  let S := succ M
  let t := monus N i
  let X := datum F m c x j L r P Q M
  let Z := pairT i X
  let b := rowBody contributionGrid
  let a := offB b
  let Y := pairT i Z
  let J := j+slot (succ N) i
  let A := GaussianMonicShiftedOrbit.orbitTable F m c x S J
  let C := GaussianMonicCompanionAction.column Q S
  let U := scalarData A C r zero
  have cut : Γ ⊢[PRAAx] L ≐ i+(S+t) := by
    have e := eq_add_of_le (Order.le_of_lt_succ hi)
    exact (congrSucc (congrAdd e (.eqRefl _))).eqTrans (by dsimp [S,t]; ipra_ring)
  have before : Γ ⊢[PRAAx] sum b i Z ≐ qzero := by
    apply sum_zero_of_terms
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift i) :: Γ.map Fm.shift
    let X' := datum (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift j)
      (succ (Syn.shift N+Syn.shift M)) (Syn.shift r) (Syn.shift P) (Syn.shift Q) (Syn.shift M)
    have e := (row_entry (Γ := Δ) contributionGrid (Syn.shift i) (var 0) X').eqTrans
      ((grid_term_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
        (contribution_left_zero _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0))
    simpa only [Δ,X',Z,X,L,b,Syn.shift,subst_datum,subst_pairT,subst_qzero,PTm.subst_add,
      ConciseIPRA.PTm.subst_succ] using e
  have after : Γ ⊢[PRAAx] sum (offB a) t (pairT S Y) ≐ qzero := by
    apply sum_zero_of_terms
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift t) :: Γ.map Fm.shift
    let X' := datum (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift j)
      (succ (Syn.shift N+Syn.shift M)) (Syn.shift r) (Syn.shift P) (Syn.shift Q) (Syn.shift M)
    let Z' := pairT (Syn.shift i) X'
    let Y' := pairT (Syn.shift i) Z'
    let k : PTm (n+1) := var 0
    have e := (offset_at (Γ := Δ) a (succ (Syn.shift M)) k Y').eqTrans
      ((row_at_offset (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift j)
          (succ (Syn.shift N+Syn.shift M)) (Syn.shift r) (Syn.shift P) (Syn.shift Q) (Syn.shift M)
          (Syn.shift i) (Syn.shift i) (succ (Syn.shift M)+k)).eqTrans
        (contribution_right_zero _ _ _ _ _ _ _ _ _ _ _ _))
    simpa only [Δ,Z',X',Y',k,Syn.shift,S,Y,Z,X,L,subst_datum,subst_pairT,subst_qzero,PTm.subst_add,
      ConciseIPRA.PTm.subst_succ] using e
  have middle : Γ ⊢[PRAAx] sum a S Y ≐ qmul (entry P i) (sum scalarBody S U) := by
    refine (GaussianRationalFiniteSum.sum_congr_bounded a (multiplyBody scalarBody) S Y
      (pairT (entry P i) U) (.allI (.impI ?_))).eqTrans (sum_multiply scalarBody (entry P i) S U)
    let Δ := lt (var 0) (Syn.shift S) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let m' := Syn.shift m
    let c' := Syn.shift c
    let x' := Syn.shift x
    let j' := Syn.shift j
    let r' := Syn.shift r
    let P' := Syn.shift P
    let Q' := Syn.shift Q
    let N' := Syn.shift N
    let M' := Syn.shift M
    let i' := Syn.shift i
    let k : PTm (n+1) := var 0
    let S' := succ M'
    let L' := succ (N'+M')
    let J' := j'+slot (succ N') i'
    let A' := GaussianMonicShiftedOrbit.orbitTable F' m' c' x' S' J'
    let C' := GaussianMonicCompanionAction.column Q' S'
    let U' := scalarData A' C' r' zero
    have ii : Δ ⊢[PRAAx] lt i' (succ N') := by
      simpa only [Δ,i',N',Fm.shift,Syn.shift,subst_lt,ConciseIPRA.PTm.subst_succ] using hi.shift.wk
    have kk : Δ ⊢[PRAAx] lt k S' := by
      simpa only [Δ,k,S,S',M',Syn.shift,ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt k (Syn.shift S))
    have e := (row_at_offset (Γ := Δ) F' m' c' x' j' L' r' P' Q' M' i' i' k).eqTrans
      (contribution_middle F' m' c' x' j' r' P' Q' N' M' i' k ii kk)
    have h := (multiply_body_at (Γ := Δ) scalarBody (entry P' i') k U').eqTrans
      (qmul_congr (.eqRefl _) (weighted_term_at F' m' c' x' S' J' Q' r' k (Order.shift_lt hr).wk kk))
    simpa only [Δ,A',C',U',S',L',J',F',m',c',x',j',r',P',Q',N',M',i',k,U,A,C,S,L,J,Y,Z,X,
      Syn.shift,subst_datum,subst_pairT,subst_scalarData,subst_orbitTable,subst_column,subst_entry,
      subst_slot,PTm.subst_add,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using e.eqTrans h.eqSymm
  have left := (sum_index_congr (Γ := Γ) b cut (.eqRefl Z)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split b i (S+t) Z)
  have right := (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) a S t Y).eqTrans
    ((qadd_congr (.eqRefl _) after).eqTrans (qadd_zero_right _ (sum_canonical a S Y)))
  have done := (qadd_congr before right).eqTrans (qzero_add _ (sum_canonical a S Y))
  exact left.eqTrans (done.eqTrans (middle.eqTrans (qmul_congr (.eqRefl _)
    (weighted_cell F m c x S J Q r hr).eqSymm)))

open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianMonicShiftedOrbit (subst_weighted)

private def shiftedRowTerm (F m c x j N r P Q M i : PTm n) : PTm n :=
  qmul (entry P i) (cell (weighted F m c x (succ M) (j+slot (succ N) i) Q) r zero)

ipra_subst shiftedRowTerm [GaussianRationalHorner.subst_qmul,subst_entry,subst_cell,subst_weighted,
  subst_slot,PTm.subst_add,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ]

private def shiftedRowBody : PTm 2 :=
  shiftedRowTerm (fields (fstT (var 1)) 0) (fields (fstT (var 1)) 1) (fields (fstT (var 1)) 2)
    (fields (fstT (var 1)) 3) (fields (fstT (var 1)) 4)
    (fields (sndT (var 1)) 0) (fields (sndT (var 1)) 1) (fields (sndT (var 1)) 2)
    (fields (sndT (var 1)) 3) (fields (sndT (var 1)) 4) (var 0)

/-- Sum over the original left coefficients and the shifted right
orbit evaluation. -/
def shiftedSum (F m c x j r P Q N M : PTm n) : PTm n :=
  sum shiftedRowBody (succ N) (datum F m c x j N r P Q M)

theorem shifted_term_at (F m c x j N r P Q M i : PTm n) : Γ ⊢[PRAAx]
    inst2 shiftedRowBody i (datum F m c x j N r P Q M) ≐
      qmul (entry P i) (cell (weighted F m c x (succ M) (j+slot (succ N) i) Q) r zero) := by
  simp only [inst2,shiftedRowBody,subst_shiftedRowTerm,subst_fields,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have lh := data_left_at (Γ := Γ) F m c x j N r P Q M
  have rh := data_right_at (Γ := Γ) F m c x j N r P Q M
  change Γ ⊢[PRAAx] shiftedRowTerm _ _ _ _ _ _ _ _ _ _ i ≐ shiftedRowTerm F m c x j N r P Q M i
  ipra_congr (shiftedRowTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) : PTm 11)
    with [lh 0,lh 1,lh 2,lh 3,lh 4,rh 0,rh 1,rh 2,rh 3,rh 4,.eqRefl i]

/-- The actual coefficient convolution acts by composing the original
weight evaluations, at any original shift. -/
theorem product_weighted_orbit (F m c x j r P Q N M : PTm n) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    cell (weighted F m c x (succ (N+M)) j (product P Q N M)) r zero ≐ shiftedSum F m c x j r P Q N M := by
  refine (product_orbit_exchange F m c x j r P Q N M hr).eqTrans ?_
  unfold groupedOrbit rowFirst shiftedSum
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (succ (Syn.shift N)) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let m' := Syn.shift m
  let c' := Syn.shift c
  let x' := Syn.shift x
  let j' := Syn.shift j
  let r' := Syn.shift r
  let P' := Syn.shift P
  let Q' := Syn.shift Q
  let N' := Syn.shift N
  let M' := Syn.shift M
  let L' := succ (N'+M')
  let i : PTm (n+1) := var 0
  let X' := datum F' m' c' x' j' L' r' P' Q' M'
  have e := (row_sum_at (Γ := Δ) contributionGrid i L' X').eqTrans
    (grouped_row F' m' c' x' j' r' P' Q' N' M' i (Order.shift_lt hr).wk Prf.hyp0)
  simpa only [Δ,F',m',c',x',j',r',P',Q',N',M',L',i,X',Syn.shift,subst_datum,subst_pairT,
    PTm.subst_add,ConciseIPRA.PTm.subst_succ] using
    e.eqTrans (shifted_term_at F' m' c' x' j' N' r' P' Q' M' i).eqSymm

theorem actual_product_weighted_orbit_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
    (lt (var 5) (var 1) ⟶
      cell (weighted (var 0) (var 1) (var 2) (var 3) (succ (var 8+var 9)) (var 4)
        (product (var 6) (var 7) (var 8) (var 9))) (var 5) zero ≐
      shiftedSum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)) :=
  closeUniv 10 (.impI (product_weighted_orbit _ _ _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianMonicConvolutionOrbit
