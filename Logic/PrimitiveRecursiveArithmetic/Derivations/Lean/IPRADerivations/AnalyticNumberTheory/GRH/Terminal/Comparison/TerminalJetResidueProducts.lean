import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraEmbedding
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.RuntimeDeterminantPermutationReading
import IPRADerivations.Core.Fubini
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyStep
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.ModArith
import Mathlib.Data.ZMod.Basic

/-!
# Finite basis multiplication modulo the jet residue precision

A finite integral basis supplies a multiplication table over the p-adic
integers. At precision `p^h`, each table entry and vector coordinate is
stored as its natural residue. The object program uses the same open
width and reads the corresponding finite contraction in `ZMod`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open StandardArithmetic (eval_sumF eval_inst2 eval_mul eval_rem)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry subst_basisProductEntry)
open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def summand (T A B i j l : PTm k) : PTm k :=
  entry A i * entry B j * basisProductEntry T i j l

private def data (T A B l : PTm k) : PTm k := pairT T (pairT A (pairT B l))

private def body : PTm 3 :=
  summand (fstT (var 2)) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (var 0) (var 1) (sndT (sndT (sndT (var 2))))

/-- The computed coordinate of the product of two vectors in the same
finite integral basis, reduced by the given positive modulus. -/
def productCoordinate (q T D A B l : PTm k) : PTm k :=
  rem (ap2 (sumF (oB body)) D (pairT D (data T A B l))) q

ipra_subst summand [subst_entry, subst_basisProductEntry]
ipra_subst data [subst_pairT]

private theorem body_at (T A B i j l : PTm k) :
    Γ ⊢[PRAAx] inst3 body i j (data T A B l) ≐ summand T A B i j l := by
  simp only [body, data, inst3, subst_summand, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) T (pairT A (pairT B l))
  have bl := (congrSnd tail).eqTrans (snd_pair A (pairT B l))
  ipra_congr (summand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair T (pairT A (pairT B l)), (congrFst tail).eqTrans (fst_pair A (pairT B l)),
      (congrFst bl).eqTrans (fst_pair B l), .eqRefl i, .eqRefl j, (congrSnd bl).eqTrans (snd_pair B l)]

private theorem term_at (T A B l : PTm k) (e : Fin k → ℕ) (i j : ℕ) :
    termValue (rowB body) ![j, termValue (pairT (num i) (data T A B l)) e] =
      termValue (summand T A B (num i) (num j) l) e := by
  conv_lhs => rw [← eval_numeral j e, ← eval_inst2, inst2_rowB]
  exact StandardArithmetic.eval_eq e ((congrInst3 body (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    (body_at T A B (num i) (num j) l))

/-- All live entries of a residue vector are zero. -/
def zeroCoordinates (A D : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift D) ⟶ entry (Syn.shift A) (var 0) ≐ zero)

ipra_subst zeroCoordinates [subst_entry, Syn.subst_shift, Syn.shift_subst]

theorem zero_coordinates_at (A D i : PTm k) (h : Γ ⊢[PRAAx] zeroCoordinates A D)
    (hi : Γ ⊢[PRAAx] lt i D) : Γ ⊢[PRAAx] entry A i ≐ zero := by
  have hiEq : Γ ⊢[PRAAx] lt i D ⟶ entry A i ≐ zero := by
    ipra_simpa_inst [zeroCoordinates, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
      ConciseIPRA.PTm.subst_zero] using
      Prf.allE i h
  exact hiEq.impE hi

theorem zero_coordinates_congr (D : PTm k) {A B : PTm k} (he : Γ ⊢[PRAAx] A ≐ B)
    (h : Γ ⊢[PRAAx] zeroCoordinates A D) : Γ ⊢[PRAAx] zeroCoordinates B D := by
  let G : Fm PTm 2 := zeroCoordinates (var 0) (var 1)
  have hA : Γ ⊢[PRAAx] G.subst ![A,D] := by
    simpa only [G, subst_zeroCoordinates, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hB := Prf.eqSubst G ![A,D] ![B,D] (fun i ↦ by
    fin_cases i
    · exact he
    · exact .eqRefl D) hA
  simpa only [G, subst_zeroCoordinates, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using hB

private theorem row_sum_zero (T A B D i l : PTm k)
    (h : Γ ⊢[PRAAx] (entry A i ≐ zero) ⋎ zeroCoordinates B D) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB body)) D (pairT i (data T A B l)) ≐ zero := by
  apply sum_zero_of_bounded
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] (entry (Syn.shift A) (Syn.shift i) ≐ zero) ⋎
      zeroCoordinates (Syn.shift B) (Syn.shift D) := by
    simpa only [Δ, Fm.shift, Fm.subst_or, Fm.subst_eq, subst_entry, subst_zeroCoordinates,
      Syn.shift, ConciseIPRA.PTm.subst_zero] using h.shift.wk
  have hTerm : Δ ⊢[PRAAx] summand (Syn.shift T) (Syn.shift A) (Syn.shift B)
      (Syn.shift i) (var 0) (Syn.shift l) ≐ zero := by
    refine .orE hs ?_ ?_
    · exact mul_eq_zero_of_left (mul_eq_zero_of_left Prf.hyp0)
    · exact mul_eq_zero_of_left (mul_eq_zero_of_right
        (zero_coordinates_at (Syn.shift B) (Syn.shift D) (var 0) Prf.hyp0 Prf.hyp0.wk))
  let x := data (Syn.shift T) (Syn.shift A) (Syn.shift B) (Syn.shift l)
  have eq : Δ ⊢[PRAAx] inst2 (rowB body) (var 0) (pairT (Syn.shift i) x) ≐ zero := by
    rw [inst2_rowB]
    exact ((congrInst3 body (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (body_at _ _ _ _ _ _)).eqTrans hTerm
  simpa only [Δ, x, Syn.shift, subst_pairT, subst_data] using eq

/-- The computed multiplication at any coordinate vanishes if either
input vector has zero entries across the residue basis. -/
theorem product_coordinate_zero (q T D A B l : PTm k)
    (h : Γ ⊢[PRAAx] zeroCoordinates A D ⋎ zeroCoordinates B D) :
    Γ ⊢[PRAAx] productCoordinate q T D A B l ≐ zero := by
  have hSum : Γ ⊢[PRAAx] ap2 (sumF (oB body)) D (pairT D (data T A B l)) ≐ zero := by
    apply sum_zero_of_bounded
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] zeroCoordinates (Syn.shift A) (Syn.shift D) ⋎
        zeroCoordinates (Syn.shift B) (Syn.shift D) := by
      simpa only [Δ, Fm.shift, Fm.subst_or, subst_zeroCoordinates, Syn.shift] using h.shift.wk
    have hz : Δ ⊢[PRAAx] (entry (Syn.shift A) (var 0) ≐ zero) ⋎
        zeroCoordinates (Syn.shift B) (Syn.shift D) :=
      .orE hs (.orI₁ (zero_coordinates_at (Syn.shift A) (Syn.shift D) (var 0) Prf.hyp0 Prf.hyp0.wk))
        (.orI₂ Prf.hyp0)
    have eq := (oB_at body (var 0) (Syn.shift D)
      (data (Syn.shift T) (Syn.shift A) (Syn.shift B) (Syn.shift l))).eqTrans
      (row_sum_zero _ _ _ _ _ _ hz)
    simpa only [Δ, Syn.shift, subst_pairT, subst_data] using eq
  exact (congrAp2 remF hSum (.eqRefl _)).eqTrans (rem_zero q)

private def columnCoefficient (T A i j l : PTm k) : PTm k :=
  entry A i * basisProductEntry T i j l

ipra_subst columnCoefficient [subst_entry, subst_basisProductEntry]

private def coefficientBody : PTm 2 :=
  columnCoefficient (fstT (var 1)) (fstT (sndT (var 1))) (var 0)
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))

/-- The unreduced coefficient of the right vector at index `j` in the
literal contraction. -/
def columnSum (T D A j l : PTm k) : PTm k :=
  ap2 (sumF coefficientBody) D (data T A j l)

ipra_subst columnSum [subst_ap2, subst_data]

private theorem coefficient_body_at (T A i j l : PTm k) :
    Γ ⊢[PRAAx] inst2 coefficientBody i (data T A j l) ≐ columnCoefficient T A i j l := by
  simp only [coefficientBody, data, inst2, subst_columnCoefficient, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have ajl := snd_pair (Γ := Γ) T (pairT A (pairT j l))
  have jl := ajl.sndE
  ipra_congr (columnCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair T _, ajl.fstE, .eqRefl i, jl.fstE, jl.sndE]

private theorem col_body_at (T A B i j l : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB body) i (pairT j (data T A B l)) ≐ summand T A B i j l := by
  rw [inst2_colB]
  exact (congrInst3 body (.eqRefl i) (fst_pair j _) (snd_pair j _)).eqTrans (body_at T A B i j l)

private theorem column_scaled_sum (T D A B j l : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (colB body)) D (pairT j (data T A B l)) ≐
      entry B j * columnSum T D A j l := by
  apply sum_scale_bounded (colB body) coefficientBody D (entry B j)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let T' := Syn.shift T
  let A' := Syn.shift A
  let B' := Syn.shift B
  let j' := Syn.shift j
  let l' := Syn.shift l
  have shuffle : Δ ⊢[PRAAx] summand T' A' B' (var 0) j' l' ≐
      entry B' j' * columnCoefficient T' A' (var 0) j' l' := by
    unfold summand columnCoefficient
    ipra_ring
  have eq := (col_body_at (Γ := Δ) T' A' B' (var 0) j' l').eqTrans
    (shuffle.eqTrans (congrMul (.eqRefl _) (coefficient_body_at T' A' (var 0) j' l').eqSymm))
  simpa only [Δ, T', A', B', j', l', Syn.shift, subst_pairT, subst_data, subst_entry] using eq

private def columnTerm (T D A B j l : PTm k) : PTm k := entry B j * columnSum T D A j l

ipra_subst columnTerm [subst_entry, subst_columnSum]

private def columnBody : PTm 2 :=
  let x := sndT (var 1)
  let ab := sndT x
  let bl := sndT ab
  columnTerm (fstT x) (fstT (var 1)) (fstT ab) (fstT bl) (var 0) (sndT bl)

private theorem column_body_at (T D A B j l : PTm k) :
    Γ ⊢[PRAAx] inst2 columnBody j (pairT D (data T A B l)) ≐ columnTerm T D A B j l := by
  simp only [columnBody, data, inst2, subst_columnTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have d := snd_pair (Γ := Γ) D (pairT T (pairT A (pairT B l)))
  have ab := d.sndE
  have bl := ab.sndE
  ipra_congr (columnTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [d.fstE, fst_pair D _, ab.fstE, bl.fstE, .eqRefl j, bl.sndE]

private theorem product_coordinate_columns (q T D A B l : PTm k) :
    Γ ⊢[PRAAx] productCoordinate q T D A B l ≐
      rem (ap2 (sumF columnBody) D (pairT D (data T A B l))) q := by
  let x := pairT D (data T A B l)
  apply congrAp2 remF _ (.eqRefl q)
  refine (fubini body D D (data T A B l)).eqTrans (sum_congr_bounded (pB body) columnBody x x D ?_)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let l' := Syn.shift l
  have eq := (pB_at (Γ := Δ) body (var 0) D' (data T' A' B' l')).eqTrans
    ((column_scaled_sum T' D' A' B' (var 0) l').eqTrans (column_body_at T' D' A' B' (var 0) l').eqSymm)
  simpa only [Δ, x, T', D', A', B', l', Syn.shift, subst_pairT, subst_data] using eq

private def columnCoefficientsBody : PTm 2 :=
  let x := sndT (var 1)
  columnSum (fstT x) (fstT (var 1)) (fstT (sndT x)) (var 0) (sndT (sndT (sndT x)))

private theorem column_coefficients_body_at (T D A B j l : PTm k) :
    Γ ⊢[PRAAx] inst2 columnCoefficientsBody j (pairT D (data T A B l)) ≐ columnSum T D A j l := by
  simp only [columnCoefficientsBody, data, inst2, subst_columnSum, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have d := snd_pair (Γ := Γ) D (pairT T (pairT A (pairT B l)))
  have ab := d.sndE
  ipra_congr (columnSum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [d.fstE, fst_pair D _, ab.fstE, .eqRefl j, ab.sndE.sndE]

/-- Contracting against the elementary right vector reads the literal
column coefficient. -/
theorem product_coordinate_elementary_right (q T D A B j l : PTm k)
    (hj : Γ ⊢[PRAAx] lt j D)
    (hB : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift B) (var 0) ≐ eqb (var 0) (Syn.shift j))) :
    Γ ⊢[PRAAx] productCoordinate q T D A B l ≐ rem (columnSum T D A j l) q := by
  let x := pairT D (data T A B l)
  refine (product_coordinate_columns q T D A B l).eqTrans (congrAp2 remF ?_ (.eqRefl q))
  refine (sum_congr_bounded columnBody (dB columnCoefficientsBody) x (pairT j x) D ?_).eqTrans
    ((sum_delta columnCoefficientsBody hj).eqTrans (column_coefficients_body_at T D A B j l))
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let j' := Syn.shift j
  let l' := Syn.shift l
  let x' := pairT D' (data T' A' B' l')
  have hCoeff : Δ ⊢[PRAAx] entry B' (var 0) ≐ eqb j' (var 0) := by
    have eq := hB.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) D')
    exact eq.eqTrans (congrMonus (.eqRefl one) (add_comm _ _))
  have target : Δ ⊢[PRAAx] inst2 (dB columnCoefficientsBody) (var 0) (pairT j' x') ≐
      eqb j' (var 0) * columnSum T' D' A' (var 0) l' := by
    rw [inst2_dB]
    exact congrMul (Common.congrEqb (fst_pair j' x') (.eqRefl _))
      ((congrInst2 columnCoefficientsBody (.eqRefl _) (snd_pair j' x')).eqTrans
        (column_coefficients_body_at T' D' A' B' (var 0) l'))
  have eq := (column_body_at (Γ := Δ) T' D' A' B' (var 0) l').eqTrans
    ((congrMul hCoeff (.eqRefl _)).eqTrans target.eqSymm)
  simpa only [Δ, x, x', T', D', A', B', j', l', Syn.shift, subst_pairT, subst_data] using eq

private def basisColumnBody : PTm 2 :=
  basisProductEntry (fstT (var 1)) (var 0) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

private theorem basis_column_body_at (T i j l : PTm k) :
    Γ ⊢[PRAAx] inst2 basisColumnBody i (pairT T (pairT j l)) ≐ basisProductEntry T i j l := by
  simp only [basisColumnBody, inst2, subst_basisProductEntry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have jl := snd_pair (Γ := Γ) T (pairT j l)
  ipra_congr (basisProductEntry (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair T _, .eqRefl i, jl.fstE, jl.sndE]

/-- A left elementary vector contracts to the stated literal
structure constant in the coefficient of each right coordinate. -/
theorem column_sum_elementary_left (T D A i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i D)
    (hA : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift A) (var 0) ≐ eqb (Syn.shift i) (var 0))) :
    Γ ⊢[PRAAx] columnSum T D A j l ≐ basisProductEntry T i j l := by
  let x := pairT T (pairT j l)
  refine (sum_congr_bounded coefficientBody (dB basisColumnBody) (data T A j l) (pairT i x) D ?_).eqTrans
    ((sum_delta basisColumnBody hi).eqTrans (basis_column_body_at T i j l))
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let T' := Syn.shift T
  let A' := Syn.shift A
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l' := Syn.shift l
  let t : PTm (k+1) := var 0
  let x' := pairT T' (pairT j' l')
  have hA' : Δ ⊢[PRAAx] entry A' t ≐ eqb i' t := hA.allOpen.wk.impE Prf.hyp0
  have source := (coefficient_body_at (Γ := Δ) T' A' t j' l').eqTrans (congrMul hA' (.eqRefl _))
  have target : Δ ⊢[PRAAx] inst2 (dB basisColumnBody) t (pairT i' x') ≐
      eqb i' t * basisProductEntry T' t j' l' := by
    rw [inst2_dB]
    exact congrMul (Common.congrEqb (fst_pair i' x') (.eqRefl t))
      ((congrInst2 basisColumnBody (.eqRefl t) (snd_pair i' x')).eqTrans
        (basis_column_body_at T' t j' l'))
  simpa only [Δ, x, x', T', A', i', j', l', t, Syn.shift, subst_pairT, subst_data] using
    source.eqTrans target.eqSymm

private def entryBody : PTm 2 := entry (var 1) (var 0)

private theorem entry_body_at (j B : PTm k) : inst2 entryBody j B = entry B j := by
  simp only [entryBody, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- If the left vector has the certified identity columns, multiply
any residue vector by it using the same literal contraction. -/
theorem product_coordinate_left_unit (q T D U B l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (hColumns : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      rem (columnSum (Syn.shift T) (Syn.shift D) (Syn.shift U) (var 0) (Syn.shift l)) (Syn.shift q) ≐
        eqb (Syn.shift l) (var 0))) :
    Γ ⊢[PRAAx] productCoordinate q T D U B l ≐ rem (entry B l) q := by
  let x := pairT D (data T U B l)
  have hM := Common.pos_of_one_le hq
  refine (product_coordinate_columns q T D U B l).eqTrans ?_
  refine (rem_sum_congr columnBody (dB entryBody) x (pairT l B) D hM ?_).eqTrans ?_
  · refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
    let q' := Syn.shift q
    let T' := Syn.shift T
    let D' := Syn.shift D
    let U' := Syn.shift U
    let B' := Syn.shift B
    let l' := Syn.shift l
    let j : PTm (k+1) := var 0
    let X := columnSum T' D' U' j l'
    have hq' : Δ ⊢[PRAAx] le one q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
    have hM' := Common.pos_of_one_le hq'
    have hCol : Δ ⊢[PRAAx] rem X q' ≐ eqb l' j := hColumns.allOpen.wk.impE Prf.hyp0
    have hl' : Δ ⊢[PRAAx] rem X q' ≐ rem (eqb l' j) q' := (rem_eq_of_eq_rem hM' hCol.eqSymm).eqSymm
    have bodyEq : Δ ⊢[PRAAx] inst2 (dB entryBody) j (pairT l' B') ≐ eqb l' j * entry B' j := by
      rw [inst2_dB, entry_body_at]
      exact congrMul (Common.congrEqb (fst_pair l' B') (.eqRefl j))
        (entry_congr (snd_pair l' B') (.eqRefl j))
    have eq := (congrAp2 remF (column_body_at (Γ := Δ) T' D' U' B' j l') (.eqRefl q')).eqTrans
      ((rem_mul_congr hM' (.eqRefl _) hl').eqTrans
        ((congrAp2 remF (mul_comm _ _) (.eqRefl q')).eqTrans
          (congrAp2 remF bodyEq.eqSymm (.eqRefl q'))))
    simpa only [Δ, x, q', T', D', U', B', l', j, Syn.shift, subst_pairT, subst_data] using eq
  · simpa only [entry_body_at] using congrAp2 remF (sum_delta entryBody (x := B) hl) (.eqRefl q)

private def scaleBody (f : PTm 2) : PTm 2 :=
  fstT (var 1) * inst2 f (var 0) (sndT (var 1))

private theorem scale_body_at (f : PTm 2) (a i x : PTm k) :
    Γ ⊢[PRAAx] inst2 (scaleBody f) i (pairT a x) ≐ a * inst2 f i x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT a x]
    (fstT (var 1) * inst2 f (var 0) (sndT (var 1))) ≐ a * inst2 f i x
  simp only [PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (fst_pair a x) (congrInst2 f (.eqRefl i) (snd_pair a x))

theorem rem_sum_factor (f g : PTm 2) (D q a x y : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift q) ≐
        rem (Syn.shift a * inst2 g (var 0) (Syn.shift y)) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) D x) q ≐ rem (a * ap2 (sumF g) D y) q := by
  have eval := scale_body_at (Γ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift)
    g (Syn.shift a) (var 0) (Syn.shift y)
  have scaled : Γ ⊢[PRAAx] ap2 (sumF (scaleBody g)) D (pairT a y) ≐ a * ap2 (sumF g) D y := by
    apply sum_scale_bounded (scaleBody g) g D a y (pairT a y)
    exact .allI (.impI (by simpa only [Syn.shift, subst_pairT] using eval))
  refine (rem_sum_congr f (scaleBody g) x (pairT a y) D (Common.pos_of_one_le hq) ?_).eqTrans
    (congrAp2 remF scaled (.eqRefl q))
  refine .allI (.impI ?_)
  have eq := (h.allOpen.wk.impE Prf.hyp0).eqTrans
    (congrAp2 remF eval.eqSymm (.eqRefl (Syn.shift q)))
  simpa only [Syn.shift, subst_pairT] using eq

/-- The live coordinates of one vector are the reduced scalar
multiples of the corresponding coordinates of the other. -/
def scaledCoordinates (q D a A S : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift D) ⟶
    entry (Syn.shift S) (var 0) ≐
      rem (Syn.shift a * entry (Syn.shift A) (var 0)) (Syn.shift q))

ipra_subst scaledCoordinates [subst_entry, subst_ap2, PTm.subst_mul, Syn.subst_shift,
  Syn.shift_subst]

private theorem column_sum_scale (q T D A S a j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] scaledCoordinates q D a A S) :
    Γ ⊢[PRAAx] rem (columnSum T D S j l) q ≐ rem (a * columnSum T D A j l) q := by
  refine rem_sum_factor coefficientBody coefficientBody D q a (data T S j l) (data T A j l) hq ?_
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let A' := Syn.shift A
  let S' := Syn.shift S
  let a' := Syn.shift a
  let j' := Syn.shift j
  let l' := Syn.shift l
  let i : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le one q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
  have hV' : Δ ⊢[PRAAx] entry S' i ≐ rem (a' * entry A' i) q' :=
    hV.allOpen.wk.impE Prf.hyp0
  have hM := Common.pos_of_one_le hq'
  have residues : Δ ⊢[PRAAx] rem (columnCoefficient T' S' i j' l') q' ≐
      rem (a' * columnCoefficient T' A' i j' l') q' := by
    unfold columnCoefficient
    exact (rem_mul_congr hM (rem_eq_of_eq_rem hM hV') (.eqRefl _)).eqTrans
      (congrAp2 remF (mul_assoc _ _ _) (.eqRefl q'))
  have eq := (congrAp2 remF (coefficient_body_at (Γ := Δ) T' S' i j' l') (.eqRefl q')).eqTrans
    (residues.eqTrans (congrAp2 remF (congrMul (.eqRefl a')
      (coefficient_body_at T' A' i j' l').eqSymm) (.eqRefl q')))
  simpa only [Δ, q', T', A', S', a', j', l', i, Syn.shift, subst_data] using eq

/-- Pull a scalar out of the left input of the exact residue product.
The modulus may be any positive natural number. -/
theorem product_coordinate_scale_left (q T D A S B a l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] scaledCoordinates q D a A S) :
    Γ ⊢[PRAAx] productCoordinate q T D S B l ≐ rem (a * productCoordinate q T D A B l) q := by
  let x := pairT D (data T S B l)
  let y := pairT D (data T A B l)
  have hM := Common.pos_of_one_le hq
  refine (product_coordinate_columns q T D S B l).eqTrans ?_
  refine (rem_sum_factor columnBody columnBody D q a x y hq ?_).eqTrans
    (rem_mul_congr hM (.eqRefl _)
      (rem_eq_of_eq_rem hM (product_coordinate_columns q T D A B l)).eqSymm)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let S' := Syn.shift S
  let B' := Syn.shift B
  let a' := Syn.shift a
  let l' := Syn.shift l
  let j : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le one q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
  have hV' : Δ ⊢[PRAAx] scaledCoordinates q' D' a' A' S' := by
    simpa only [Δ, q', D', a', A', S', Fm.shift, Syn.shift, subst_scaledCoordinates] using hV.shift.wk
  have hCol := column_sum_scale q' T' D' A' S' a' j l' hq' hV'
  have shuffle : Δ ⊢[PRAAx] entry B' j * (a' * columnSum T' D' A' j l') ≐
      a' * columnTerm T' D' A' B' j l' := by
    unfold columnTerm
    ipra_ring
  have eq := (congrAp2 remF (column_body_at (Γ := Δ) T' D' S' B' j l') (.eqRefl q')).eqTrans
    ((rem_mul_congr (Common.pos_of_one_le hq') (.eqRefl _) hCol).eqTrans
      ((congrAp2 remF shuffle (.eqRefl q')).eqTrans
        (congrAp2 remF (congrMul (.eqRefl a') (column_body_at T' D' A' B' j l').eqSymm) (.eqRefl q'))))
  simpa only [Δ, x, y, q', T', D', A', S', B', a', l', j, Syn.shift, subst_pairT, subst_data] using eq

/-- The live entries of one vector are the reduced sums of the two
other vectors' corresponding entries. -/
def addedCoordinates (q D A B S : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift D) ⟶
    entry (Syn.shift S) (var 0) ≐
      rem (entry (Syn.shift A) (var 0) + entry (Syn.shift B) (var 0)) (Syn.shift q))

ipra_subst addedCoordinates [subst_entry, subst_ap2, PTm.subst_add, Syn.subst_shift, Syn.shift_subst]

private theorem coefficient_add (q T D A B S j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] addedCoordinates q D A B S) :
    Γ ⊢[PRAAx] rem (columnSum T D S j l) q ≐
      rem (columnSum T D A j l + columnSum T D B j l) q := by
  refine rem_sum_add coefficientBody coefficientBody coefficientBody q D
    (data T S j l) (data T A j l) (data T B j l) hq (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let A' := Syn.shift A
  let B' := Syn.shift B
  let S' := Syn.shift S
  let j' := Syn.shift j
  let l' := Syn.shift l
  let i : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le one q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
  have h' : Δ ⊢[PRAAx] entry S' i ≐ rem (entry A' i + entry B' i) q' :=
    h.allOpen.wk.impE Prf.hyp0
  have hM := Common.pos_of_one_le hq'
  have expand : Δ ⊢[PRAAx] rem (columnCoefficient T' S' i j' l') q' ≐
      rem (columnCoefficient T' A' i j' l' + columnCoefficient T' B' i j' l') q' := by
    unfold columnCoefficient
    exact (rem_mul_congr hM (rem_eq_of_eq_rem hM h') (.eqRefl _)).eqTrans
      (congrAp2 remF (add_mul _ _ _) (.eqRefl q'))
  have result := (congrAp2 remF (coefficient_body_at (Γ := Δ) T' S' i j' l') (.eqRefl q')).eqTrans
    (expand.eqTrans (congrAp2 remF (congrAdd (coefficient_body_at T' A' i j' l').eqSymm
      (coefficient_body_at T' B' i j' l').eqSymm) (.eqRefl q')))
  simpa only [Δ, q', T', A', B', S', i, j', l', Syn.shift, subst_data] using result

/-- The literal contraction distributes over residue addition in its
left vector. The table entries may be arbitrary. -/
theorem product_coordinate_add_left (q T D A B S C l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] addedCoordinates q D A B S) :
    Γ ⊢[PRAAx] productCoordinate q T D S C l ≐
      rem (productCoordinate q T D A C l + productCoordinate q T D B C l) q := by
  let x := pairT D (data T S C l)
  let y := pairT D (data T A C l)
  let z := pairT D (data T B C l)
  have hM := Common.pos_of_one_le hq
  refine (product_coordinate_columns q T D S C l).eqTrans
    ((rem_sum_add columnBody columnBody columnBody q D x y z hq ?_).eqTrans
      (rem_add_congr hM
        (rem_eq_of_eq_rem hM (product_coordinate_columns q T D A C l)).eqSymm
        (rem_eq_of_eq_rem hM (product_coordinate_columns q T D B C l)).eqSymm))
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let S' := Syn.shift S
  let C' := Syn.shift C
  let l' := Syn.shift l
  let j : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le one q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
  have h' : Δ ⊢[PRAAx] addedCoordinates q' D' A' B' S' := by
    simpa only [Δ, q', D', A', B', S', Fm.shift, Syn.shift, subst_addedCoordinates] using h.shift.wk
  have expand : Δ ⊢[PRAAx] rem (columnTerm T' D' S' C' j l') q' ≐
      rem (columnTerm T' D' A' C' j l' + columnTerm T' D' B' C' j l') q' := by
    unfold columnTerm
    exact (rem_mul_congr (Common.pos_of_one_le hq') (.eqRefl _)
      (coefficient_add q' T' D' A' B' S' j l' hq' h')).eqTrans
        (congrAp2 remF (mul_add _ _ _) (.eqRefl q'))
  have result := (congrAp2 remF (column_body_at (Γ := Δ) T' D' S' C' j l') (.eqRefl q')).eqTrans
    (expand.eqTrans (congrAp2 remF (congrAdd (column_body_at T' D' A' C' j l').eqSymm
      (column_body_at T' D' B' C' j l').eqSymm) (.eqRefl q')))
  simpa only [Δ, x, y, z, q', T', D', A', B', S', C', j, l', Syn.shift, subst_pairT, subst_data] using result

/-- The literal contraction also distributes over residue addition
in its right vector. -/
theorem product_coordinate_add_right (q T D C A B S l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] addedCoordinates q D A B S) :
    Γ ⊢[PRAAx] productCoordinate q T D C S l ≐
      rem (productCoordinate q T D C A l + productCoordinate q T D C B l) q := by
  let x := pairT D (data T C S l)
  let y := pairT D (data T C A l)
  let z := pairT D (data T C B l)
  have hM := Common.pos_of_one_le hq
  refine (product_coordinate_columns q T D C S l).eqTrans
    ((rem_sum_add columnBody columnBody columnBody q D x y z hq ?_).eqTrans
      (rem_add_congr hM
        (rem_eq_of_eq_rem hM (product_coordinate_columns q T D C A l)).eqSymm
        (rem_eq_of_eq_rem hM (product_coordinate_columns q T D C B l)).eqSymm))
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let S' := Syn.shift S
  let C' := Syn.shift C
  let l' := Syn.shift l
  let j : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le one q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
  have h' : Δ ⊢[PRAAx] entry S' j ≐ rem (entry A' j + entry B' j) q' :=
    h.allOpen.wk.impE Prf.hyp0
  have hM' := Common.pos_of_one_le hq'
  have expand : Δ ⊢[PRAAx] rem (columnTerm T' D' C' S' j l') q' ≐
      rem (columnTerm T' D' C' A' j l' + columnTerm T' D' C' B' j l') q' := by
    unfold columnTerm
    exact (rem_mul_congr hM' (rem_eq_of_eq_rem hM' h') (.eqRefl _)).eqTrans
      (congrAp2 remF (add_mul _ _ _) (.eqRefl q'))
  have result := (congrAp2 remF (column_body_at (Γ := Δ) T' D' C' S' j l') (.eqRefl q')).eqTrans
    (expand.eqTrans (congrAp2 remF (congrAdd (column_body_at T' D' C' A' j l').eqSymm
      (column_body_at T' D' C' B' j l').eqSymm) (.eqRefl q')))
  simpa only [Δ, x, y, z, q', T', D', A', B', S', C', j, l', Syn.shift, subst_pairT, subst_data] using result

private def symmetricSliceAt (T D i l : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift D) ⟶
    basisProductEntry (Syn.shift T) (Syn.shift i) (var 0) (Syn.shift l) ≐
    basisProductEntry (Syn.shift T) (var 0) (Syn.shift i) (Syn.shift l))

ipra_subst symmetricSliceAt [subst_basisProductEntry, Syn.subst_shift, Syn.shift_subst]

/-- The multiplication tensor is symmetric in the two input indices
at this single output coordinate. -/
def symmetricSlice (T D l : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift D) ⟶
    symmetricSliceAt (Syn.shift T) (Syn.shift D) (var 0) (Syn.shift l))

ipra_subst symmetricSlice [subst_symmetricSliceAt, Syn.subst_shift, Syn.shift_subst]

theorem symmetric_slice_at (T D l i j : PTm k)
    (h : Γ ⊢[PRAAx] symmetricSlice T D l) (hi : Γ ⊢[PRAAx] lt i D) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] basisProductEntry T i j l ≐ basisProductEntry T j i l := by
  have row : Γ ⊢[PRAAx] lt i D ⟶ symmetricSliceAt T D i l := by
    ipra_simpa_inst [symmetricSlice, Fm.subst_imp, subst_lt, subst_symmetricSliceAt] using Prf.allE i h
  have column : Γ ⊢[PRAAx] lt j D ⟶ basisProductEntry T i j l ≐ basisProductEntry T j i l := by
    ipra_simpa_inst [symmetricSliceAt, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_basisProductEntry] using
      Prf.allE j (row.impE hi)
  exact column.impE hj

private theorem row_body_at (T A B i j l : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB body) j (pairT i (data T A B l)) ≐ summand T A B i j l := by
  rw [inst2_rowB]
  exact (congrInst3 body (fst_pair i _) (.eqRefl j) (snd_pair i _)).eqTrans (body_at T A B i j l)

private theorem exchange_row_column (T D A B i l : PTm k)
    (h : Γ ⊢[PRAAx] symmetricSlice T D l) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB body)) D (pairT i (data T A B l)) ≐
      ap2 (sumF (colB body)) D (pairT i (data T B A l)) := by
  refine sum_congr_bounded (rowB body) (colB body) _ _ D (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let i' := Syn.shift i
  let l' := Syn.shift l
  let j : PTm (k+1) := var 0
  have h' : Δ ⊢[PRAAx] symmetricSlice T' D' l' := by
    simpa only [Δ, T', D', l', Fm.shift, Syn.shift, subst_symmetricSlice] using h.shift.wk
  have hi' : Δ ⊢[PRAAx] lt i' D' := by
    simpa only [Δ, i', D', Fm.shift, Syn.shift, subst_lt] using hi.shift.wk
  have hj' : Δ ⊢[PRAAx] lt j D' := Prf.hyp0
  have exchange : Δ ⊢[PRAAx] summand T' A' B' i' j l' ≐ summand T' B' A' j i' l' :=
    congrMul (mul_comm (entry A' i') (entry B' j)) (symmetric_slice_at T' D' l' i' j h' hi' hj')
  have result := (row_body_at (Γ := Δ) T' A' B' i' j l').eqTrans
    (exchange.eqTrans (col_body_at T' B' A' j i' l').eqSymm)
  simpa only [Δ, T', A', B', i', j, l', Syn.shift, subst_pairT, subst_data] using result

/-- For a symmetric tensor slice, the two input vectors to the
literal contraction may be exchanged at its output coordinate. -/
theorem product_coordinate_comm (q T D A B l : PTm k)
    (h : Γ ⊢[PRAAx] symmetricSlice T D l) :
    Γ ⊢[PRAAx] productCoordinate q T D A B l ≐ productCoordinate q T D B A l := by
  apply congrAp2 remF _ (.eqRefl q)
  refine (sum_congr_bounded (oB body) (pB body) _ _ D ?_).eqTrans
    (fubini body D D (data T B A l)).eqSymm
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let l' := Syn.shift l
  let i : PTm (k+1) := var 0
  have h' : Δ ⊢[PRAAx] symmetricSlice T' D' l' := by
    simpa only [Δ, T', D', l', Fm.shift, Syn.shift, subst_symmetricSlice] using h.shift.wk
  have hi : Δ ⊢[PRAAx] lt i D' := Prf.hyp0
  have result := (oB_at (Γ := Δ) body i D' (data T' A' B' l')).eqTrans
    ((exchange_row_column T' D' A' B' i l' h' hi).eqTrans (pB_at body i D' (data T' B' A' l')).eqSymm)
  simpa only [Δ, T', D', A', B', l', i, Syn.shift, subst_pairT, subst_data] using result

/-- Corresponding live entries have equal residues, at the same
modulus and width. -/
def equalResidues (q D A B : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift D) ⟶
    rem (entry (Syn.shift A) (var 0)) (Syn.shift q) ≐
      rem (entry (Syn.shift B) (var 0)) (Syn.shift q))

ipra_subst equalResidues [subst_entry, subst_ap2, Syn.subst_shift, Syn.shift_subst]

private theorem equal_residues_at (q D A B i : PTm k)
    (h : Γ ⊢[PRAAx] equalResidues q D A B) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] rem (entry A i) q ≐ rem (entry B i) q := by
  have hI : Γ ⊢[PRAAx] lt i D ⟶ rem (entry A i) q ≐ rem (entry B i) q := by
    ipra_simpa_inst [equalResidues, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_ap2] using
      Prf.allE i h
  exact hI.impE hi

/-- Two multiplication-table slices agree modulo the same modulus
at every live pair of basis inputs. -/
def equalResidueSlice (q D l T T₀ : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift D) ⟶ .all (lt (var 0) (Syn.shift (Syn.shift D)) ⟶
    rem (basisProductEntry (Syn.shift (Syn.shift T)) (var 1) (var 0) (Syn.shift (Syn.shift l)))
      (Syn.shift (Syn.shift q)) ≐
    rem (basisProductEntry (Syn.shift (Syn.shift T₀)) (var 1) (var 0) (Syn.shift (Syn.shift l)))
      (Syn.shift (Syn.shift q))))

private theorem equal_residue_row_sum (q T T₀ D A B A₀ B₀ i l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i D)
    (ha : Γ ⊢[PRAAx] equalResidues q D A A₀) (hb : Γ ⊢[PRAAx] equalResidues q D B B₀)
    (hT : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      rem (basisProductEntry (Syn.shift T) (Syn.shift i) (var 0) (Syn.shift l)) (Syn.shift q) ≐
        rem (basisProductEntry (Syn.shift T₀) (Syn.shift i) (var 0) (Syn.shift l)) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF (rowB body)) D (pairT i (data T A B l))) q ≐
      rem (ap2 (sumF (rowB body)) D (pairT i (data T₀ A₀ B₀ l))) q := by
  refine rem_sum_congr (rowB body) (rowB body) _ _ D (Common.pos_of_one_le hq) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let T₀' := Syn.shift T₀
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let A₀' := Syn.shift A₀
  let B₀' := Syn.shift B₀
  let i' := Syn.shift i
  let l' := Syn.shift l
  let j : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
  have eqA : Δ ⊢[PRAAx] rem (entry A' i') q' ≐ rem (entry A₀' i') q' := by
    simpa only [Δ, q', A', A₀', i', Fm.shift, Fm.subst_eq, Syn.shift, subst_ap2, subst_entry] using
      (equal_residues_at q D A A₀ i ha hi).shift.wk
  have hb' : Δ ⊢[PRAAx] equalResidues q' D' B' B₀' := by
    simpa only [Δ, q', D', B', B₀', Fm.shift, Syn.shift, subst_equalResidues] using hb.shift.wk
  have eqB := equal_residues_at q' D' B' B₀' j hb' Prf.hyp0
  have hM := Common.pos_of_one_le hq'
  have eqT : Δ ⊢[PRAAx] rem (basisProductEntry T' i' j l') q' ≐ rem (basisProductEntry T₀' i' j l') q' :=
    hT.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt j D')
  have eq : Δ ⊢[PRAAx] rem (summand T' A' B' i' j l') q' ≐
      rem (summand T₀' A₀' B₀' i' j l') q' :=
    rem_mul_congr hM (rem_mul_congr hM eqA eqB) eqT
  have result := (congrAp2 remF (row_body_at (Γ := Δ) T' A' B' i' j l') (.eqRefl q')).eqTrans
    (eq.eqTrans (congrAp2 remF (row_body_at T₀' A₀' B₀' i' j l').eqSymm (.eqRefl q')))
  simpa only [Δ, q', T', T₀', A', B', A₀', B₀', i', j, l', Syn.shift, subst_data, subst_pairT] using result

/-- A residue contraction depends only on the residues of its live
input vectors and the table slice at its output coordinate. -/
theorem product_coordinate_congr_residue_slice (q T T₀ D A B A₀ B₀ l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] equalResidues q D A A₀) (hb : Γ ⊢[PRAAx] equalResidues q D B B₀)
    (hs : Γ ⊢[PRAAx] equalResidueSlice q D l T T₀) :
    Γ ⊢[PRAAx] productCoordinate q T D A B l ≐ productCoordinate q T₀ D A₀ B₀ l := by
  refine rem_sum_congr (oB body) (oB body) _ _ D (Common.pos_of_one_le hq) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let T₀' := Syn.shift T₀
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let A₀' := Syn.shift A₀
  let B₀' := Syn.shift B₀
  let l' := Syn.shift l
  let i : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
  have ha' : Δ ⊢[PRAAx] equalResidues q' D' A' A₀' := by
    simpa only [Δ, q', D', A', A₀', Fm.shift, Syn.shift, subst_equalResidues] using ha.shift.wk
  have hb' : Δ ⊢[PRAAx] equalResidues q' D' B' B₀' := by
    simpa only [Δ, q', D', B', B₀', Fm.shift, Syn.shift, subst_equalResidues] using hb.shift.wk
  have slice : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D') ⟶
      rem (basisProductEntry (Syn.shift T') (Syn.shift i) (var 0) (Syn.shift l')) (Syn.shift q') ≐
        rem (basisProductEntry (Syn.shift T₀') (Syn.shift i) (var 0) (Syn.shift l')) (Syn.shift q')) := by
    simpa only [Δ, q', D', T', T₀', l', i, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using
      hs.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i D')
  have result := (congrAp2 remF (oB_at (Γ := Δ) body i D' (data T' A' B' l')) (.eqRefl q')).eqTrans
    ((equal_residue_row_sum q' T' T₀' D' A' B' A₀' B₀' i l' hq' Prf.hyp0 ha' hb' slice).eqTrans
      (congrAp2 remF (oB_at body i D' (data T₀' A₀' B₀' l')).eqSymm (.eqRefl q')))
  simpa only [Δ, q', T', T₀', D', A', B', A₀', B₀', i, l', Syn.shift, subst_data, subst_pairT] using result

/-- The literal residue contraction depends only on the remainders
of the live input entries. -/
theorem product_coordinate_congr_residues (q T D A B A₀ B₀ l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] equalResidues q D A A₀) (hb : Γ ⊢[PRAAx] equalResidues q D B B₀) :
    Γ ⊢[PRAAx] productCoordinate q T D A B l ≐ productCoordinate q T D A₀ B₀ l :=
  product_coordinate_congr_residue_slice q T T D A B A₀ B₀ l hq ha hb (.allI (.impI (.allI (.impI (.eqRefl _)))))

/-- The literal output lies in the canonical residue interval in iPRA. -/
theorem product_coordinate_lt (q T D A B l : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (productCoordinate q T D A B l) q :=
  rem_lt _ q hq

/-- The open width and open modulus compute the exact natural residue
of the double sum of the actual supplied table entries. -/
theorem eval_product_coordinate (q T D A B l : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    termValue (productCoordinate q T D A B l) e =
      (∑ i : Fin (termValue D e), ∑ j : Fin (termValue D e),
        termValue (entry A (num i.val)) e * termValue (entry B (num j.val)) e *
          termValue (basisProductEntry T (num i.val) (num j.val) l) e) % termValue q e := by
  unfold productCoordinate
  rw [eval_rem _ _ e hq, eval_sumF, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [← eval_numeral i.val e, ← eval_inst2,
    StandardArithmetic.eval_eq e (oB_at body (num i.val) D (data T A B l)),
    eval_sumF, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [term_at]
  simp only [summand, eval_mul]

/-- The same literal term implements the table contraction in the base
residue ring, with no characteristic-zero interpretation. -/
theorem read_product_coordinate (q T D A B l : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    (termValue (productCoordinate q T D A B l) e : ZMod (termValue q e)) =
      ∑ i : Fin (termValue D e), ∑ j : Fin (termValue D e),
        (termValue (entry A (num i.val)) e : ZMod (termValue q e)) *
          (termValue (entry B (num j.val)) e : ZMod (termValue q e)) *
          (termValue (basisProductEntry T (num i.val) (num j.val) l) e : ZMod (termValue q e)) := by
  simp only [eval_product_coordinate _ _ _ _ _ _ e hq, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts
