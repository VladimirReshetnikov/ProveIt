import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalWeylCoefficientSplit

/-!
# Aligned coefficients for terminal filling rows

Read each polynomial at the original exponent, reversing its descending
buffer index. Use one computed horizon for the arbitrary and marked
fillings, so the two arrays have exactly the same coefficient columns.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPolynomialRows

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial)
open TerminalWeylCoefficientSplit (splitting coefficientAgreement fillingCoordinates coefficient_split)
open TerminalFillingValueRows (valueRows value_rows_rank)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The natural degree horizon attached to the original buffer length. -/
def bufferDegree (C : PTm n) : PTm n := pred (length C)

ipra_subst bufferDegree [PTm.subst_pred,subst_length]

/-- Read the coefficient at the indicated power, with zero outside the stored range. -/
def coefficient (C j : PTm n) : PTm n :=
  select (sg (monus (succ (bufferDegree C)) j)) qzero (entry C (monus (bufferDegree C) j))

ipra_subst coefficient [subst_select,sg,subst_ap1,PTm.subst_monus,ConciseIPRA.PTm.subst_succ,
  subst_bufferDegree,subst_qzero,subst_entry]

theorem coefficient_inside (C j : PTm n) (h : Γ ⊢[PRAAx] le j (bufferDegree C)) :
    Γ ⊢[PRAAx] coefficient C j ≐ entry C (monus (bufferDegree C) j) :=
  select_one _ _ _ (sg_lt (Order.lt_succ_of_le h))

theorem coefficient_outside (C j : PTm n) (h : Γ ⊢[PRAAx] lt (bufferDegree C) j) :
    Γ ⊢[PRAAx] coefficient C j ≐ qzero :=
  select_zero _ _ _ (sg_le h)

def rowPolynomial (F b d i : PTm n) : PTm n := fillingPolynomial (entry F i) b d

ipra_subst rowPolynomial [subst_fillingPolynomial,subst_entry]

private def boundBody : PTm 2 :=
  bufferDegree (rowPolynomial (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

/-- A bound covering all original degree horizons in one presented list. -/
def listHorizon (F b d count : PTm n) : PTm n :=
  ap2 (sumF boundBody) count (pairT F (pairT b d))

ipra_subst listHorizon [subst_ap2,subst_pairT]

/-- Both coefficient tables use the sum of the two presented horizons. -/
def commonHorizon (F B b d r s : PTm n) : PTm n :=
  listHorizon F b d r + listHorizon B b d s

ipra_subst commonHorizon [PTm.subst_add,subst_listHorizon]

theorem degree_le_list_horizon (F b d count i : PTm n) (hi : Γ ⊢[PRAAx] lt i count) :
    Γ ⊢[PRAAx] le (bufferDegree (rowPolynomial F b d i)) (listHorizon F b d count) := by
  have sum := term_le_sum boundBody (x := pairT F (pairT b d)) hi
  refine le_congr ?_ (.eqRefl _) sum
  simp only [boundBody,inst2,subst_bufferDegree,subst_rowPolynomial,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) F (pairT b d)
  ipra_congr (bufferDegree (rowPolynomial (var 0) (var 1) (var 2) (var 3)) : PTm 4)
    with [fst_pair F (pairT b d),tail.fstE,tail.sndE,.eqRefl i]

theorem degree_le_common_left (F B b d r s i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] le (bufferDegree (rowPolynomial F b d i)) (commonHorizon F B b d r s) :=
  le_trans (degree_le_list_horizon F b d r i hi) (le_add_right _ _)

theorem degree_le_common_right (F B b d r s i : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] le (bufferDegree (rowPolynomial B b d i)) (commonHorizon F B b d r s) :=
  le_trans (degree_le_list_horizon B b d s i hi) (le_add_left _ _)

private def tableBody : PTm 3 :=
  coefficient (rowPolynomial (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0)) (var 1)

/-- A coefficient table in increasing exponent order, with a shared horizon. -/
def coefficientTable (F b d count H : PTm n) : PTm n :=
  table tableBody count (succ H) (pairT F (pairT b d))

ipra_subst coefficientTable [subst_table,subst_pairT,ConciseIPRA.PTm.subst_succ]

theorem coefficient_table_at (F b d count H i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i count) (hj : Γ ⊢[PRAAx] le j H) :
    Γ ⊢[PRAAx] cell (coefficientTable F b d count H) i j ≐
      coefficient (fillingPolynomial (entry F i) b d) j := by
  refine (table_lookup tableBody count (succ H) (pairT F (pairT b d)) i j hi
    (Order.lt_succ_of_le hj)).eqTrans ?_
  simp only [tableBody,subst_coefficient,subst_rowPolynomial,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) F (pairT b d)
  change Γ ⊢[PRAAx] coefficient
    (rowPolynomial (fstT (pairT F (pairT b d))) (fstT (sndT (pairT F (pairT b d))))
      (sndT (sndT (pairT F (pairT b d)))) i) j ≐ coefficient (rowPolynomial F b d i) j
  ipra_congr (coefficient (rowPolynomial (var 0) (var 1) (var 2) (var 3)) (var 4) : PTm 5)
    with [fst_pair F (pairT b d),tail.fstE,tail.sndE,.eqRefl i,.eqRefl j]

/-- Use the original computed coefficient tables in the terminal rank receiver. -/
theorem computed_value_rank_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (let C := commonHorizon (var 4) (var 5) (var 6) (var 3) (var 7) (var 8)
     let M := coefficientTable (var 4) (var 6) (var 3) (var 7) C
     let Basis := coefficientTable (var 5) (var 6) (var 3) (var 8) C
     let L := succ C
     rank (transpose Basis (var 8) L) L (var 8) ≐ var 8 ⟶
       coefficientAgreement (rightMap (splitting (var 0) (var 1) (var 2) (var 3) (var 8) (var 7))
         M (var 8) (var 7) L) Basis (var 8) L ⟶
       shape (var 9) (var 8) (var 10) ⟶
       rank (valueRows (fillingCoordinates M Basis (var 7) (var 8) L)
         (var 9) (var 7) (var 8) (var 10)) (var 7) (var 10) ≐ rank (var 9) (var 8) (var 10)) :=
  closeUniv 11 (.impI (.impI (.impI (value_rows_rank _ _ _ _ _ _ Prf.hyp0
    (coefficient_split _ _ _ _ _ _ Prf.hyp1.wk Prf.hyp1)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPolynomialRows
