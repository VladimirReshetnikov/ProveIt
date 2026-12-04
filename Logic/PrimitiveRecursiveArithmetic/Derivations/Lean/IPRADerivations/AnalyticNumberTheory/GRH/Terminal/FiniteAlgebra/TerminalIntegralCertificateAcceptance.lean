import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedTableReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianValueEquality

/-!
# Read the integral coefficient certificate in the standard model

An integral right inverse and an integral forward expansion for the
read coefficient matrices give a passing test on the actual coded
tables at that valuation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIntegralCertificateAcceptance

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta delta_canonical subst_delta)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarDot scalarData scalarBody scalar_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells identityRow)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_eq subst_recode)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst naturalTerms naturalTerms_sound)
open StandardArithmetic (holds_lt eval_shift eval_var)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq read_qzero read_sum)
open StandardGaussianValueEquality (read_eq_iff_recode)
open ComplexPhaseReading (read_qmul read_qone)
open TerminalIntegralCoefficientCertificate (certificateBit certificate_reflect integerTable)
open TerminalSignedTableReading (signedTable read_signed_table)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ}

/-- The entries of the primitive-recursive rectangular product have the usual finite sums. -/
theorem read_right_map_cell (A B r n c : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue r e)) (j : Fin (termValue c e)) :
    readGaussian (cell (rightMap A B r n c) (num i.val) (num j.val)) e =
    ∑ x : Fin (termValue n e), readGaussian (cell A (num i.val) (num x.val)) e *
      readGaussian (cell B (num x.val) (num j.val)) e := by
  have eq : ([] : List (Fm PTm k)) ⊢[PRAAx]
      lt (num i.val) r ⟶ lt (num j.val) c ⟶
        cell (rightMap A B r n c) (num i.val) (num j.val) ≐ scalarDot A B n (num i.val) (num j.val) :=
    .impI (.impI (right_map_cell _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0))
  have v := naturalTerms_sound eq e (by simp)
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using i.isLt))
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using j.isLt))
  rw [read_eq_of_value_eq e v, scalarDot, read_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [readGaussian_congr e (scalar_body_at A B (num i.val) (num j.val) (num x.val)),read_qmul]

private def substituteTwo (i j : ℕ) : Fin (k + 2) → PTm k :=
  Fin.cases (num j) (Fin.cases (num i) var)

private theorem value_substitute_two (t : PTm (k + 2)) (i j : ℕ) (e : Fin k → ℕ) :
    termValue t (Fin.cases j (Fin.cases i e)) = termValue (Syn.subst (substituteTwo i j) t) e := by
  rw [term_subst]
  congr 1
  funext x
  refine Fin.cases ?_ (fun x => ?_) x
  · simp [substituteTwo,eval_numeral]
  · refine Fin.cases ?_ (fun x => ?_) x
    · simp [substituteTwo,eval_numeral]
    · simp [substituteTwo,eval_var]

private theorem substitute_shifted_cell (A : PTm k) (i j : ℕ) :
    Syn.subst (substituteTwo i j) (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)) =
      cell A (num i) (num j) := by
  have shift2 : Syn.subst (substituteTwo i j) (Syn.shift (Syn.shift A)) = A := by
    simp only [Syn.shift,Syn.subst_subst,Syn.subst_var,substituteTwo,Fin.cases_succ,Syn.subst_id]
  rw [subst_cell,shift2]
  rfl

private theorem eval_recode_shifted_cell (A : PTm k) (i j : ℕ) (e : Fin k → ℕ) :
    termValue (recode (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))) (Fin.cases j (Fin.cases i e)) =
      termValue (recode (cell A (num i) (num j))) e :=
  (value_substitute_two _ i j e).trans (by rw [subst_recode,substitute_shifted_cell])

private theorem read_delta_numerals (i j : ℕ) (e : Fin k → ℕ) :
    readGaussian (delta (num i) (num j)) e = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,readGaussian_congr e (delta_equal _ _ (.eqRefl _)),read_qone]
  · have hn : naturalTerms.Holds (neg ((num i : PTm k) ≐ num j)) e := by
      change (termValue (num i) e = termValue (num j) e → False)
      simpa only [eval_numeral] using h
    have v := StandardArithmetic.eval_eq_single e hn (delta_unequal (num i) (num j) Prf.hyp0)
    rw [if_neg h,read_eq_of_value_eq e v,read_qzero]

private theorem holds_bounded_cells (F : Fm PTm (k + 2)) (R L : PTm k) (e : Fin k → ℕ)
    (h : ∀ i < termValue R e, ∀ j < termValue L e, naturalTerms.Holds F (Fin.cases j (Fin.cases i e))) :
    naturalTerms.Holds (.all (lt (var 0) (Syn.shift R) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift L)) ⟶ F))) e := by
  intro i hi j hj
  exact h i (by simpa only [eval_shift,eval_var,Fin.cases_zero] using (holds_lt _ _ _).1 hi)
    j (by simpa only [eval_shift,eval_var,Fin.cases_zero] using (holds_lt _ _ _).1 hj)

private theorem holds_eq_of_value_eq (s t : PTm k) (e : Fin k → ℕ)
    (h : termValue s e = termValue t e) : naturalTerms.Holds (s ≐ t) e := h

private theorem identity_holds (A N : PTm k) (e : Fin k → ℕ)
    (h : ∀ i j : Fin (termValue N e), readGaussian (cell A (num i.val) (num j.val)) e =
      if i = j then 1 else 0) : naturalTerms.Holds (identityCells A N) e := by
  unfold identityCells identityRow
  refine holds_bounded_cells _ N N e ?_
  intro i hi' j hj'
  have hv := h ⟨i,hi'⟩ ⟨j,hj'⟩
  have hfin : (⟨i,hi'⟩ : Fin (termValue N e)) = ⟨j,hj'⟩ ↔ i = j := Fin.ext_iff
  have hd : readGaussian (cell A (num i) (num j)) e = readGaussian (delta (num i) (num j)) e := by
    rw [read_delta_numerals i j e]
    simpa only [hfin] using hv
  have eq := (read_eq_iff_recode _ _ _).1 hd
  have cd := StandardArithmetic.eval_eq e (recode_eq _ (delta_canonical (num i) (num j)))
  have rhs : termValue (delta (var 1) (var 0)) (Fin.cases j (Fin.cases i e)) =
      termValue (delta (num i) (num j)) e :=
    (value_substitute_two (delta (var 1) (var 0)) i j e).trans (by rw [subst_delta]; rfl)
  exact holds_eq_of_value_eq _ _ _ ((eval_recode_shifted_cell A i j e).trans (eq.trans (cd.trans rhs.symm)))

private theorem agreement_holds (A B R L : PTm k) (e : Fin k → ℕ)
    (h : ∀ (i : Fin (termValue R e)) (j : Fin (termValue L e)),
      readGaussian (cell A (num i.val) (num j.val)) e = readGaussian (cell B (num i.val) (num j.val)) e) :
    naturalTerms.Holds (coefficientAgreement A B R L) e := by
  unfold coefficientAgreement equalRow
  refine holds_bounded_cells _ R L e ?_
  intro i hi j hj
  exact holds_eq_of_value_eq _ _ _ ((eval_recode_shifted_cell A i j e).trans
    (((read_eq_iff_recode _ _ _).1 (h ⟨i,hi⟩ ⟨j,hj⟩)).trans (eval_recode_shifted_cell B i j e).symm))

/-- Standard-model matrix equations for the literal coefficients give an accepted certificate bit. -/
theorem accepts_signed_witnesses (M B R N L : PTm k) (e : Fin k → ℕ)
    (U : Fin (termValue L e) → Fin (termValue N e) → ℤ)
    (Z : Fin (termValue R e) → Fin (termValue N e) → ℤ)
    (hInverse : ∀ i j : Fin (termValue N e),
      (∑ x : Fin (termValue L e), readGaussian (cell B (num i.val) (num x.val)) e * (U x j : ℂ)) =
        if i = j then 1 else 0)
    (hExpansion : ∀ (i : Fin (termValue R e)) (j : Fin (termValue L e)),
      (∑ x : Fin (termValue N e), (Z i x : ℂ) * readGaussian (cell B (num x.val) (num j.val)) e) =
        readGaussian (cell M (num i.val) (num j.val)) e) :
    termValue (certificateBit (signedTable U) (signedTable Z) M B R N L) e = 1 := by
  let UP := integerTable (signedTable U) L N
  let ZP := integerTable (signedTable Z) R N
  have hI := identity_holds (rightMap B UP N L N) N e (fun i j => by
    rw [read_right_map_cell B UP N L N e i j]
    exact (Finset.sum_congr rfl fun x _ => by simp only [UP,read_signed_table L N e U x j]).trans (hInverse i j))
  have hE := agreement_holds (rightMap ZP B R N L) M R L e (fun i j => by
    rw [read_right_map_cell ZP B R N L e i j]
    exact (Finset.sum_congr rfl fun x _ => by simp only [ZP,read_signed_table R N e Z i x]).trans (hExpansion i j))
  have hs := naturalTerms_sound (certificate_reflect (Γ := []) (signedTable U) (signedTable Z) M B R N L) e (by simp)
  exact hs.2 ⟨hI,hE⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIntegralCertificateAcceptance
