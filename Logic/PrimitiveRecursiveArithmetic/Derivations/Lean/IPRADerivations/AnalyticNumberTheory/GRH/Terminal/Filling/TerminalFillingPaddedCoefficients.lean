import IPRADerivations.Analysis.Polynomials.Representation.GaussianPolynomialDegreePadding
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianLagrangeInterpolation
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialRows

/-!
# Interpolation of the original filling coefficient buffers

Extend the exact buffer by leading zero coefficients at a common
horizon. The checked interpolation theorem can then recover the
original coefficient from its specialized values on that grid.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPaddedCoefficients

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul evaluate hornerF horner_congr_entries)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalFiniteGridIdentity (grid subst_grid)
open GaussianRationalLagrangeCardinals (inverseCoefficient subst_inverseCoefficient)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDegreePadding
  (paddedSample subst_paddedSample padded_length padded_evaluation extensionF extension_inside_at extension_outside_at)
open LeanProofs.IPRA.Analysis.GaussianGeneralPolynomialSamples (sample sample_lookup sample_length)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open LeanProofs.IPRA.Analysis.GaussianLagrangeInterpolation (original_coefficient cell_body_at)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalFillingPolynomialRows
  (bufferDegree coefficient coefficient_inside coefficient_outside coefficientTable coefficient_table_at)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingValue subst_fillingValue filling_polynomial_length filling_polynomial_value)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def readBody : PTm 3 := entry (var 2) (monus (bufferDegree (var 2)) (var 0))
private def readF : PR 3 := PTm.toPR readBody

private theorem read_at (C e : PTm n) :
    Γ ⊢[PRAAx] ap3 readF e zero C ≐ entry C (monus (bufferDegree C) e) := by
  simpa only [readF,readBody,ap3,subst_entry,PTm.subst_monus,TerminalFillingPolynomialRows.subst_bufferDegree,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
      (toPR_eq (Γ := Γ) readBody ![e,zero,C])

/-- The descending coefficient buffer at the common horizon. -/
def paddedBuffer (C H : PTm n) : PTm n := paddedSample readF (bufferDegree C) H zero C

ipra_subst paddedBuffer [subst_paddedSample,TerminalFillingPolynomialRows.subst_bufferDegree,PTm.subst_zero]

private theorem input_sample_at (C j : PTm n) (h : Γ ⊢[PRAAx] le j (bufferDegree C)) :
    Γ ⊢[PRAAx] entry (sample readF (bufferDegree C) zero C) j ≐ entry C j :=
  (sample_lookup _ _ _ _ _ h).eqTrans ((read_at _ _).eqTrans
    (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (.eqRefl _) (Common.monus_monus_of_le h)))

private theorem input_sample_value (C z : PTm n)
    (h : Γ ⊢[PRAAx] length C ≐ succ (bufferDegree C)) :
    Γ ⊢[PRAAx] evaluate (sample readF (bufferDegree C) zero C) z ≐ evaluate C z := by
  let N := succ (bufferDegree C)
  have entries : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift (sample readF (bufferDegree C) zero C)) (var 0) ≐ entry (Syn.shift C) (var 0)) := by
    refine .allI (.impI ?_)
    let C' := Syn.shift C
    let Δ := lt (var 0) (succ (bufferDegree C')) :: Γ.map Fm.shift
    have hr := input_sample_at (Γ := Δ) C' (var 0) (Order.le_of_lt_succ Prf.hyp0)
    simpa only [Δ,C',N,Syn.shift,ConciseIPRA.PTm.subst_succ,TerminalFillingPolynomialRows.subst_bufferDegree,
      GaussianGeneralPolynomialSamples.subst_sample,PTm.subst_zero] using hr
  exact (congrAp3 hornerF (sample_length _ _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_congr_entries _ _ _ N N entries (le_refl _)).eqTrans
      (congrAp3 hornerF h.eqSymm (.eqRefl _) (.eqRefl _)))

/-- Zero padding leaves specialization at every scalar unchanged. -/
theorem padded_value (C H z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ (bufferDegree C))
    (hH : Γ ⊢[PRAAx] le (bufferDegree C) H) :
    Γ ⊢[PRAAx] evaluate (paddedBuffer C H) z ≐ evaluate C z :=
  (padded_evaluation readF _ _ _ _ _ hH).eqTrans (input_sample_value C z hC)

/-- The aligned entry refers to the exponent of the original buffer. -/
theorem padded_exponent_at (C H e : PTm n) (he : Γ ⊢[PRAAx] le e H) :
    Γ ⊢[PRAAx] entry (paddedBuffer C H) (monus H e) ≐ coefficient C e := by
  let N := bufferDegree C
  have sel := (sample_lookup (extensionF readF) H zero (GaussianPolynomialDegreePadding.data N C)
    (monus H e) (Common.monus_le_self _ _)).eqTrans
    (congrAp3 (extensionF readF) (Common.monus_monus_of_le he) (.eqRefl _) (.eqRefl _))
  refine sel.eqTrans (.orE (lt_or_le N e) ?_ ?_)
  · exact (extension_outside_at readF e zero N C Prf.hyp0).eqTrans (coefficient_outside C e Prf.hyp0).eqSymm
  · exact (extension_inside_at readF e zero N C Prf.hyp0).eqTrans
      ((read_at C e).eqTrans (coefficient_inside C e Prf.hyp0).eqSymm)

private def gridContribution (C H e s : PTm n) : PTm n :=
  LeanProofs.IPRA.Analysis.GaussianRationalHorner.qmul (evaluate C (gridPoint s))
    (LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals.inverseCoefficient
      (LeanProofs.IPRA.Analysis.GaussianRationalFiniteGridIdentity.grid H) e s)

ipra_subst gridContribution

private def contributionBody : PTm 2 := gridContribution
  (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem contribution_at (C H e s : PTm n) :
    Γ ⊢[PRAAx] inst2 contributionBody s (pairT C (pairT H e)) ≐ gridContribution C H e s := by
  simp only [contributionBody,inst2,subst_gridContribution,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) C (pairT H e)
  ipra_congr (gridContribution (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair C (pairT H e),tail.fstE,tail.sndE,.eqRefl s]

/-- The original coefficient, with zero extension, is recovered from the original grid values. -/
theorem interpolate_coefficient (C H e : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (bufferDegree C))
    (hH : Γ ⊢[PRAAx] le (bufferDegree C) H) (he : Γ ⊢[PRAAx] le e H) :
    Γ ⊢[PRAAx] recode (coefficient C e) ≐ LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum
      contributionBody (succ H) (pairT C (pairT H e)) := by
  let P := paddedBuffer C H
  refine (recode_congr (padded_exponent_at C H e he).eqSymm).eqTrans
    ((original_coefficient P H e (padded_length _ _ _ _ _) he).eqTrans ?_)
  unfold LeanProofs.IPRA.Analysis.GaussianLagrangeInterpolation.coefficient
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let C' := Syn.shift C
  let H' := Syn.shift H
  let e' := Syn.shift e
  let s : PTm (n+1) := var 0
  let Δ := lt s (succ H') :: Γ.map Fm.shift
  have hz : Δ ⊢[PRAAx] length C' ≐ succ (bufferDegree C') := by
    simpa only [Δ,C',Fm.shift,Fm.subst_eq,Syn.shift,LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
      TerminalFillingPolynomialRows.subst_bufferDegree,ConciseIPRA.PTm.subst_succ] using hC.shift.wk
  have ha : Δ ⊢[PRAAx] le (bufferDegree C') H' := by
    simpa only [Δ,C',H',Fm.shift,Syn.shift,subst_le,TerminalFillingPolynomialRows.subst_bufferDegree] using hH.shift.wk
  have lhs := cell_body_at (Γ := Δ) (paddedBuffer C' H') H' e' s
  have rhs := contribution_at (Γ := Δ) C' H' e' s
  simpa only [Δ,P,C',H',e',s,Syn.shift,subst_paddedBuffer,subst_pairT,ConciseIPRA.PTm.subst_succ,
    LeanProofs.IPRA.Analysis.GaussianLagrangeInterpolation.subst_data] using lhs.eqTrans
      ((qmul_congr (padded_value C' H' (gridPoint s) hz ha) (.eqRefl _)).eqTrans rhs.eqSymm)

private def interpolationBody : PTm 3 := inverseCoefficient (grid (var 2)) (var 1) (var 0)

/-- Rows index the grid and columns index the exponent. -/
def interpolationMatrix (H : PTm n) : PTm n := table interpolationBody (succ H) (succ H) H

ipra_subst interpolationMatrix [subst_table,ConciseIPRA.PTm.subst_succ]

private theorem interpolation_at (H e s : PTm n) (he : Γ ⊢[PRAAx] le e H)
    (hs : Γ ⊢[PRAAx] lt s (succ H)) :
    Γ ⊢[PRAAx] cell (interpolationMatrix H) s e ≐ inverseCoefficient (grid H) e s := by
  simpa only [interpolationMatrix,interpolationBody,subst_inverseCoefficient,subst_grid,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    table_lookup interpolationBody (succ H) (succ H) H s e hs (Order.lt_succ_of_le he)

private def valueBody : PTm 3 := fillingValue (entry (fstT (var 2)) (var 0))
  (fstT (sndT (var 2))) (sndT (sndT (var 2))) (gridPoint (var 1))

/-- The actual scalar products of minors at the common interpolation grid. -/
def fillingGrid (F b d count H : PTm n) : PTm n := table valueBody count (succ H) (pairT F (pairT b d))

ipra_subst fillingGrid [subst_table,subst_pairT,ConciseIPRA.PTm.subst_succ]

/-- A table entry is the literal specialized filling product. -/
theorem filling_grid_at (F b d count H i s : PTm n) (hi : Γ ⊢[PRAAx] lt i count)
    (hs : Γ ⊢[PRAAx] lt s (succ H)) :
    Γ ⊢[PRAAx] cell (fillingGrid F b d count H) i s ≐ fillingValue (entry F i) b d (gridPoint s) := by
  refine (table_lookup valueBody count (succ H) (pairT F (pairT b d)) i s hi hs).eqTrans ?_
  simp only [valueBody,subst_fillingValue,subst_gridPoint,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) F (pairT b d)
  ipra_congr (fillingValue (entry (var 0) (var 1)) (var 2) (var 3) (gridPoint (var 4)) : PTm 5)
    with [fst_pair F (pairT b d),.eqRefl i,tail.fstE,tail.sndE,.eqRefl s]

/-- Interpolate the actual specialized filling products to recover the computed coefficient table. -/
theorem coefficients_from_grid_at (F b d count H i e : PTm n) (hi : Γ ⊢[PRAAx] lt i count)
    (he : Γ ⊢[PRAAx] le e H) (hH : Γ ⊢[PRAAx] le (bufferDegree (fillingPolynomial (entry F i) b d)) H) :
    Γ ⊢[PRAAx] recode (cell (coefficientTable F b d count H) i e) ≐
      cell (rightMap (fillingGrid F b d count H) (interpolationMatrix H) count (succ H) (succ H)) i e := by
  let C := fillingPolynomial (entry F i) b d
  let V := fillingGrid F b d count H
  let W := interpolationMatrix H
  have recovered := interpolate_coefficient C H e (filling_polynomial_length _ _ _) hH he
  refine (recode_congr (coefficient_table_at F b d count H i e hi he)).eqTrans (recovered.eqTrans ?_)
  refine (LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded contributionBody
    GaussianRationalMatrixFiniteSums.scalarBody (succ H) (pairT C (pairT H e))
    (GaussianRationalMatrixFiniteSums.scalarData V W i e) (.allI (.impI ?_))).eqTrans
      (right_map_cell V W count (succ H) (succ H) i e hi (Order.lt_succ_of_le he)).eqSymm
  let F' := Syn.shift F
  let b' := Syn.shift b
  let d' := Syn.shift d
  let count' := Syn.shift count
  let H' := Syn.shift H
  let i' := Syn.shift i
  let e' := Syn.shift e
  let s : PTm (n+1) := var 0
  let C' := fillingPolynomial (entry F' i') b' d'
  let V' := fillingGrid F' b' d' count' H'
  let W' := interpolationMatrix H'
  let Δ := lt s (succ H') :: Γ.map Fm.shift
  have z := (filling_polynomial_value (Γ := Δ) (entry F' i') b' d' (gridPoint s)).eqTrans
    (filling_grid_at F' b' d' count' H' i' s (Order.shift_lt hi).wk Prf.hyp0).eqSymm
  have ew := (interpolation_at (Γ := Δ) H' e' s (Order.shift_le he).wk Prf.hyp0).eqSymm
  have lhs := contribution_at (Γ := Δ) C' H' e' s
  have rhs := scalar_body_at (Γ := Δ) V' W' i' e' s
  simpa only [Δ,F',b',d',count',H',i',e',s,C',V',W',C,V,W,Syn.shift,subst_pairT,
    ConciseIPRA.PTm.subst_succ,TerminalFillingPolynomialProduct.subst_fillingPolynomial,subst_entry,
    subst_fillingGrid,subst_interpolationMatrix,subst_scalarData] using
    lhs.eqTrans ((qmul_congr z ew).eqTrans rhs.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPaddedCoefficients
