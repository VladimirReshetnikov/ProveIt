import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalCertifiedRowRank
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDiagramGrid
import IPRADerivations.Foundations.BoundedSyntax

/-!
# Finite integral coefficient certificates for a supplied terminal marking

The witness tables are signed integer pairs. The verifier checks two
independent equations against the actual coefficient tables: the marked
rows times the right-inverse witness are the identity, and the integral
coordinate witness times the marked rows expands the increasing rows.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIntegralCoefficientCertificate

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalCertifiedRowRank (rank_of_right_inverse)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells identityRow)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode subst_recode recode_congr recode_eq)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed subst_embed embed_canonical)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (integerCode subst_integerCode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open TerminalFillingDiagramGrid
  (increasingPolynomials subst_increasingPolynomials markedFullRank markedRowsValid valueRankIdentity diagram_value_rows_rank)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingPolynomialRows (commonHorizon subst_commonHorizon coefficientTable subst_coefficientTable)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow fillingCoordinates coordinate_readback)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Interpret the two fields as the positive and negative parts of an integer. -/
def integerScalar (z : PTm n) : PTm n :=
  embed (integerCode (⟨fstT z, sndT z⟩ : ZT n))

ipra_subst integerScalar [subst_embed,subst_integerCode,ZT.subst,subst_fstT,subst_sndT]

private def integerBody : PTm 3 := integerScalar (cell (var 2) (var 0) (var 1))

/-- Embed a rectangular table of signed pairs into the actual Gaussian scalar domain. -/
def integerTable (Z R N : PTm n) : PTm n := table integerBody R N Z

ipra_subst integerTable [subst_table]

theorem integer_at (Z R N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (integerTable Z R N) i j ≐ integerScalar (cell Z i j) := by
  simpa only [integerTable,integerBody,subst_integerScalar,subst_cell,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    table_lookup integerBody R N Z i j hi hj

private def identitySyntax (A N : PTm n) : BFm n :=
  .all N (.all (Syn.shift N)
    (.eq (recode (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))) (delta (var 1) (var 0))))

private def agreementSyntax (A B R L : PTm n) : BFm n :=
  .all R (.all (Syn.shift L)
    (.eq (recode (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)))
      (recode (cell (Syn.shift (Syn.shift B)) (var 1) (var 0)))))

private def certificateSyntax (U Z M B R N L : PTm n) : BFm n :=
  .and (identitySyntax (rightMap B (integerTable U L N) N L N) N)
    (agreementSyntax (rightMap (integerTable Z R N) B R N L) M R L)

/-- Check the integral right inverse and the integral forward expansion of the actual rows. -/
def certificateBit (U Z M B R N L : PTm n) : PTm n :=
  bit (certificateSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) ![U,Z,M,B,R,N,L]

ipra_subst certificateBit [bit_subst]

/-- The verified finite equations keep the right inverse and forward spanning distinct. -/
theorem certificate_reflect (U Z M B R N L : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (certificateBit U Z M B R N L ≐ one)
      (identityCells (rightMap B (integerTable U L N) N L N) N ⋏
        coefficientAgreement (rightMap (integerTable Z R N) B R N L) M R L) := by
  have checked := bounded_reflection (Γ := Γ)
    (certificateSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) ![U,Z,M,B,R,N,L]
  have bArg : (![U,Z,M,B,R,N,L] : Fin 7 → PTm n) 3 = B := rfl
  have rArg : (![U,Z,M,B,R,N,L] : Fin 7 → PTm n) 4 = R := rfl
  have nArg : (![U,Z,M,B,R,N,L] : Fin 7 → PTm n) 5 = N := rfl
  have lArg : (![U,Z,M,B,R,N,L] : Fin 7 → PTm n) 6 = L := rfl
  simpa only [certificateBit,certificateSyntax,identitySyntax,agreementSyntax,identityCells,identityRow,
    coefficientAgreement,equalRow,formula,Fm.subst_and,Fm.subst_all,Fm.subst_imp,
    Fm.subst_eq,subst_lt,subst_recode,subst_cell,subst_delta,Syn.subst_var,Syn.up_zero,
    Syn.up_succ,Syn.up_one,Syn.shift_var,Fin.succ_zero_eq_one,subst_rightMap,subst_integerTable,
    Foundations.BoundedFormulas.subst_up_shift',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,bArg,rArg,nArg,lArg] using checked

/-- A passing certificate gives full computed rank in iPRA. -/
theorem certificate_rank (U Z M B R N L : PTm n)
    (h : Γ ⊢[PRAAx] certificateBit U Z M B R N L ≐ one) :
    Γ ⊢[PRAAx] rank (transpose B N L) L N ≐ N :=
  rank_of_right_inverse B (integerTable U L N) N L ((certificate_reflect U Z M B R N L).iffMp h).andE₁

/-- The actual coordinate procedure returns the signed integer in each bounded witness cell. -/
theorem certificate_coordinate (U Z M B R N L i j : PTm n)
    (h : Γ ⊢[PRAAx] certificateBit U Z M B R N L ≐ one)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (fillingCoordinates M B R N L) i j ≐ integerScalar (cell Z i j) :=
  (coordinate_readback (integerTable Z R N) M B R N L i j
    (certificate_rank U Z M B R N L h) ((certificate_reflect U Z M B R N L).iffMp h).andE₂ hi hj).eqTrans
      ((recode_congr (integer_at Z R N i j hi hj)).eqTrans (recode_eq _ (embed_canonical _)))

/-- Run the verifier on the actual increasing and marked coefficient tables at their common horizon. -/
def diagramCertificateBit (D P b d count U Z : PTm n) : PTm n :=
  let R := retainedFillingCount D d
  let F := increasingPolynomials D d
  let G := diagramPolynomials D P d count
  let H := commonHorizon F G b d R count
  certificateBit U Z (coefficientTable F b d R H) (coefficientTable G b d count H) R count (succ H)

ipra_subst diagramCertificateBit [subst_certificateBit,subst_coefficientTable,subst_commonHorizon,
  subst_retainedFillingCount,subst_increasingPolynomials,subst_diagramPolynomials,ConciseIPRA.PTm.subst_succ]

/-- A passing diagram certificate proves the original marking rank formula. -/
theorem diagram_marked_rank (D P b d count U Z : PTm n)
    (h : Γ ⊢[PRAAx] diagramCertificateBit D P b d count U Z ≐ one) :
    Γ ⊢[PRAAx] markedFullRank D P b d count :=
  certificate_rank _ _ _ _ _ _ _ h

/-- The literal diagram coordinate comparison uses the integral forward witness. -/
theorem diagram_coordinate (D P b d count U Z i j : PTm n)
    (h : Γ ⊢[PRAAx] diagramCertificateBit D P b d count U Z ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (hj : Γ ⊢[PRAAx] lt j count) :
    let R := retainedFillingCount D d
    let F := increasingPolynomials D d
    let G := diagramPolynomials D P d count
    let H := commonHorizon F G b d R count
    Γ ⊢[PRAAx] cell (fillingCoordinates (coefficientTable F b d R H)
      (coefficientTable G b d count H) R count (succ H)) i j ≐ integerScalar (cell Z i j) :=
  certificate_coordinate _ _ _ _ _ _ _ i j h hi hj

/-- A passing certificate also supplies the rank input for the original value-table comparison. -/
theorem diagram_value_rank (D P b d count U Z X k : PTm n)
    (h : Γ ⊢[PRAAx] diagramCertificateBit D P b d count U Z ≐ one)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] markedRowsValid D P d count)
    (hx : Γ ⊢[PRAAx] shape X count k) : Γ ⊢[PRAAx] valueRankIdentity D P b d count X k :=
  diagram_value_rows_rank _ _ _ _ _ _ _ hv hp (diagram_marked_rank _ _ _ _ _ _ _ h) hx

/-- The exact marked filling rank follows uniformly from a checked diagram certificate. -/
theorem diagram_marked_rank_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (diagramCertificateBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) ≐ one ⟶
      markedFullRank (var 0) (var 1) (var 2) (var 3) (var 4)) :=
  closeUniv 7 (.impI (diagram_marked_rank _ _ _ _ _ _ _ Prf.hyp0))

/-- The integral readout of the original diagram coordinates is a closed iPRA implication. -/
theorem diagram_coordinate_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (let D := var 0; let P := var 1; let b := var 2; let d := var 3; let count := var 4
     let U := var 5; let Z := var 6; let i := var 7; let j := var 8
     let R := retainedFillingCount D d
     let F := increasingPolynomials D d
     let G := diagramPolynomials D P d count
     let H := commonHorizon F G b d R count
     diagramCertificateBit D P b d count U Z ≐ one ⟶ lt i R ⟶ lt j count ⟶
       cell (fillingCoordinates (coefficientTable F b d R H)
         (coefficientTable G b d count H) R count (succ H)) i j ≐ integerScalar (cell Z i j)) :=
  closeUniv 9 (.impI (.impI (.impI (diagram_coordinate _ _ _ _ _ _ _ _ _
    Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIntegralCoefficientCertificate
