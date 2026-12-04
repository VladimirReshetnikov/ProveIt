import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalIntegralCoefficientCertificate
import IPRADerivations.Foundations.BoundedPairSearch

/-!
# Find a bounded integral certificate for the original filling diagram

The search checks the literal diagram certificate against the originally
compiled rows at their shared coefficient horizon. Both witness code
bounds are parameters. A successful search supplies the computed mark
rank and the integral readout of the original filling coordinates.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIntegralCertificateSearch

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BoundedPairSearch (limit subst_limit)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials markedFullRank)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingPolynomialRows (commonHorizon subst_commonHorizon coefficientTable subst_coefficientTable)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit subst_certificateBit diagram_coordinate
  diagram_marked_rank integerScalar)
open TerminalWeylCoefficientSplit (fillingCoordinates)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_diagram_bit {m : ℕ} (σ : Fin n → PTm m) (D P b d count U Z : PTm n) :
    Syn.subst σ (diagramCertificateBit D P b d count U Z) =
    diagramCertificateBit (Syn.subst σ D) (Syn.subst σ P) (Syn.subst σ b) (Syn.subst σ d)
      (Syn.subst σ count) (Syn.subst σ U) (Syn.subst σ Z) := by
  simp only [diagramCertificateBit,subst_certificateBit,subst_coefficientTable,subst_commonHorizon,
    subst_increasingPolynomials,subst_diagramPolynomials,subst_retainedFillingCount,ConciseIPRA.PTm.subst_succ]

private def diagramQuery (D P b d count : PTm n) : PTm n :=
  pairT (pairT D P) (pairT (pairT b d) count)

ipra_subst diagramQuery [subst_pairT]

private def diagramTest : PTm 3 :=
  let x := var 2
  diagramCertificateBit (fstT (fstT x)) (sndT (fstT x))
    (fstT (fstT (sndT x))) (sndT (fstT (sndT x))) (sndT (sndT x)) (var 0) (var 1)

private theorem test_at (D P b d count U Z : PTm n) : Γ ⊢[PRAAx]
    inst3 diagramTest U Z (diagramQuery D P b d count) ≐ diagramCertificateBit D P b d count U Z := by
  simp only [diagramTest,inst3,subst_diagram_bit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,diagramQuery]
  have left := fst_pair (Γ := Γ) (pairT D P) (pairT (pairT b d) count)
  have right := snd_pair (Γ := Γ) (pairT D P) (pairT (pairT b d) count)
  have middle := right.fstE
  ipra_congr (diagramCertificateBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [left.fstE,left.sndE,middle.fstE,middle.sndE,right.sndE,.eqRefl U,.eqRefl Z]
    using [subst_diagram_bit]

/-- The first accepted pair code, or `limit A B` when there is no bounded certificate. -/
def diagramSearch (D P b d count A B : PTm n) : PTm n :=
  BoundedPairSearch.search diagramTest A B (diagramQuery D P b d count)

ipra_subst diagramSearch [BoundedPairSearch.subst_search,subst_diagramQuery]

private def expansionExists (D P b d count B U : PTm n) : Fm PTm n :=
  .ex (lt (var 0) (Syn.shift B) ⋏
    diagramCertificateBit (Syn.shift D) (Syn.shift P) (Syn.shift b) (Syn.shift d)
      (Syn.shift count) (Syn.shift U) (var 0) ≐ one)

ipra_subst expansionExists [Syn.subst_shift,Syn.shift_subst,subst_diagram_bit]

/-- There exist bounded inverse and expansion codes that pass the original certificate. -/
def boundedCertificate (D P b d count A B : PTm n) : Fm PTm n :=
  .ex (lt (var 0) (Syn.shift A) ⋏ expansionExists (Syn.shift D) (Syn.shift P) (Syn.shift b)
    (Syn.shift d) (Syn.shift count) (Syn.shift B) (var 0))

ipra_subst boundedCertificate [Syn.subst_shift,Syn.shift_subst,subst_expansionExists]

/-- The search result is always at most its failure sentinel. -/
theorem diagram_search_bound (D P b d count A B : PTm n) : Γ ⊢[PRAAx]
    le (diagramSearch D P b d count A B) (limit A B) :=
  BoundedPairSearch.search_bound diagramTest A B (diagramQuery D P b d count)

/-- Below the sentinel, both decoded codes are bounded and pass the actual diagram check. -/
theorem diagram_search_accepted (D P b d count A B : PTm n)
    (hs : Γ ⊢[PRAAx] lt (diagramSearch D P b d count A B) (limit A B)) :
    let w := diagramSearch D P b d count A B
    Γ ⊢[PRAAx] lt (fstT w) A ⋏ (lt (sndT w) B ⋏
      diagramCertificateBit D P b d count (fstT w) (sndT w) ≐ one) := by
  let w := diagramSearch D P b d count A B
  have h := BoundedPairSearch.search_accepted diagramTest A B (diagramQuery D P b d count) hs
  exact .andI h.andE₁ (.andI h.andE₂.andE₁
    ((test_at D P b d count (fstT w) (sndT w)).eqSymm.eqTrans h.andE₂.andE₂))

/-- Any explicit bounded pair that passes the original check makes the search succeed. -/
theorem diagram_search_of_witness (D P b d count A B U Z : PTm n)
    (hu : Γ ⊢[PRAAx] lt U A) (hz : Γ ⊢[PRAAx] lt Z B)
    (h : Γ ⊢[PRAAx] diagramCertificateBit D P b d count U Z ≐ one) :
    Γ ⊢[PRAAx] lt (diagramSearch D P b d count A B) (limit A B) :=
  BoundedPairSearch.search_of_witness diagramTest _ _ _ U Z hu hz ((test_at D P b d count U Z).eqTrans h)

private theorem certificate_of_success (D P b d count A B : PTm n)
    (hs : Γ ⊢[PRAAx] lt (diagramSearch D P b d count A B) (limit A B)) :
    Γ ⊢[PRAAx] boundedCertificate D P b d count A B := by
  let w := diagramSearch D P b d count A B
  let U := fstT w
  let Z := sndT w
  have h := diagram_search_accepted D P b d count A B hs
  have inner : Γ ⊢[PRAAx] expansionExists D P b d count B U := by
    refine .exI Z ?_
    simpa only [expansionExists,Fm.subst_and,Fm.subst_eq,subst_lt,subst_diagram_bit,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using (.andI h.andE₂.andE₁ h.andE₂.andE₂ : Γ ⊢[PRAAx]
        lt Z B ⋏ diagramCertificateBit D P b d count U Z ≐ one)
  refine .exI U ?_
  simpa only [boundedCertificate,Fm.subst_and,subst_lt,subst_expansionExists,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift] using (.andI h.andE₁ inner : Γ ⊢[PRAAx] lt U A ⋏ expansionExists D P b d count B U)

/-- Eliminate the bounded existential certificate into success of the original search. -/
theorem diagram_search_of_exists (D P b d count A B : PTm n)
    (h : Γ ⊢[PRAAx] boundedCertificate D P b d count A B) :
    Γ ⊢[PRAAx] lt (diagramSearch D P b d count A B) (limit A B) := by
  refine .exE h ?_
  let U : PTm (n + 1) := var 0
  let Tail := expansionExists (Syn.shift D) (Syn.shift P) (Syn.shift b) (Syn.shift d)
    (Syn.shift count) (Syn.shift B) U
  let F := lt U (Syn.shift A) ⋏ Tail
  let Δ := F :: Γ.map Fm.shift
  have tail : Δ ⊢[PRAAx] Tail := Prf.hyp0.andE₂
  refine .exE tail ?_
  let Z : PTm (n + 2) := var 0
  let D' := Syn.shift (Syn.shift D)
  let P' := Syn.shift (Syn.shift P)
  let b' := Syn.shift (Syn.shift b)
  let d' := Syn.shift (Syn.shift d)
  let count' := Syn.shift (Syn.shift count)
  let A' := Syn.shift (Syn.shift A)
  let B' := Syn.shift (Syn.shift B)
  let C := lt Z B' ⋏ diagramCertificateBit D' P' b' d' count' (Syn.shift U) Z ≐ one
  let Θ := C :: Δ.map Fm.shift
  have hu : Θ ⊢[PRAAx] lt (Syn.shift U) A' :=
    (Order.shift_lt (Prf.andE₁ (Prf.hyp0 : Δ ⊢[PRAAx] F))).wk
  have hz : Θ ⊢[PRAAx] lt Z B' := Prf.hyp0.andE₁
  have ht : Θ ⊢[PRAAx] diagramCertificateBit D' P' b' d' count' (Syn.shift U) Z ≐ one := Prf.hyp0.andE₂
  simpa only [Θ,C,Δ,F,Tail,D',P',b',d',count',A',B',Z,Fm.shift,Syn.shift,subst_lt,subst_diagramSearch,subst_limit]
    using diagram_search_of_witness D' P' b' d' count' A' B' (Syn.shift U) Z hu hz ht

/-- Success is equivalent to the bounded existence of inverse and expansion certificates. -/
theorem diagram_search_success_iff (D P b d count A B : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (lt (diagramSearch D P b d count A B) (limit A B)) (boundedCertificate D P b d count A B) :=
  .andI (.impI (certificate_of_success _ _ _ _ _ _ _ Prf.hyp0))
    (.impI (diagram_search_of_exists _ _ _ _ _ _ _ Prf.hyp0))

/-- The result equals the sentinel exactly when the bounded certificate does not exist. -/
theorem diagram_search_failure_iff (D P b d count A B : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (diagramSearch D P b d count A B ≐ limit A B) (neg (boundedCertificate D P b d count A B)) := by
  refine .andI (.impI (.impI ?_)) (.impI ?_)
  · exact lt_irrefl _ _
      (lt_congr Prf.hyp1 (.eqRefl _) (diagram_search_of_exists D P b d count A B Prf.hyp0))
  · refine .orE (lt_or_eq_of_le (diagram_search_bound D P b d count A B)) ?_ Prf.hyp0
    exact .botE _ (.impE Prf.hyp1 (certificate_of_success D P b d count A B Prf.hyp0))

/-- Bounded existence suffices for the literal diagram's computed full rank. -/
theorem diagram_rank_of_exists (D P b d count A B : PTm n)
    (h : Γ ⊢[PRAAx] boundedCertificate D P b d count A B) :
    Γ ⊢[PRAAx] markedFullRank D P b d count :=
  diagram_marked_rank _ _ _ _ _ _ _
    (diagram_search_accepted _ _ _ _ _ _ _ (diagram_search_of_exists _ _ _ _ _ _ _ h)).andE₂.andE₂

/-- The original filling coordinate reads the integer in the actual selected witness cell. -/
theorem diagram_coordinate_of_exists (D P b d count A B i j : PTm n)
    (h : Γ ⊢[PRAAx] boundedCertificate D P b d count A B)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (hj : Γ ⊢[PRAAx] lt j count) :
    let R := retainedFillingCount D d
    let F := increasingPolynomials D d
    let G := diagramPolynomials D P d count
    let H := commonHorizon F G b d R count
    Γ ⊢[PRAAx] cell (fillingCoordinates (coefficientTable F b d R H)
      (coefficientTable G b d count H) R count (succ H)) i j ≐
      integerScalar (cell (sndT (diagramSearch D P b d count A B)) i j) :=
  diagram_coordinate _ _ _ _ _ _ _ i j
    (diagram_search_accepted _ _ _ _ _ _ _ (diagram_search_of_exists _ _ _ _ _ _ _ h)).andE₂.andE₂ hi hj

/-- The bounded search, accepted result, and failure sentinel form a closed iPRA specification. -/
theorem diagram_search_specification_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (let D := var 0
     let P := var 1
     let b := var 2
     let d := var 3
     let count := var 4
     let A := var 5
     let B := var 6
     let w := diagramSearch D P b d count A B
     let hasCertificate := boundedCertificate D P b d count A B
     le w (limit A B) ⋏
       (Fm.iff (lt w (limit A B)) hasCertificate ⋏
         (Fm.iff (w ≐ limit A B) (neg hasCertificate) ⋏
           (lt w (limit A B) ⟶ lt (fstT w) A ⋏ (lt (sndT w) B ⋏
             diagramCertificateBit D P b d count (fstT w) (sndT w) ≐ one))))) :=
  closeUniv 7 (.andI (diagram_search_bound _ _ _ _ _ _ _)
    (.andI (diagram_search_success_iff _ _ _ _ _ _ _)
      (.andI (diagram_search_failure_iff _ _ _ _ _ _ _)
        (.impI (diagram_search_accepted _ _ _ _ _ _ _ Prf.hyp0)))))

/-- The rank implication has all diagram data and both bounds universally quantified in iPRA. -/
theorem diagram_rank_of_exists_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (boundedCertificate (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) ⟶
      markedFullRank (var 0) (var 1) (var 2) (var 3) (var 4)) :=
  closeUniv 7 (.impI (diagram_rank_of_exists _ _ _ _ _ _ _ Prf.hyp0))

/-- The original coordinate comparison is a closed iPRA consequence of bounded existence. -/
theorem diagram_coordinate_of_exists_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (let D := var 0
     let P := var 1
     let b := var 2
     let d := var 3
     let count := var 4
     let A := var 5
     let B := var 6
     let i := var 7
     let j := var 8
     let R := retainedFillingCount D d
     let F := increasingPolynomials D d
     let G := diagramPolynomials D P d count
     let H := commonHorizon F G b d R count
     boundedCertificate D P b d count A B ⟶ lt i R ⟶ lt j count ⟶
       cell (fillingCoordinates (coefficientTable F b d R H)
         (coefficientTable G b d count H) R count (succ H)) i j ≐
         integerScalar (cell (sndT (diagramSearch D P b d count A B)) i j)) :=
  closeUniv 9 (.impI (.impI (.impI (diagram_coordinate_of_exists _ _ _ _ _ _ _ _ _
    Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIntegralCertificateSearch
