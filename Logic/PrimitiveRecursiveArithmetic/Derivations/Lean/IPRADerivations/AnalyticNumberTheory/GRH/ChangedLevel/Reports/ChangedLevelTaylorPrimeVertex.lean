import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedEulerStep
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFullReportEvaluatorAgreement

/-!
# Euler change of level at the literal Taylor vertices

The named prime step for the actual strided raw values transports to
both original Taylor tables at the same report vertex. Their Taylor
anchors may differ.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelTaylorPrimeVertex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_symm diagonal_refl cross_trans)
open GaussianNameArithmetic (multiplyF multiplyData multiply_equivalent)
open GaussianRationalHorner (canonical canonical_pair positive_product)
open RationalNormalForm (normalize_well_formed)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)
open RetainedWideVertexAgreement (vertex_ordinate_bound)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev taylorF := RetainedTaylorEvaluationName.nameF
abbrev factorF := ChangedLevelEulerFactorName.nameF

def data (q ordinal J S H i j : PTm n) : PTm n :=
  RetainedTaylorEvaluationName.data q ordinal J (centeredVertex J S H i j)

def factorData (q ordinal d S H i j : PTm n) : PTm n :=
  ChangedLevelEulerFactorName.data q ordinal d i S j (S*H) S

def productF : PR 2 := multiplyF taylorF factorF

def productData (q ordinal d J S H i j : PTm n) : PTm n :=
  multiplyData taylorF factorF (data q ordinal J S H i j) (factorData q ordinal d S H i j)

theorem taylor_source_at_vertex (q ordinal J S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J (centeredVertex J S H i j) := by
  let w := centeredVertex J S H i j
  have hcan : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have hOrd := le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm S H)) hj
  have hx := equivalent_inner_radius J w (centered_vertex_inner_disk J S H i j hS hl hr hOrd hH)
  exact .andI (Common.pos_of_one_le hq) (.andI ho (.andI hcan hx))

/-- The original larger-level Taylor name is the original source Taylor
name multiplied by the regular local Euler correction at the same vertex. -/
theorem prime_step_at_vertex (q ordinal d J K S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hd : Γ ⊢[PRAAx] prime d)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hK : Γ ⊢[PRAAx] le H (K+num 8)) :
    Γ ⊢[PRAAx] crossEquivalent taylorF productF
      (data (q*d) (changedIndex q (q*d) ordinal) K S H i j) (productData q ordinal d J S H i j) := by
  let Q := q*d
  let b := changedIndex q Q ordinal
  let stride : PTm n := num 16
  let rawF := RawCharacterStridedName.nameF
  let x := RawCharacterStridedName.data q ordinal i S j (S*H) S H stride
  let y := RawCharacterStridedName.data Q b i S j (S*H) S H stride
  let v := data q ordinal J S H i j
  let w := data Q b K S H i j
  let e := factorData q ordinal d S H i j
  have hd₁ := Common.one_le_of_pos (prime_eq_succ_pred hd)
  have hQ := positive_product q d hq hd₁
  have hdiv : Γ ⊢[PRAAx] dvd q Q := dvd_of_eq' (Common.pos_of_one_le hq) (.eqRefl Q)
  have hi := (changedIndex_live (Common.pos_of_one_le hq) (Common.pos_of_one_le hQ) hdiv ho).andE₁
  have left : Γ ⊢[PRAAx] le S ((two*stride)*i) := le_congr (.eqRefl _) (by dsimp only [stride]; ipra_ring) hl
  have src : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal i S j (S*H) S H stride :=
    .andI hq (.andI ho (.andI hS (.andI left (.andI hS
      (.andI (vertex_ordinate_bound S H j hS hj) (Common.one_le_succ (num 15)))))))
  have rawSource := RawCharacterStridedName.name_pointCN q ordinal i S j (S*H) S H stride src
  have factorPoint := ChangedLevelEulerFactorName.name_pointCN q ordinal d i S j (S*H) S
    (.andI hq (.andI ho (.andI hd₁ (.andI hS hS))))
  have srcTaylor := RetainedTaylorEvaluationName.name_pointCN q ordinal J _
    (taylor_source_at_vertex q ordinal J S H i j hq ho hS hl hr hj hJ)
  have srcEq : Γ ⊢[PRAAx] crossEquivalent taylorF rawF v x :=
    RetainedFullReportEvaluatorAgreement.cross_agreement_at_vertex q ordinal J S H i j hq ho hS hl hr hj hJ
  have dstEq : Γ ⊢[PRAAx] crossEquivalent taylorF rawF w y :=
    RetainedFullReportEvaluatorAgreement.cross_agreement_at_vertex Q b K S H i j hQ hi hS hl hr hj hK
  have primeStep := ChangedLevelNamedEulerStep.cross_agreement q d ordinal i S j (S*H) S H stride src hd
  have sameProduct := multiply_equivalent rawF taylorF factorF factorF x v e e rawSource srcTaylor factorPoint factorPoint
    (cross_to_diagonal _ _ _ _ (cross_symm _ _ _ _ srcEq)) (diagonal_refl factorF e)
  exact cross_trans _ _ _ _ _ _ (cross_trans _ _ _ _ _ _ dstEq primeStep) sameProduct

theorem prime_step_vertex_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    ((le one (var 0) ⋏ lt (var 1) (count (var 0)) ⋏ prime (var 2) ⋏
      le one (var 5) ⋏ le (var 5) (num 32*var 7) ⋏ le (var 7) (num 4*var 5) ⋏
      le (var 8) (two*(var 5*var 6)) ⋏ le (var 6) (var 3+num 8) ⋏ le (var 6) (var 4+num 8)) ⟶
      crossEquivalent taylorF productF
        (data (var 0*var 2) (changedIndex (var 0) (var 0*var 2) (var 1))
          (var 4) (var 5) (var 6) (var 7) (var 8))
        (productData (var 0) (var 1) (var 2) (var 3) (var 5) (var 6) (var 7) (var 8))) := by
  apply closeUniv 9
  refine .impI ?_
  exact prime_step_at_vertex (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelTaylorPrimeVertex
