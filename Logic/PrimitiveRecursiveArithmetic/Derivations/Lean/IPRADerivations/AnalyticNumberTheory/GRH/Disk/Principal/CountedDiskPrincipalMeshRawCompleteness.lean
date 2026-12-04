import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshComparator
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshCompleteness

/-! The original analytic wider-box hypothesis pays the lower norm
of the exact computed principal raw observation at the mesh nodes. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshRawCompleteness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms naturalTerms_sound termValue)
open StandardArithmetic (eval_add eval_mul eval_two holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshCompleteness (tested_node_margins)
open CountedDiskPrincipalMeshComparator (eligible_node_comparison floorDenominator raw_floor_from_source rawSample)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open PrincipalRightBoxGrid (vertex)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open WiderBoxMargin (InWiderBox)
open ComplexQuarticBoxCover (InBox)
open DirichletCharacter

variable {n : ℕ}

/-- At every original eligible signed node, the wider-box exclusion
supplies the precise lower check for the paid raw comparator. -/
theorem wider_box_raw_floor (q J L S H i j u : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 8 ≤ termValue L e) (hS : 0 < termValue S e)
    (hH : termValue H e = termValue J e+8)
    (hl : termValue S e ≤ 2*termValue i e) (hr : termValue i e ≤ 4*termValue S e)
    (hj : termValue j e ≤ 2*(termValue H e*termValue S e))
    (hz₀ : InBox (termValue L e) (termValue J e+8)
      (vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)))
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ w, InWiderBox (termValue L e) (termValue J e+8) w → LFunctionTrivChar₁ (termValue q e) w ≠ 0) :
    let K := succ (reportSplitStage q J L)
    let D := clearanceDenominator q J L
    let M := mesh q J K D
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let d := rawDen z
    let v := rawSample q J L (realNumerator (anchor J) z) d (imaginaryPositive z) (imaginaryNegative z) d
    naturalTerms.Holds (bounded u one one) e →
    naturalTerms.Holds (distanceBounded (vertexQuery S i) u (M+B) (B*M)) e →
    naturalTerms.Holds (lower v one (floorDenominator q J L)) e := by
  intro K D M B z d v hu hn
  let P := evaluate (source q J K) z
  let F := lower P (num 3) (unit (CountedDiskPrincipalMeshBudget.meshExponent q J L+two))
  have floor : naturalTerms.Holds F e :=
    (tested_node_margins q J L S H i j u e hq (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL)
      hS hH hj hz₀ hnz hu hn).2
  let Γ : List (Fm PTm n) :=
    [le one q,le (num 8) L,le one S,le H (J+num 8),le S (two*i),le i (num 4*S),le j (two*(H*S)),
      bounded u one one,distanceBounded (vertexQuery S i) u (M+B) (B*M),F]
  have sat : ∀ f ∈ Γ, naturalTerms.Holds f e := by
    intro f hf
    simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (holds_le _ _ e).2 hq
    · exact (holds_le _ _ e).2 (by simpa only [eval_numeral] using hL)
    · exact (holds_le _ _ e).2 hS
    · exact (holds_le _ _ e).2 (by rw [eval_add,eval_numeral,hH])
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul,eval_two] using hl)
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul,eval_numeral] using hr)
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul,eval_two] using hj)
    · exact hu
    · exact hn
    · exact floor
  have qa : Γ ⊢[PRAAx] le one q := Prf.hyp0
  have La : Γ ⊢[PRAAx] le (num 8) L := Prf.hyp0.wk
  have Sa : Γ ⊢[PRAAx] le one S := Prf.hyp0.wk.wk
  have Ha : Γ ⊢[PRAAx] le H (J+num 8) := Prf.hyp0.wk.wk.wk
  have il : Γ ⊢[PRAAx] le S (two*i) := Prf.hyp0.wk.wk.wk.wk
  have ir : Γ ⊢[PRAAx] le i (num 4*S) := Prf.hyp0.wk.wk.wk.wk.wk
  have jr : Γ ⊢[PRAAx] le j (two*(H*S)) := Prf.hyp0.wk.wk.wk.wk.wk.wk
  have ua : Γ ⊢[PRAAx] bounded u one one := Prf.hyp0.wk.wk.wk.wk.wk.wk.wk
  have na : Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M) := Prf.hyp0.wk.wk.wk.wk.wk.wk.wk.wk
  have lowerP : Γ ⊢[PRAAx] F := Prf.hyp0.wk.wk.wk.wk.wk.wk.wk.wk.wk
  have compare := eligible_node_comparison q J L S H i j u qa La Sa Ha il ir jr ua na
  exact naturalTerms_sound (raw_floor_from_source q J L v P lowerP compare) e sat

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshRawCompleteness
