import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedAcceptance
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSourceClearance
import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalSquareGrid
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalHornerLipschitz

/-! A finite signed mesh certificate pays the selected-root separation
test at the original principal Taylor stage. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalClearanceGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bounded_reflection)
open CountedDiskPrincipalBoundaryPhase (chart_query_anchor)
open CountedDiskPrincipalNormalizedRoots (subst_chartPoint)
open CountedDiskPrincipalSourceClearance (clearanceDenominator reference_nonzero_of_source_lower)
open CountedDiskPrincipalSelectedFactors (selectedRoots selected_root_radii)
open CountedDiskPrincipalRootSeparation (selected_reference_zero subst_selectedRoots)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedDiskPrincipalSplitChart (reportSplitStage source_value)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskRetainedTaylorChart (chartPoint circleRadius)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono subst_unit)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (evaluate subst_evaluate positive_product)
open GaussianRationalHornerLipschitz (constant evaluation_bound subst_constant)
open GaussianRationalLowerBounds (lower lower_congr subst_lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qsub qnormSq squaredTolerance boundedSyntax subst_bounded subst_distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSquareGrid (grid nearestIndex covering subst_grid)
open GaussianReconstructionRoots (distance_triangle norm_from_distance)
open GeneratedVertexNormSamples (principalValue)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorScheduledTable (scheduledTable scheduled_length scheduled_lookup subst_scheduledTable)
open PrincipalTaylorSplit (source status subst_source subst_status)
open PrincipalTaylorSplitValueError (coefficient_bound)
open GaussianMonicResidualRadius (euclideanCoefficientBounds)
open QuadraticTaylorSplit (magnitude)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor subst_termCountFor)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- Only signed mesh points inside the chart and the enlarged clearance
neighborhood have to pass the original stored-polynomial norm test. -/
def certificate (C c z M B D : PTm n) : Fm PTm n :=
  let s (v : PTm n) := Syn.shift v
  let xs := grid one (s M)
  let u := entry xs (var 0)
  .all (lt (var 0) (length xs) ⟶ bounded u one one ⟶
    distanceBounded (s z) u (s M+s B) (s B*s M) ⟶
    lower (evaluate (s C) (chartPoint (s c) u)) (num 3) (s D))

ipra_subst certificate [Syn.subst_shift,Syn.shift_subst,one]

def certificateSyntax (C c z M B D : PTm n) : BFm n :=
  let s (w : PTm n) := Syn.shift w
  let u := entry (grid one (s M)) (var 0)
  let threshold := squaredTolerance (num 3) (s D)
  let value := qnormSq (evaluate (s C) (chartPoint (s c) u))
  .all (length (grid one M)) (.imp (boundedSyntax u one one)
    (.imp (boundedSyntax (qsub (s z) u) (s M+s B) (s B*s M))
      (.le (RationalArgmin.left threshold value) (RationalArgmin.left value threshold))))

theorem certificate_formula (C c z M B D : PTm n) :
    formula (certificateSyntax C c z M B D) = certificate C c z M B D := by
  simp only [certificateSyntax,formula,certificate,Syn.shift,subst_grid,subst_length,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  rfl

def certificateBit (C c z M B D : PTm n) : PTm n :=
  bit (certificateSyntax C c z M B D) var

theorem certificate_bit (C c z M B D : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (certificateBit C c z M B D ≐ one) (certificate C c z M B D) := by
  simpa only [certificateBit,Fm.subst_id,certificate_formula] using
    bounded_reflection (Γ := Γ) (certificateSyntax C c z M B D) var

theorem certificate_at (C c z M B D i : PTm n)
    (h : Γ ⊢[PRAAx] certificate C c z M B D)
    (hi : Γ ⊢[PRAAx] lt i (length (grid one M)))
    (hu : Γ ⊢[PRAAx] bounded (entry (grid one M) i) one one)
    (hclose : Γ ⊢[PRAAx] distanceBounded z (entry (grid one M) i) (M+B) (B*M)) :
    Γ ⊢[PRAAx] lower (evaluate C (chartPoint c (entry (grid one M) i))) (num 3) D := by
  let u := entry (grid one M) i
  have row : Γ ⊢[PRAAx] lt i (length (grid one M)) ⟶ bounded u one one ⟶
      distanceBounded z u (M+B) (B*M) ⟶ lower (evaluate C (chartPoint c u)) (num 3) D := by
    simpa only [certificate,Fm.subst_imp,subst_lt,subst_length,subst_grid,subst_entry,subst_bounded,
      subst_distanceBounded,subst_lower,subst_evaluate,subst_chartPoint,PTm.subst_add,PTm.subst_mul,PTm.subst_num,
      one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  exact ((row.impE hi).impE hu).impE hclose

/-- Round an actual selected-root query to the signed grid. Its index is
live, it stays in the complete chart, and the enlarged test is paid. -/
theorem covered (M B z r : PTm n)
    (hM : Γ ⊢[PRAAx] le (num 15) M) (hB : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] bounded r (num 14) (num 15))
    (hne : Γ ⊢[PRAAx] distanceBounded z r one B) :
    let i := nearestIndex one M r
    let u := entry (grid one M) i
    Γ ⊢[PRAAx] lt i (length (grid one M)) ⋏ bounded u one one ⋏
      distanceBounded z u (M+B) (B*M) ⋏ distanceBounded r u one M := by
  intro i u
  have h15 := Common.one_le_succ (Γ := Γ) (num 14)
  have h1 := le_trans h15 hM
  have hR : Γ ⊢[PRAAx] bounded r one one :=
    bounded_radius_mono r _ _ _ _ h15 (le_refl one) (by ipra_le 1) hr
  have hit := covering one M r h1 hR
  have bd := norm_from_distance u r one M (num 14) (num 15) h1 h15
    (distance_symmetric _ _ _ _ h1 hit.andE₂) hr
  have hU : Γ ⊢[PRAAx] bounded u one one :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ h1 h15) (le_refl one) (by ipra_le sl hM) bd
  have near : Γ ⊢[PRAAx] distanceBounded z u (M+B) (B*M) := distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle z r u one B one M hB h1 hne hit.andE₂)
  exact .andI hit.andE₁ (.andI hU (.andI near hit.andE₂))

private theorem chart_close (c u r M : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] distanceBounded u r one M) :
    Γ ⊢[PRAAx] distanceBounded (chartPoint c u) (chartPoint c r) two M := by
  have h8 := Common.one_le_succ (Γ := Γ) (num 7)
  have cap : Γ ⊢[PRAAx] bounded circleRadius two one :=
    bounded_radius_mono _ _ _ _ _ h8 (le_refl one) (by ipra_le 1) (radius_bounded (num 15) (num 8) h8)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (sum_distance c c _ _ zero _ M hM (distance_refl_zero c M hM) (distance_mul_left_one hM cap h))

private theorem scheduled_coefficient_bounds (q J k : PTm n) :
    Γ ⊢[PRAAx] coefficientBounds (scheduledTable q J k) (magnitude q J) := by
  refine .allI (.impI ?_)
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let C := scheduledTable (s q) (s J) (s k)
  let N := termCountFor (s q) (s J) (s k)
  let Δ := lt i (length C) :: Γ.map Fm.shift
  have atIndex := scheduled_lookup (Γ := Δ) (s q) (s J) (s k) i
    (lt_congr (.eqRefl _) (scheduled_length _ _ _) Prf.hyp0)
  have out := bound_congr atIndex.eqSymm (.eqRefl _) (.eqRefl _)
    (coefficient_bound (Γ := Δ) (s q) (s J) (coefficientPrecisionFor (s q) (s J) (s k)) (monus N (succ i)))
  simpa only [coefficientBounds,euclideanCoefficientBounds,Δ,i,s,Syn.shift,C,N,subst_scheduledTable,
    QuadraticTaylorSplit.subst_magnitude] using out

def lip (q J K : PTm n) : PTm n :=
  constant (pred (termCountFor q J K)) (anchor J) (magnitude q J)

def mesh (q J K D : PTm n) : PTm n := num 16*(D*succ (lip q J K))

theorem mesh_paid (q J K D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (num 15) (mesh q J K D) ⋏ le ((lip q J K*two)*D) (mesh q J K D) := by
  let U := lip q J K
  let T := mesh q J K D
  have p := Common.one_le_mul D (succ U) hD (Common.one_le_succ _)
  have first : Γ ⊢[PRAAx] le (num 15) T := by
    dsimp only [T,mesh]
    ipra_le 16*sl p+1
  have second : Γ ⊢[PRAAx] le ((U*two)*D) T := by
    dsimp only [T,mesh]
    ipra_le 14*sl (zero_le (U*D))+16*sl (zero_le D)
  exact .andI first second

/-- Exact finite verification of the paid stored lower input.
The table, radius, term count and mesh are all literal PR programs. -/
theorem stored_lower (q J L S H j z r B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hB : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] bounded r (num 14) (num 15))
    (hnear : Γ ⊢[PRAAx] distanceBounded z r one B) :
    let K := succ (reportSplitStage q J L)
    let c := vertexCenter J S H j
    let D := clearanceDenominator q J L
    let M := mesh q J K D
    (Γ ⊢[PRAAx] certificate (source q J K) c z M B D) →
    (Γ ⊢[PRAAx] lower (principalValue q J (prescribedStage q J L) (chartPoint c r)) two D) := by
  intro K c D M hcert
  let C := source q J K
  let i := nearestIndex one M r
  let u := entry (grid one M) i
  let x := chartPoint c u
  let y := chartPoint c r
  let N := pred (termCountFor q J K)
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hm := mesh_paid q J K D hD
  have hM := le_trans (Common.one_le_succ (num 14)) hm.andE₁
  have hit := covered M B z r hm.andE₁ hB hr hnear
  have Hr : Γ ⊢[PRAAx] bounded r one one :=
    bounded_radius_mono r _ _ _ _ (Common.one_le_succ (num 14)) (le_refl one) (by ipra_le 1) hr
  have HU := chart_query_anchor J S H j u hS hH hj hit.andE₂.andE₁
  have HY := chart_query_anchor J S H j r hS hH hj Hr
  have hc := chart_close c u r M hM (distance_symmetric _ _ _ _ hM hit.andE₂.andE₂.andE₂)
  have hlen : Γ ⊢[PRAAx] length C ≐ succ N :=
    (scheduled_length q J K).eqTrans (Common.pos_of_one_le (termCountFor_positive q J K))
  have diff := evaluation_bound C x y N (anchor J) (magnitude q J) two M
    hlen (scheduled_coefficient_bounds q J K) HU HY hM hc
  have fit : Γ ⊢[PRAAx] distanceBounded (evaluate C x) (evaluate C y) one D :=
    distance_radius_mono _ _ _ _ _ _ hM hD
      (le_congr (.eqRefl _) (one_mul _).eqSymm hm.andE₂) diff
  have start := certificate_at C c z M B D i hcert hit.andE₁ hit.andE₂.andE₁ hit.andE₂.andE₂.andE₁
  have low := lower_after_error _ _ two one D (le_refl one) hD
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) start) fit
  exact lower_congr (source_value q J L y) (.eqRefl _) (.eqRefl _) low

private theorem subst_vertexCenter {m : ℕ} (σ : Fin n → PTm m) (J S H j : PTm n) :
    Syn.subst σ (vertexCenter J S H j) =
      vertexCenter (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ H) (Syn.subst σ j) := by
  simp only [vertexCenter,QuadraticRightBoxGrid.centeredVertex,subst_pairT,
    RationalIntegerNormalization.subst_normalize,ZT.subst,QuarticTaylorCoefficientProgram.subst_anchor,
    PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

private theorem subst_reportSplitStage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) = reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage,PrincipalTaylorPrescribedBudget.prescribedStage,PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT,QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT,PTm.subst_add,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

ipra_subst lip [PTm.subst_pred,subst_termCountFor,QuarticTaylorCoefficientProgram.subst_anchor,QuadraticTaylorSplit.subst_magnitude]
ipra_subst mesh [PTm.subst_num]
ipra_subst clearanceDenominator [subst_reportSplitStage,subst_unit,two]

/-- The finite signed mesh certificate supplies the entire object
root guard for the original successful principal split. -/
theorem guard_from_certificate (q J L S H j z B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hB : Γ ⊢[PRAAx] le one B)
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one) :
    let t := reportSplitStage q J L
    let C := source q J (succ t)
    let c := vertexCenter J S H j
    let R := selectedRoots q J t c
    let D := clearanceDenominator q J L
    let M := mesh q J (succ t) D
    (Γ ⊢[PRAAx] certificate C c z M B D) →
    (Γ ⊢[PRAAx] rootGuard R (length R) z B) := by
  intro t C c R D M hcert
  have radii := selected_root_radii (Γ := Γ) q J t c
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (length R)) :: Γ.map Fm.shift
  let r := entry (s R) i
  let t' := reportSplitStage (s q) (s J) (s L)
  let c' := vertexCenter (s J) (s S) (s H) (s j)
  let R' := selectedRoots (s q) (s J) t' c'
  let D' := clearanceDenominator (s q) (s J) (s L)
  let C' := source (s q) (s J) (succ t')
  let M' := mesh (s q) (s J) (succ t') D'
  have roots : s R = R' := by simp only [s,Syn.shift,R,R',t,t',c,c',subst_selectedRoots,subst_reportSplitStage,subst_vertexCenter]
  have hit : Δ ⊢[PRAAx] lt i (length R') := by
    have hi : Δ ⊢[PRAAx] lt i (s (length R)) := Prf.hyp0
    simpa only [s,Syn.shift,subst_length,← roots] using hi
  let r' := entry R' i
  have hr : Δ ⊢[PRAAx] bounded r (num 14) (num 15) := (radii.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s (length R)))).andE₂
  have br : Δ ⊢[PRAAx] bounded r' (num 14) (num 15) := by simpa only [r,r',roots] using hr
  have hs' : Δ ⊢[PRAAx] status (s q) (s J) t' ≐ one := by
    simpa only [Δ,s,Fm.shift,Syn.shift,Fm.subst_eq,subst_status,subst_reportSplitStage,t',one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hs.shift.wk
  have hH' : Δ ⊢[PRAAx] le (s H) (s J+num 8) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_num] using hH.shift.wk
  have hj' : Δ ⊢[PRAAx] le (s j) (two*(s H*s S)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,two,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hj.shift.wk
  have hc : Δ ⊢[PRAAx] certificate C' c' (s z) M' (s B) D' := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_certificate,subst_source,subst_mesh,subst_clearanceDenominator,
      subst_vertexCenter,subst_reportSplitStage,ConciseIPRA.PTm.subst_succ,C,C',M,M',D,D',t,t',c,c'] using hcert.shift.wk
  have sep : Δ ⊢[PRAAx] lower (qsub (s z) r') one (s B) := by
    let W := distanceBounded (s z) r' one (s B)
    refine (RationalArgmin.total (squaredTolerance one (s B)) (qnormSq (qsub (s z) r'))).orE Prf.hyp0 ?_
    have hh : (W :: Δ) ⊢[PRAAx] W := Prf.hyp0
    have lo := stored_lower (s q) (s J) (s L) (s S) (s H) (s j) (s z) r' (s B)
      ((Order.shift_one_le hS).wk (ψ := lt i (s (length R)))).wk
      hH'.wk hj'.wk ((Order.shift_one_le hB).wk (ψ := lt i (s (length R)))).wk br.wk hh hc.wk
    have node := chart_query_anchor (Γ := W :: Δ) (s J) (s S) (s H) (s j) r'
      ((Order.shift_one_le hS).wk (ψ := lt i (s (length R)))).wk hH'.wk hj'.wk
      (bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 14)) (le_refl one) (by ipra_le 1) br.wk)
    have nonzero := reference_nonzero_of_source_lower (s q) (s J) (s L) c' r' hs'.wk node lo
    exact .botE _ (nonzero.impE (selected_reference_zero (s q) (s J) t' c' i hs'.wk hit.wk))
  have eq : r' = r := congrArg (fun rows => entry rows i) roots.symm
  rw [eq] at sep
  change Δ ⊢[PRAAx] bounded r (num 14) (num 15) ⋏ lower (qsub (s z) r) one (s B)
  exact .andI hr sep

/-- Verification bit for the original reported chart and its original
left-column query. -/
def reportCertificateBit (q J L S H i j : PTm n) : PTm n :=
  let K := succ (reportSplitStage q J L)
  let D := clearanceDenominator q J L
  certificateBit (source q J K) (vertexCenter J S H j) (vertexQuery S i) (mesh q J K D)
    (unit (separationPrecision L)) D

theorem report_guard_from_bit (q J L S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one)
    (hbit : Γ ⊢[PRAAx] reportCertificateBit q J L S H i j ≐ one) :
    let R := selectedRoots q J (reportSplitStage q J L) (vertexCenter J S H j)
    Γ ⊢[PRAAx] rootGuard R (length R) (vertexQuery S i) (unit (separationPrecision L)) := by
  let K := succ (reportSplitStage q J L)
  let D := clearanceDenominator q J L
  let B := unit (separationPrecision L)
  let c := vertexCenter J S H j
  let z := vertexQuery S i
  have cert := (certificate_bit (source q J K) c z (mesh q J K D) B D).iffMp hbit
  exact guard_from_certificate q J L S H j z B hS hH hj (unit_positive _) hs cert

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalClearanceGrid
