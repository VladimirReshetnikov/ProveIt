import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryCap
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSelectedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalReportMargin
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra

/-! Separation of the actual selected roots from a rational query
follows from nonvanishing of their returned reference nearby. -/

set_option autoImplicit false
set_option maxHeartbeats 100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRootSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskBlaschkeFactorization (linearBody linearProduct linear_at)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSelectedFactors (selectedRoots selected_root_radii selected_factorization)
open CountedDiskPrincipalSplitChart
  (reference splitDegree splitBuffer reportSplitStage reference_value source_value)
open CountedDiskPrincipalBoundaryGeometry (chart_query_in_source)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery vertex_query_bound vertex_query_readback)
open QuadraticRightBoxGrid (centeredVertex)
open CountedDiskPrincipalNormalizedRoots (packet subst_normalizedRoots subst_circleRadius)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedDiskRetainedTaylorChart (chartPoint circleRadius)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_radius_mono distance_congr distance_symmetric)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (evaluate qzero subst_evaluate subst_qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub qnormSq squaredTolerance subst_bounded subst_qsub)
open GaussianRationalProductAlgebra (product_zero_at)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalValueEquality (difference_zero_of_equal_values value_equal_refl)
open PrincipalTaylorSplit (status)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSplitValueError (scheduled_error)
open GeneratedVertexNormSamples (principalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def listedZeros (P R N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    (evaluate (Syn.shift P) (entry (Syn.shift R) (var 0)) ≐ qzero))

def nonvanishingNearby (P z B : PTm n) : Fm PTm n :=
  .all (bounded (qsub (Syn.shift z) (var 0)) one (Syn.shift B) ⟶
    neg (evaluate (Syn.shift P) (var 0) ≐ qzero))

ipra_subst listedZeros [Syn.subst_shift, Syn.shift_subst]
ipra_subst nonvanishingNearby [Syn.subst_shift, Syn.shift_subst, one]

theorem selected_reference_zero (q J t c i : PTm n)
    (hs : Γ ⊢[PRAAx] status q J t ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (length (selectedRoots q J t c))) :
    Γ ⊢[PRAAx] evaluate (reference q J t c) (entry (selectedRoots q J t c) i) ≐ qzero := by
  let R := selectedRoots q J t c
  let x := entry R i
  have linearZero : Γ ⊢[PRAAx] inst2 linearBody i (pairT R x) ≐ qzero :=
    (linear_at R x i).eqTrans (difference_zero_of_equal_values x x (value_equal_refl x))
  have hit : Γ ⊢[PRAAx] linearProduct R (length R) x ≐ qzero :=
    product_zero_at linearBody (length R) i (pairT R x) hi linearZero
  exact (selected_factorization q J t c x hs).eqTrans
    ((qmul_congr (.eqRefl _) hit).eqTrans (qmul_zero_right _))

/-- Every listed root is outside the prescribed neighborhood if the
same reference is nonzero at all rational points in that neighborhood. -/
theorem guard_of_nonvanishing (P R N z B : PTm n)
    (hr : Γ ⊢[PRAAx] rootRadii R N) (hz : Γ ⊢[PRAAx] listedZeros P R N)
    (hn : Γ ⊢[PRAAx] nonvanishingNearby P z B) :
    Γ ⊢[PRAAx] rootGuard R N z B := by
  refine .allI (.impI ?_)
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  let v := entry (s R) i
  let e := qsub (s z) v
  have ha : Δ ⊢[PRAAx] GaussianRationalHorner.canonical v ⋏ bounded v (num 14) (num 15) :=
    hr.allOpen.wk.impE Prf.hyp0
  have hv : Δ ⊢[PRAAx] evaluate (s P) v ≐ qzero :=
    hz.allOpen.wk.impE Prf.hyp0
  have hnear : Δ ⊢[PRAAx] nonvanishingNearby (s P) (s z) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_nonvanishingNearby] using hn.shift.wk
  have exclude : Δ ⊢[PRAAx] bounded e one (s B) ⟶ neg (evaluate (s P) v ≐ qzero) := by
    simpa only [nonvanishingNearby,Fm.subst_imp,neg,Fm.subst_bot,Fm.subst_eq,subst_bounded,
      subst_qsub,subst_evaluate,subst_qzero,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using hnear.allE v
  have hl : Δ ⊢[PRAAx] lower e one (s B) := by
    refine (RationalArgmin.total (squaredTolerance one (s B)) (qnormSq e)).orE Prf.hyp0 ?_
    exact .botE _ ((exclude.wk.impE Prf.hyp0).impE hv.wk)
  exact .andI ha.andE₂ hl

ipra_subst splitDegree [GaussianTaylorSplitCore.subst_degree, PrincipalTaylorSplit.subst_source, QuadraticTaylorSplit.subst_horizon]
ipra_subst splitBuffer [GaussianTaylorSplitCore.subst_returnedPolynomial, PrincipalTaylorSplit.subst_source,
  QuadraticTaylorSplit.subst_horizon, QuadraticTaylorSplit.subst_splitStage]
ipra_subst packet [subst_splitDegree, PrincipalTaylorSplit.subst_roots]
ipra_subst selectedRoots [subst_packet,CountedDiskNormalizedRootPartition.subst_selected]
ipra_subst reference [subst_splitDegree,subst_splitBuffer,subst_circleRadius]

/-- An exact returned reference near an original report vertex
supplies the root-separation premise used by the counted factor margin. -/
theorem selected_guard (q J t c z L : PTm n)
    (hs : Γ ⊢[PRAAx] status q J t ≐ one)
    (hn : Γ ⊢[PRAAx] nonvanishingNearby (reference q J t c) z (unit (separationPrecision L))) :
    let R := selectedRoots q J t c
    Γ ⊢[PRAAx] rootGuard R (length R) z (unit (separationPrecision L)) := by
  intro R
  have allZeros : Γ ⊢[PRAAx] listedZeros (reference q J t c) R (length R) := by
    refine .allI (.impI ?_)
    let s (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (length (selectedRoots (s q) (s J) (s t) (s c))) :: Γ.map Fm.shift
    have hss : Δ ⊢[PRAAx] status (s q) (s J) (s t) ≐ one := by
      simpa only [Δ,s,Fm.shift,Syn.shift,Fm.subst_eq,PrincipalTaylorSplit.subst_status,one,
        ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hs.shift.wk
    have e := selected_reference_zero (Γ := Δ) (s q) (s J) (s t) (s c) i hss Prf.hyp0
    simpa only [Δ,s,Fm.shift,Syn.shift,R,subst_selectedRoots,subst_reference,subst_length] using e
  exact guard_of_nonvanishing _ R (length R) z _ (selected_root_radii q J t c) allZeros hn

theorem separation_budget (L : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (num 64*L) (unit (separationPrecision L)) := by
  let B := binaryLength (num 128*L)
  let D := unit (separationPrecision L)
  have t128 : Γ ⊢[PRAAx] le two (num 128) := le_of_eq_add (d := num 126) (by ipra_ring)
  have tL : Γ ⊢[PRAAx] le two (num 128*L) :=
    le_trans t128 (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 128) hL))
  have hp := (binary_length_correct (Γ := Γ) (num 128*L)).andE₁
  have paid : Γ ⊢[PRAAx] le (unit one) (unit B) :=
    le_trans (le_congr (Common.pw_one two).eqSymm (.eqRefl _) tL) hp
  have e : Γ ⊢[PRAAx] succ (separationPrecision L) ≐ B :=
    (Common.pos_of_one_le (Geometry.HypercubeSplit.exp_le_of_pw_le paid)).eqSymm
  have eq : Γ ⊢[PRAAx] unit B ≐ two*D :=
    (congrAp2 powF e.eqSymm (.eqRefl _)).eqTrans
      ((pw_succ two (separationPrecision L)).eqTrans (mul_comm _ _))
  have scale : Γ ⊢[PRAAx] le (two*(num 64*L)) (two*D) :=
    le_congr (by ipra_ring) eq hp
  exact (lt_or_le D (num 64*L)).orE
    (le_lt_absurd _ scale.wk (Order.mul_lt_mul_left Common.one_le_two Prf.hyp0)) Prf.hyp0

/-- The chart scales the prescribed normalized disk to a strict
fraction of half of the original left-edge offset. -/
theorem nearby_in_report_coordinates_sharp (L c z w : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] distanceBounded z w one (unit (separationPrecision L))) :
    Γ ⊢[PRAAx] distanceBounded (chartPoint c z) (chartPoint c w) (num 15) (num 512*L) := by
  let B := unit (separationPrecision L)
  let D := num 8*B
  have h8 := Common.one_le_succ (Γ := Γ) (num 7)
  have hB := unit_positive (Γ := Γ) (separationPrecision L)
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ h8 hB
  have h512 := Common.one_le_succ (Γ := Γ) (num 511)
  have hd := Common.one_le_mul _ _ h512 hL
  have scale := distance_mul_left h8 hB (radius_bounded (num 15) (num 8) h8) h
  have value : Γ ⊢[PRAAx] distanceBounded (chartPoint c z) (chartPoint c w) (num 15) D :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (sum_distance c c _ _ zero _ D hD (distance_refl_zero c D hD) scale)
  have pay : Γ ⊢[PRAAx] le (num 15*(num 512*L)) (num 15*D) := by
    dsimp only [D]
    ipra_le 120*sl (separation_budget L hL)
  exact distance_radius_mono _ _ _ _ _ _ hD hd pay value

theorem nearby_in_report_coordinates (L c z w : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] distanceBounded z w one (unit (separationPrecision L))) :
    Γ ⊢[PRAAx] distanceBounded (chartPoint c z) (chartPoint c w) one (num 32*L) := by
  have h512 := Common.one_le_succ (Γ := Γ) (num 511)
  have h32 := Common.one_le_succ (Γ := Γ) (num 31)
  refine distance_radius_mono _ _ _ _ _ _
    (Common.one_le_mul _ _ h512 hL) (Common.one_le_mul _ _ h32 hL) ?_
    (nearby_in_report_coordinates_sharp L c z w hL h)
  ipra_le 32*sl (zero_le L)

/-- All of the rational points involved in the separation test are
inside the original chart disk, and their physical distance from
the active left vertex is at most half its boundary offset. -/
theorem report_nearby_query (J S H i j L r : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (two*S))
    (h : Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) r one (unit (separationPrecision L))) :
    Γ ⊢[PRAAx] bounded r one one ⋏
      distanceBounded (chartPoint (vertexCenter J S H j) r) (centeredVertex J S H i j) one (num 32*L) := by
  let z := vertexQuery S i
  let c := vertexCenter J S H j
  let B := unit (separationPrecision L)
  have hB := unit_positive (Γ := Γ) (separationPrecision L)
  have h5 := Common.one_le_succ (Γ := Γ) (num 4)
  have five_le : Γ ⊢[PRAAx] le (num 5) B := by
    have t : Γ ⊢[PRAAx] le (num 5) (num 64*L) := by ipra_le 64*sl hL+59
    exact le_trans t (separation_budget L hL)
  have hsym := distance_symmetric _ _ _ _ hB h
  have hn := GaussianReconstructionRoots.norm_from_distance r z one B (num 4) (num 5)
    hB h5 hsym (vertex_query_bound S i hS hl hr)
  have h15 : Γ ⊢[PRAAx] bounded r one one := by
    refine bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ hB h5) (le_refl one) ?_ hn
    ipra_le sl five_le
  have dist := nearby_in_report_coordinates L c r z hL hsym
  exact .andI h15 (distance_congr (.eqRefl _) (vertex_query_readback J S H i j hS) (.eqRefl _) (.eqRefl _) dist)

/-- A selected split root close enough to threaten separation forces
the original stored principal polynomial to be small at its literal
chart image, at the actual returned split's error precision. -/
theorem selected_nearby_source_small (q J L S H i j k : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hs : Γ ⊢[PRAAx] status q J (reportSplitStage q J L) ≐ one) :
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let R := selectedRoots q J t c
    let r := entry R k
    (Γ ⊢[PRAAx] lt k (length R)) →
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) r one (unit (separationPrecision L))) →
    (Γ ⊢[PRAAx] bounded (principalValue q J (prescribedStage q J L) (chartPoint c r)) one (unit (succ t))) := by
  intro t c R r hk hnear
  let z := chartPoint c r
  let P := principalValue q J (prescribedStage q J L) z
  have disk := (report_nearby_query J S H i j L r hL hS hl hr hnear).andE₁
  have root := selected_reference_zero q J t c k hs hk
  have split := scheduled_error q J t z hs (chart_query_in_source J S H j r hS hH hj disk)
  have actual := distance_congr (source_value q J L z)
    ((reference_value q J t c r hs).eqSymm.eqTrans root) (.eqRefl _) (.eqRefl _) split
  exact (GaussianReconstructionRoots.distance_zero_iff P one (unit (succ t)) (unit_positive _)).iffMp actual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRootSeparation
