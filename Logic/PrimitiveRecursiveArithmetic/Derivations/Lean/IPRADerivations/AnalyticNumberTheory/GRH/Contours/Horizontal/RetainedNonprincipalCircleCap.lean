import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalRawFiniteCap
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalNonprincipalChart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalRawChart
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalBoundaryPhase

/-! # The actual nonprincipal cap on both original horizontal circles -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalCircleCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexQuarticDyadicTail (dyadic)
open CountedDiskCauchyUnitCircle (unitCircleCap subst_unitCircleCap)
open CountedDiskPrincipalBoundaryPhase (phase_bound_from_coordinate)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (block count subst_count)
open NonprincipalExponentTaylorSplit (roots)
open RawCharacterPrecision (cutoffClock)
open RetainedFullReportEvaluatorAgreement (rawData)
open RetainedHorizontalMarkOfSplit (nonprincipalChart normBounds)
open RetainedHorizontalNonprincipalCenter (bin_center_lower)
open RetainedHorizontalMarkSearch (eligible findMark)
open RetainedHorizontalNonprincipalChart (sourceTable subst_sourceTable scorer_against_raw_at scorerCircleCap
  binScorerCircleCap nonprincipalBinChart bin_split_circle_cap prescribed_nonprincipal_mark)
open RetainedHorizontalRawChart (queryDen queryRe queryPos queryNeg bin_query_guards)
open RetainedHorizontalWideChart (atPoint binAtPoint bin_query_inside)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedNonprincipalRawFiniteCap (raw_finite_cap)
open RetainedRadiusMark (radiusMark)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem raw_clock_room (q t : PTm n) (ht : Γ ⊢[PRAAx] le two t) :
    let M := dyadic t
    let p := cutoffClock q t
    Γ ⊢[PRAAx] le (q*M) (unit p) ⋏ le (num 3*M) (unit p) := by
  intro M p
  have eq : Γ ⊢[PRAAx] unit p ≐ (unit q*unit t)*M := by
    unfold p cutoffClock M dyadic
    refine (pw_add two q (num 3*t)).eqTrans ?_
    have e : Γ ⊢[PRAAx] unit (num 3*t) ≐ unit t*unit (two*t) :=
      (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (pw_add two t (two*t))
    exact (congrMul (.eqRefl _) e).eqTrans (mul_assoc _ _ _).eqSymm
  have qbig : Γ ⊢[PRAAx] le q (unit q*unit t) :=
    le_trans (le_trans (le_succ_self q) (RationalClosure.succ_le_two_pow q))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (unit q) (unit_positive t)))
  have t4 : Γ ⊢[PRAAx] le (num 4) (unit t) :=
    le_congr (pw_numeral 2 2) (.eqRefl _) (GaussianExponentialReference.unit_monotone ht)
  have three : Γ ⊢[PRAAx] le (num 3) (unit q*unit t) :=
    le_trans (le_succ_self (num 3)) (le_trans t4
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit t) (unit_positive q))))
  exact .andI (le_congr (.eqRefl _) eq.eqSymm (mul_le_mul_right M qbig))
    (le_congr (.eqRefl _) eq.eqSymm (mul_le_mul_right M three))

/-- A cap for the literal later strided name on the original positive raw
arguments. The initial cutoff still starts at term one. -/
theorem strided_cap_of_phase_bound (q ordinal a b tpos tneg den R Rclock V s : PTm n)
    (hRaw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den Rclock (num 16))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hs : Γ ⊢[PRAAx] le (num 26) s) (hV : Γ ⊢[PRAAx] le one V)
    (hVs : Γ ⊢[PRAAx] le V (s+Rclock)) (hStart : Γ ⊢[PRAAx] le R (q*V)) :
    Γ ⊢[PRAAx] bounded (ap2 RawCharacterStridedName.nameF s (rawData q ordinal a b tpos tneg den Rclock))
      (two+num 32*(two*q*(num 3*R+num 5))+(q*V)*num 4) one := by
  let I := RawCharacterStridedName.stage s q Rclock (num 16)
  let t := num 16*I
  let M := dyadic t
  let p := cutoffClock q t
  let K := RawCharacterWeightPrecision.weightClock q t
  have hI : Γ ⊢[PRAAx] le I t := le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right I (Common.one_le_succ (num 15)))
  have hS : Γ ⊢[PRAAx] le s I := le_add_right _ _
  have h26 := le_trans hs (le_trans hS hI)
  have h2 : Γ ⊢[PRAAx] le two t :=
    le_trans (le_of_eq_add (d := num 24) (by ipra_ring)) h26
  have hVt : Γ ⊢[PRAAx] le V t := le_trans hVs
    (le_trans (le_congr (.eqRefl _) (by unfold I RawCharacterStridedName.stage RawCharacterStridedName.reserve; ipra_ring)
      (le_add_right (s+Rclock) (GaussianRootSchedule.binaryLength
        (RawCharacterWeightPrecision.stridedWeightCost q Rclock (num 16))))) hI)
  have htM : Γ ⊢[PRAAx] le t M := le_congr (.eqRefl _) (one_mul M)
    (RawCharacterCofinalTail.cutoff_cofinal one t (le_refl one))
  have hV' := le_trans hVt htM
  have hp : Γ ⊢[PRAAx] le (num 26) p := by
    have grow : Γ ⊢[PRAAx] le t p := by
      dsimp only [p,cutoffClock]
      ipra_le sl (zero_le q) + 2*sl (zero_le t)
    exact le_trans h26 grow
  have clocks := raw_clock_room q t h2
  have hab : Γ ⊢[PRAAx] le b (num 32*a) :=
    le_congr (.eqRefl _) (by ipra_ring) hRaw.andE₂.andE₂.andE₂.andE₁
  have cap := raw_finite_cap M V q ordinal p K p a b tpos tneg den R (num 32) hRaw.andE₁
    hRaw.andE₂.andE₁ hp hV hV' hRaw.andE₂.andE₂.andE₁ hab hRaw.andE₂.andE₂.andE₂.andE₂.andE₁
    (Common.one_le_succ (num 31)) hPhase hStart clocks.andE₁ clocks.andE₂
  exact bound_congr (RawCharacterStridedName.sample_at s q ordinal a b tpos tneg den Rclock (num 16)).eqSymm
    (.eqRefl _) (.eqRefl _) cap

theorem strided_cap (q ordinal a b tpos tneg den R V s : PTm n)
    (hRaw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R (num 16))
    (hs : Γ ⊢[PRAAx] le (num 26) s) (hV : Γ ⊢[PRAAx] le one V)
    (hVs : Γ ⊢[PRAAx] le V (s+R)) (hStart : Γ ⊢[PRAAx] le R (q*V)) :
    Γ ⊢[PRAAx] bounded (ap2 RawCharacterStridedName.nameF s (rawData q ordinal a b tpos tneg den R))
      (two+num 32*(two*q*(num 3*R+num 5))+(q*V)*num 4) one :=
  strided_cap_of_phase_bound q ordinal a b tpos tneg den R R V s hRaw hRaw.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    hs hV hVs hStart

private def chartBudget (q J : PTm n) : PTm n := num 200*q*(J+num 8)*(J+num 8)
private def scorerBudget (q J : PTm n) : PTm n := monus (chartBudget q J) one

ipra_subst chartBudget [PTm.subst_num]
ipra_subst scorerBudget [one,PTm.subst_succ,PTm.subst_zero]

/-- The scheduled source value has the required circle reserve on an
arbitrary unit chart query. The underlying raw sample is the actual name. -/
theorem bin_scorer_cap_at (q ordinal J j k w : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (GaussianRationalHorner.evaluate (sourceTable q ordinal J k) (binAtPoint J j w top))
      (scorerBudget q j) one := by
  let V := j+num 8
  let R := j+num 5
  let Rclock := J+num 5
  let a := queryRe w
  let b := queryDen w
  let p := queryPos j w top
  let t := queryNeg j w top
  let s : PTm n := num 26
  let prec : PTm n := two
  let B := num 200*q*V
  have geom := bin_query_guards J j w top hw
  have hD := geom.andE₁
  have hLeft : Γ ⊢[PRAAx] le b ((two*num 16)*a) :=
    le_congr (.eqRefl _) (by ipra_ring) geom.andE₂.andE₁
  have e := geom.andE₂.andE₂.andE₁
  have phase := phase_bound_from_coordinate a b p t R hD geom.andE₂.andE₂.andE₂.andE₁
  have hRclock : Γ ⊢[PRAAx] le R Rclock := add_le_add_right (num 5) hj
  have hRaw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b p t b Rclock (num 16) :=
    .andI hq (.andI ho (.andI hD (.andI hLeft (.andI hD
      (.andI (bounded_radius_mono_one hRclock phase) (Common.one_le_succ (num 15)))))))
  have hInner := bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (bin_query_inside J j w top hj hw)
  have hClock : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock prec) (succ k) := by
    have arithmetic : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock prec) (num 550) :=
      le_of_eq_add (d := num 5) (by unfold RetainedTaylorEvaluationName.clock prec; ipra_ring)
    exact le_trans (le_trans arithmetic hk) (le_succ_self k)
  have h8 : Γ ⊢[PRAAx] le (num 8) V := le_add_left _ _
  have hV : Γ ⊢[PRAAx] le one V := le_trans (Common.one_le_succ (num 7)) h8
  have hVs : Γ ⊢[PRAAx] le V (s+R) :=
    le_of_eq_add (d := num 23) (by dsimp only [V,s,R]; ipra_ring)
  have hStart : Γ ⊢[PRAAx] le R (q*V) :=
    le_trans (le_of_eq_add (d := num 3) (by dsimp only [V,R]; ipra_ring))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right V hq))
  have raw := strided_cap_of_phase_bound q ordinal a b p t b R Rclock V s hRaw phase (le_refl s) hV
    (le_trans hVs (add_le_add_left s hRclock)) hStart
  have pay : Γ ⊢[PRAAx] le (two+num 32*(two*q*(num 3*R+num 5))+(q*V)*num 4) B := by
    let scalar := fun u => Groth.ι (IPRA.Q.mk Γ u)
    ipra_le 4*scalar q*sl (zero_le j) + 286*sl (zero_le q) + 2*sl hq using
      dsimp only [scalar,B,V,R]
      ipra_simps
      ring
  have hDist := scorer_against_raw_at q ordinal J k (binAtPoint J j w top) prec s a b p t b Rclock
    (.andI hRaw hInner) e
    (le_of_eq_add (d := num 24) (by dsimp only [prec,s]; ipra_ring)) hClock
  have hd : Γ ⊢[PRAAx] le (num 3) (unit prec) :=
    le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3))
  have closeOne := GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (unit_positive prec) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm hd)
    hDist
  have source := norm_from_distance_same (le_refl one) closeOne (bounded_radius_mono_one pay raw)
  have hBig : Γ ⊢[PRAAx] le two B := by
    have h200 := mul_le_mul_left (num 200) (Common.one_le_mul _ _ hq hV)
    exact le_trans (le_of_eq_add (d := num 198) (by ipra_ring))
      (le_congr (Common.mul_one_right _) (by dsimp only [B]; ipra_ring) h200)
  have hV2 : Γ ⊢[PRAAx] le two V :=
    le_trans (le_of_eq_add (d := num 6) (by ipra_ring)) h8
  have large : Γ ⊢[PRAAx] le (one+B+one) (chartBudget q j) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left B hBig))
      (mul_le_mul_left B hV2)
  have paySplit : Γ ⊢[PRAAx] le (one+B) (scorerBudget q j) :=
    le_of_add_le_add_right
      (le_congr (.eqRefl _) ((eq_add_of_le (le_trans (le_add_left one (one+B)) large)).eqTrans (add_comm _ _)) large)
  exact bounded_radius_mono_one paySplit source

theorem scorer_cap_at (q ordinal J k w : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (GaussianRationalHorner.evaluate (sourceTable q ordinal J k) (atPoint J w top))
      (scorerBudget q J) one :=
  bin_scorer_cap_at q ordinal J J k w top (le_refl J) hq ho hk hw

theorem bin_scorer_circle_cap (q ordinal J j k : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] binScorerCircleCap q ordinal J j k (scorerBudget q j) top := by
  refine .allI (.impI ?_)
  let s (v : PTm n) := Syn.shift v
  let w : PTm (n+1) := var 0
  let Δ := (canonical w ⋏ qnormSq w ≐ fraction one one) :: Γ.map Fm.shift
  have ho' : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
  have hk' : Δ ⊢[PRAAx] le (num 550) (s k) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hk.shift.wk
  have hUnit := unit_bounded w (Prf.hyp0 : Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one).andE₂
  simpa only [Δ,w,s,Syn.shift,subst_sourceTable,subst_scorerBudget] using
    bin_scorer_cap_at (s q) (s ordinal) (s J) (s j) (s k) w top (Order.shift_le hj).wk
      (Order.shift_one_le hq).wk ho' hk' hUnit

theorem scorer_circle_cap (q ordinal J k : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] scorerCircleCap q ordinal J k (scorerBudget q J) top :=
  bin_scorer_circle_cap q ordinal J J k top (le_refl J) hq ho hk

/-- The returned nonprincipal split has the prescribed original cap on
either signed disk, with its chart and split clocks unchanged. -/
theorem actual_bin_circle_cap (q ordinal J j k : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] unitCircleCap (nonprincipalBinChart (sndT A) q (fstT A) J j k top)
      (num 200*q*(j+num 8)*(j+num 8)) := by
  intro A
  let P := nonprincipalBinChart (sndT A) q (fstT A) J j k top
  let T := one+scorerBudget q j
  let M := chartBudget q j
  have hV : Γ ⊢[PRAAx] le one (j+num 8) :=
    le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  have hM : Γ ⊢[PRAAx] le one M :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 199)) hq) hV) hV
  have e : Γ ⊢[PRAAx] T ≐ M := (eq_add_of_le hM).eqSymm
  have bound := bin_split_circle_cap q ordinal J j k (scorerBudget q j) top hj hq ho hk
    (bin_scorer_circle_cap q ordinal J j k top hj hq ho hk)
  let target : Fm PTm 2 := unitCircleCap (var 0) (var 1)
  have trans : Γ ⊢[PRAAx] target.subst ![P,M] := by
    refine Prf.eqSubst target ![P,T] ![P,M] ?_ ?_
    · intro i
      fin_cases i
      · exact .eqRefl _
      · exact e
    · simpa only [target,subst_unitCircleCap,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using bound
  simpa only [target,P,M,chartBudget,subst_unitCircleCap,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using trans

theorem actual_circle_cap (q ordinal J k : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] unitCircleCap (nonprincipalChart (sndT A) q (fstT A) J k top)
      (num 200*q*(J+num 8)*(J+num 8)) :=
  actual_bin_circle_cap q ordinal J J k top (le_refl J) hq ho hk

/-- The original norm conditions on any local signed bin, with the
returned nonprincipal split still taken at the full report height. -/
theorem actual_bin_norm_bounds (q ordinal J j k : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] normBounds q j (nonprincipalBinChart (sndT A) q (fstT A) J j k top) :=
  .andI (actual_bin_circle_cap q ordinal J j k top hj hq ho hk)
    (bin_center_lower q ordinal J j k top hj hq ho hk)

/-- The original radius and height search succeeds for every generated
nonprincipal factor at the retained precision. -/
theorem actual_nonprincipal_mark (q ordinal J k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    let R := roots (sndT A) q (fstT A) J k
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b :=
  prescribed_nonprincipal_mark q ordinal J k hq ho hk
    (actual_circle_cap q ordinal J k true hq ho hk) (actual_circle_cap q ordinal J k false hq ho hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalCircleCap
