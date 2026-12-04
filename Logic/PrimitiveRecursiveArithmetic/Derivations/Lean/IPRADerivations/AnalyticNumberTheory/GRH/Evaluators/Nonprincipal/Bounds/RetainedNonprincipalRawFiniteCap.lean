import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimePrefix

/-! # Initial segment and endpoint correction for the original nonprincipal sum -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalRawFiniteCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelPrimePrefix (prefixData subst_prefixData source_row)
open CorrectedCharacterScheduledTail (rawFiniteValue correctionDenominator correction_denominator_positive
  literal_corrected_raw_prefix_distance weight_bounded_three)
open CorrectedCharacterWeightedTail (body finiteValue)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_symmetric distance_triangle_same norm_from_distance_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GeneratedExponentTables (block count subst_count)
open RetainedCharacterDyadicCycle (cyclePrecision cycleSamplePrecision)
open RetainedNonprincipalDyadicBound (corrected_tail_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original weighted raw terms each have norm at most four when the
literal character sampling clock meets the unit reserve. -/
theorem raw_initial_bound (N q ordinal c K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hd : Γ ⊢[PRAAx] le one den) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] bounded (rawFiniteValue N (sndT A) q (fstT A) c K p a b tpos tneg den) (N*num 4) one := by
  intro A
  let x := prefixData q ordinal c K p a b tpos tneg den
  have terms : Γ ⊢[PRAAx] GaussianRationalRiemannRefinement.termsDistance body (qzero : PTm 2) N x x (num 4) one := by
    refine .allI (.impI ?_)
    let s (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (s N) :: Γ.map Fm.shift
    have qo := Common.pos_of_one_le (Γ := Δ) (Order.shift_one_le hq).wk
    have ord : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
    have root : Δ ⊢[PRAAx] le (num 552) (s c) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hc.shift.wk
    have value := LocalEulerScheduledUnit.sample_unit_reserve (s q) (s ordinal) (s c) (succ i) qo ord root
    have weight := weight_bounded_three (Γ := Δ) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) i
      (Order.shift_one_le hd).wk
    have h64 : Δ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
    have point := bounded_product _ _ _ _ _ _ h64 (le_refl one) value weight
    have four := bounded_radius_mono _ _ _ (num 4) one (GaussianRationalHorner.positive_product _ _ h64 (le_refl one))
      (le_refl one) (le_of_eq_add (d := num 61) (by ipra_ring)) point
    have row := source_row (s q) (s ordinal) (s c) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) i qo
    have bound := bound_congr row.eqSymm (.eqRefl _) (.eqRefl _) four
    simpa only [Δ,x,s,i,Syn.shift,subst_prefixData,inst2,GaussianRationalHorner.subst_qzero,one,
      PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using
      (GaussianReconstructionRoots.distance_zero_iff _ _ _ (le_refl one)).iffMpr bound
  have h := GaussianRationalRiemannRefinement.sum_distance body _ N x x (num 4) one (le_refl one) terms
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ (le_refl one)).iffMp
    (distance_congr (.eqRefl _) (GaussianRationalFubini.zero_body_sum N x) (.eqRefl _) (.eqRefl _) h)

/-- Sum the corrected shells, then pay the exact raw correction only
at the two original cutoff endpoints. -/
theorem raw_tail_bound (M V q ordinal u K p a b tpos tneg den R d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u) (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p))
    (hPay : Γ ⊢[PRAAx] le (num 3*M) (unit u)) :
    let A := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    Γ ⊢[PRAAx] distanceBounded
      (rawFiniteValue (q*M) (sndT A) q (fstT A) c K p a b tpos tneg den)
      (rawFiniteValue (q*V) (sndT A) q (fstT A) c K p a b tpos tneg den)
      (two+d*(two*q*(num 3*R+num 5))) one := by
  intro A c
  let corrected (B : PTm n) := finiteValue (q*B) (sndT A) q (fstT A) c K p a b tpos tneg den
  let raw (B : PTm n) := rawFiniteValue (q*B) (sndT A) q (fstT A) c K p a b tpos tneg den
  let cap := d*(two*q*(num 3*R+num 5))
  have endpoint (B : PTm n) (hi : Γ ⊢[PRAAx] le B M) :
      Γ ⊢[PRAAx] distanceBounded (corrected B) (raw B) one one := by
    have h := literal_corrected_raw_prefix_distance (q*B) q ordinal u K p a b tpos tneg den hq ho hd
    have compare := mul_le_mul_left q (le_trans (mul_le_mul_left (num 3) hi) hPay)
    exact distance_radius_mono _ _ _ _ _ _ (correction_denominator_positive q u hq) (le_refl one)
      (le_congr (by ipra_ring) (by unfold correctionDenominator; ipra_ring) compare) h
  have middle : Γ ⊢[PRAAx] distanceBounded (corrected M) (corrected V) cap one :=
    corrected_tail_bound M V q ordinal u K p a b tpos tneg den R d hq ho hu hV hVM hb hab hd hd' hR hRs hp
  have first := distance_triangle_same (raw M) (corrected M) (corrected V) one cap one (le_refl one)
    (distance_symmetric _ _ _ _ (le_refl one) (endpoint M (le_refl M))) middle
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [cap]; ipra_ring) (.eqRefl _)
    (distance_triangle_same (raw M) (corrected V) (raw V) _ one one (le_refl one)
      first (endpoint V hVM))

/-- The absolute cap at a finite aligned raw cutoff, including the exact
sum from 1 through the chosen initial cutoff. -/
theorem raw_finite_cap (M V q ordinal u K p a b tpos tneg den R d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u) (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p))
    (hPay : Γ ⊢[PRAAx] le (num 3*M) (unit u)) :
    let A := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    Γ ⊢[PRAAx] bounded (rawFiniteValue (q*M) (sndT A) q (fstT A) c K p a b tpos tneg den)
      (two+d*(two*q*(num 3*R+num 5))+(q*V)*num 4) one := by
  intro A c
  have hc : Γ ⊢[PRAAx] le (num 552) c := by
    have grow : Γ ⊢[PRAAx] le u (cyclePrecision q u) := le_add_left u _
    exact le_congr (by ipra_ring) (.eqRefl c) (add_le_add_right (num 526) (le_trans hu grow))
  exact norm_from_distance_same (le_refl one)
    (raw_tail_bound M V q ordinal u K p a b tpos tneg den R d hq ho hu hV hVM hb hab hd hd' hR hRs hp hPay)
    (raw_initial_bound (q*V) q ordinal c K p a b tpos tneg den hq ho hc hd)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalRawFiniteCap
