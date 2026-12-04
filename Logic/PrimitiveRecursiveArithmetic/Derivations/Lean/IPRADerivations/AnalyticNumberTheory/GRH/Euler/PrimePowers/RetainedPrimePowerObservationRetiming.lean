import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerLine
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightPrecision

/-! Refining the actual prime-power coefficient observations in iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerObservationRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (lpf_congr)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den)
open GaussianEuclideanDistanceName (point_cn_at)
open GaussianGammaFiniteApproximantName (logF log_regular log_sample_at)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (valueTable)
open CharacterMeanZeroTable (rowBody row_body_at)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open ChangedLevelCharacterSamples (sample table_sample_at)
open ComplexPhase (logSample)
open RetainedCharacterTablePrecision (retained_table_distance)
open RetainedPrimePowerCoefficients (base base_prime base_divides coefficient indicator)
open GaussianRationalRiemannRefinement (term_distance_at)
open GaussianNameArithmetic (product_distance)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Retiming the original harmonic-log mesh at a fixed positive argument. -/
theorem log_later (N l l' : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] le l l') :
    Γ ⊢[PRAAx] distanceBounded (logSample l' N) (logSample l N) two (unit l) := by
  have hl₀ := unit_positive (Γ := Γ) l
  have later := unit_positive (Γ := Γ) l'
  have near := point_cn_at logF N l' l (log_regular N hN)
  have exactNear := distance_congr (log_sample_at l' N) (log_sample_at l N) (.eqRefl _) (.eqRefl _) near
  have hmono := GaussianExponentialReference.unit_monotone hl
  have pay : Γ ⊢[PRAAx] le ((unit l'+unit l)*unit l) (two*(unit l'*unit l)) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_right (unit l) (add_le_add_left (unit l') hmono))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ later hl₀) hl₀ pay exactNear

/-- The live row of the actual generated exponent packet, at the same
integer argument and two ordered character precisions. -/
theorem character_later (q ordinal c c' N v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor v) c) (hcc : Γ ⊢[PRAAx] le c c') :
    Γ ⊢[PRAAx] distanceBounded (sample q ordinal c' N) (sample q ordinal c N) productBudget (unit v) := by
  let O := entry (block q) ordinal
  let F := valueTable (sndT O) q (fstT O) c'
  let G := valueTable (sndT O) q (fstT O) c
  let j := rem N q
  have qpos := Common.pos_of_one_le hq
  have hj := LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative.rem_lt' qpos N
  have rows := retained_table_distance q ordinal c c' v qpos hi hc hcc
  have near := term_distance_at rowBody rowBody q F G productBudget (unit v) j rows hj
  rw [row_body_at,row_body_at] at near
  exact distance_congr (table_sample_at q ordinal c' N qpos) (table_sample_at q ordinal c N qpos)
    (.eqRefl _) (.eqRefl _) near

private theorem base_bound (N B : PTm n)
    (hB : Γ ⊢[PRAAx] le two (unit B)) (hN : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] le (base N) (unit B) := by
  refine .orE (le_total N two) ?_ ?_
  · let Δ := le N two :: Γ
    have nSmall : Δ ⊢[PRAAx] le N two := Prf.hyp0
    have e : Δ ⊢[PRAAx] base N ≐ base zero :=
      lpf_congr (congrSucc (congrSucc (nSmall.eqTrans (zero_monus two).eqSymm)))
    have cap : Δ ⊢[PRAAx] le (base zero) two :=
      le_congr (lpf_congr (congrSucc (congrSucc (zero_monus two))).eqSymm) (.eqRefl _)
        (LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf_dvd (Γ := Δ) zero).andE₂
    exact le_congr e.eqSymm (.eqRefl _) (le_trans cap hB.wk)
  · exact le_trans (base_divides N Prf.hyp0).andE₂ hN.wk

private theorem indicator_bound (N : PTm n) : Γ ⊢[PRAAx] le (indicator N) one := by
  have cases : Γ ⊢[PRAAx] (indicator N ≐ zero) ⋎ (indicator N ≐ one) := by
    unfold indicator
    apply bit_cases
  exact cases.orE
    (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _))
    (le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl _))

/-- The two literal samplers in a prime-power coefficient can be
refined together, with the same prime base, exponent test, and packet. -/
theorem coefficient_later (q ordinal c c' l l' N B v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c)
    (hcv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) c) (hcc : Γ ⊢[PRAAx] le c c')
    (hlv : Γ ⊢[PRAAx] le v l) (hll : Γ ⊢[PRAAx] le l l')
    (hB : Γ ⊢[PRAAx] le two (unit B)) (hN : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (coefficient q ordinal c' l' N)
      (coefficient q ordinal c l N) (productBudget*B+num 4) (unit v) := by
  let b := base N
  have hb : Γ ⊢[PRAAx] le one b := le_trans Common.one_le_two (base_prime N).andE₁
  have u := unit_positive (Γ := Γ) v
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have charBound : Γ ⊢[PRAAx] bounded (sample q ordinal c N) two one :=
    bounded_radius_mono _ _ _ _ _ h64 (le_refl one)
      (le_of_eq_add (d := num 63) (by ipra_ring))
      (LocalEulerScheduledUnit.sample_unit_reserve q ordinal c N (Common.pos_of_one_le hq) hi hc)
  have logBound := NonprincipalHarmonicLogDyadicBound.log_sample_bounded l' b B hb (base_bound N B hB hN)
  have logNear := distance_radius_mono_den u (GaussianExponentialReference.unit_monotone hlv)
    (log_later b l l' hb hll)
  have weighted := product_distance _ _ _ _ _ _ _ _ _ u
    (character_later q ordinal c c' N v hq hi hcv hcc) logNear logBound charBound
  have mask := bounded_radius_mono_one (Γ := Γ) (indicator_bound N) (CharacterPiRadius.natural_point_bounded (indicator N))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ u mask weighted)

open RetainedPrimePowerEulerLine (source subst_source term data subst_data body body_at prefixSample)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open ComplexQuarticVariation (weightedPhase)
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianCoefficientNameBounds (subst_unit)

def retimes (v c c' l l' K K' p p' : PTm n) : Fm PTm n :=
  (le (phasePrecisionFloor v) c ⋏ le c c') ⋏ (le v l ⋏ le l l') ⋏
    (le v K ⋏ le K K') ⋏ (le v p ⋏ le p p')

ipra_subst retimes [CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]

def rowCost (B : PTm n) : PTm n :=
  (productBudget*B+num 4)*num 3+(two*binaryLength (unit B))*num 4

ipra_subst rowCost [productBudget,pw,subst_ap2,subst_binaryLength,subst_unit,
  two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- At a fixed index the precise prime-power observation can be
retimed in all four samplers together. -/
theorem row_later (q ordinal c c' l l' K K' p p' tpos tneg D i B v : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p D)
    (hr : Γ ⊢[PRAAx] retimes v c c' l l' K K' p p')
    (hB : Γ ⊢[PRAAx] le two (unit B)) (hN : Γ ⊢[PRAAx] le (succ i) (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (term q ordinal c' l' K' p' tpos tneg D (succ i))
      (term q ordinal c l K p tpos tneg D (succ i)) (rowCost B) (unit v) := by
  let N := succ i
  let L := binaryLength (unit B)
  have hq := hs.andE₁
  have ho := hs.andE₂.andE₁
  have hc := hs.andE₂.andE₂.andE₁
  have hD := hs.andE₂.andE₂.andE₂.andE₂
  have hv := unit_positive (Γ := Γ) v
  have hN₁ : Γ ⊢[PRAAx] le one N := Common.one_le_succ i
  have co := coefficient_later q ordinal c c' l l' N B v hq ho hc
    hr.andE₁.andE₁ hr.andE₁.andE₂ hr.andE₂.andE₁.andE₁ hr.andE₂.andE₁.andE₂ hB hN
  have weight := RawCharacterWeightPrecision.weighted_phase_later K K' p' two one tpos tneg D N
    (le_refl one) hr.andE₂.andE₂.andE₁.andE₂ (.andI hN₁ hD)
  have phase := RawCharacterPrecision.weighted_phase_later K p p' two one tpos tneg D N hN₁
    hr.andE₂.andE₂.andE₂.andE₂
  have combined := distance_triangle_same _ _ _ _ _ _ hv
    (distance_radius_mono_den hv (GaussianExponentialReference.unit_monotone hr.andE₂.andE₂.andE₁.andE₁) weight)
    (distance_radius_mono_den hv (GaussianExponentialReference.unit_monotone hr.andE₂.andE₂.andE₂.andE₁) phase)
  have coefficientSize : Γ ⊢[PRAAx] bounded (coefficient q ordinal c l N) (two*L) one := by
    have pay : Γ ⊢[PRAAx] le (num 65*L*one) (two*L*num 64) :=
      le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right L
        (le_of_eq_add (d := num 63) (by ipra_ring) : Γ ⊢[PRAAx] le (num 65) (two*num 64)))
    exact bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 63)) (le_refl one) pay
      (RetainedPrimePowerCoefficients.coefficient_bound q ordinal c l N (unit B) hq ho hc hN)
  have phaseSize := CorrectedCharacterScheduledTail.weight_bounded_three K' p' two one tpos tneg D i hD
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [rowCost,L]; ipra_ring) (.eqRefl _)
    (product_distance _ _ _ _ _ _ _ _ _ hv co combined phaseSize coefficientSize)

/-- The exact finite Euler sum at an unchanged cutoff has a primitive
recursive retiming budget, uniform in the signed ordinate. -/
theorem same_cutoff (M q ordinal c c' l l' K K' p p' tpos tneg D B v : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p D)
    (hr : Γ ⊢[PRAAx] retimes v c c' l l' K K' p p')
    (hB : Γ ⊢[PRAAx] le two (unit B)) (hM : Γ ⊢[PRAAx] le M (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (prefixSample M q ordinal c' l' K' p' tpos tneg D)
      (prefixSample M q ordinal c l K p tpos tneg D) (M*rowCost B) (unit v) := by
  let x := data q ordinal c' l' K' p' tpos tneg D
  let y := data q ordinal c l K p tpos tneg D
  apply sum_distance body body M x y (rowCost B) (unit v) (unit_positive v)
  refine .allI (.impI ?_)
  simp only [x,y,Syn.shift,subst_data,subst_rowCost,subst_unit]
  let sh (X : PTm n) := Syn.shift X
  let Δ := Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let Δ' := lt i (sh M) :: Δ
  have src : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh c) (sh p) (sh D) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using hs.shift
  have timing : Δ ⊢[PRAAx] retimes (sh v) (sh c) (sh c') (sh l) (sh l') (sh K) (sh K') (sh p) (sh p') := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_retimes] using hr.shift
  have b : Δ ⊢[PRAAx] le two (unit (sh B)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit,two,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hB.shift
  have m : Δ ⊢[PRAAx] le (sh M) (unit (sh B)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hM.shift
  have live : Δ' ⊢[PRAAx] lt i (sh M) := Prf.hyp0
  have near := row_later (sh q) (sh ordinal) (sh c) (sh c') (sh l) (sh l') (sh K) (sh K')
    (sh p) (sh p') (sh tpos) (sh tneg) (sh D) i (sh B) (sh v) src.wk timing.wk b.wk
    (le_trans live m.wk)
  exact distance_congr (body_at _ _ _ _ _ _ _ _ _ i).eqSymm
    (body_at _ _ _ _ _ _ _ _ _ i).eqSymm (.eqRefl _) (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerObservationRetiming
