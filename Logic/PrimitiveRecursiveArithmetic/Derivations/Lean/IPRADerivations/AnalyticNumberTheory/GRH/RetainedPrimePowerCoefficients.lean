import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPrimeAverageUnsmoothing
import IPRADerivations.AnalyticNumberTheory.GRH.LocalEulerScheduledUnit
import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.AnalyticNumberTheory.PrimePowerMangoldt

/-! The original finite character and logarithm observations on the prime-power rows. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerCoefficients

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (lpf μz lpf_dvd lpf_prime prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val lpf_congr val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrVal)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (p_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (val_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (prime_dvd_pw)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bit_cases bounded_reflection bit_zero_iff)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open GaussianRationalHorner (qmul qzero qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open StandardGaussianFiniteFolds (naturalPoint)
open ComplexPhase (logSample)
open ChangedLevelCharacterSamples (sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The least prime factor, with the search input padded to two at
the two zero-coefficient indices. -/
def base (N : PTm n) : PTm n := lpf (succ (succ (monus N two)))

def exponent (N : PTm n) : PTm n := val (base N) N

ipra_subst base [lpf,μz,Search.mu,subst_ap2,LeanProofs.IPRA.PTm.subst_monus]
ipra_subst exponent [val,Search.mu,subst_ap2,subst_pairT,subst_base]

theorem base_prime (N : PTm n) : Γ ⊢[PRAAx] prime (base N) := lpf_prime (monus N two)

private theorem padded_index (N : PTm n) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] succ (succ (monus N two)) ≐ N :=
  ((eq_add_of_le hN).eqTrans (by ipra_ring)).eqSymm

theorem base_divides (N : PTm n) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] dvd (base N) N ⋏ le (base N) N := by
  have eq := padded_index N hN
  have d := lpf_dvd (Γ := Γ) (monus N two)
  exact .andI ((congrAp2 remF eq (.eqRefl _)).eqSymm.eqTrans d.andE₁)
    (le_congr (.eqRefl _) eq d.andE₂)

theorem base_at_power (p j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] base (pw p j) ≐ p := by
  have lePow : Γ ⊢[PRAAx] le p (pw p j) :=
    le_congr (pw_one p) (.eqRefl _) (PowerCleared.pw_le_exp (p_pos hp.andE₁) hj)
  let N := pw p j
  have d := (base_divides N (le_trans hp.andE₁ lePow)).andE₁
  have h := base_prime (Γ := Γ) N
  exact prime_eq_of_dvd hp h.andE₁ (prime_dvd_pw h d)

private def supportSyntax : BFm 3 :=
  .and (.le (var 2) (var 0)) (.eq (var 1) (var 0))

/-- The coefficient is active exactly at a positive prime power. -/
def indicator (N : PTm n) : PTm n :=
  bit supportSyntax ![N,pw (base N) (exponent N),two]

theorem subst_indicator {m : ℕ} (σ : Fin n → PTm m) (N : PTm n) :
    Syn.subst σ (indicator N) = indicator (Syn.subst σ N) := by
  simp only [indicator,bit_subst,subst_vecCons,subst_vecEmpty,pw,subst_ap2,subst_base,subst_exponent,
    two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem indicator_iff (N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (indicator N ≐ one)
      (le two N ⋏ (pw (base N) (exponent N) ≐ N)) := by
  simpa only [indicator,supportSyntax,formula,BFm.le,le,Fm.subst_and,Fm.subst_eq,
    LeanProofs.IPRA.PTm.subst_monus,ConciseIPRA.PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    using bounded_reflection (Γ := Γ) supportSyntax ![N,pw (base N) (exponent N),two]

theorem indicator_support (N : PTm n) (h : Γ ⊢[PRAAx] indicator N ≐ one) :
    Γ ⊢[PRAAx] prime (base N) ⋏ le one (exponent N) ⋏ (pw (base N) (exponent N) ≐ N) := by
  have valid := (indicator_iff N).iffMp h
  have primeBase := base_prime (Γ := Γ) N
  have v := val_eq_succ_pred_of_dvd primeBase.andE₁ (p_pos valid.andE₁)
    (base_divides N valid.andE₁).andE₁
  exact .andI primeBase (.andI (Common.one_le_of_pos v) valid.andE₂)

theorem indicator_at_power (p j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] indicator (pw p j) ≐ one := by
  let N := pw p j
  have b := base_at_power p j hp hj
  have e : Γ ⊢[PRAAx] exponent N ≐ j :=
    (congrVal b (.eqRefl N)).eqTrans (val_pw j hp.andE₁)
  have atLeastTwo : Γ ⊢[PRAAx] le two N := le_trans hp.andE₁
    (le_congr (pw_one p) (.eqRefl _) (PowerCleared.pw_le_exp (p_pos hp.andE₁) hj))
  exact (indicator_iff N).iffMpr (.andI atLeastTwo (congrPw b e))

private theorem indicator_cases (N : PTm n) :
    Γ ⊢[PRAAx] (indicator N ≐ zero) ⋎ (indicator N ≐ one) :=
  bit_cases supportSyntax ![N,pw (base N) (exponent N),two]

private theorem indicator_at_small (N : PTm n) (h : Γ ⊢[PRAAx] lt N two) :
    Γ ⊢[PRAAx] indicator N ≐ zero := by
  refine .orE (indicator_cases N) Prf.hyp0 ?_
  exact le_lt_absurd _ ((indicator_iff N).iffMp Prf.hyp0).andE₁ h.wk

/-- The literal coefficient: the original retained character sample at
the power, times the original harmonic logarithm sample at its prime base. -/
def coefficient (q ordinal c p N : PTm n) : PTm n :=
  qmul (naturalPoint (indicator N)) (qmul (sample q ordinal c N) (logSample p (base N)))

ipra_subst coefficient [NonprincipalExponentCoefficient.subst_naturalPoint,subst_indicator,
  ChangedLevelCharacterSamples.subst_sample,ComplexPhase.subst_logSample,subst_base]

theorem coefficient_canonical (q ordinal c p N : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical (coefficient q ordinal c p N) := qmul_canonical _ _

theorem coefficient_inactive (q ordinal c p N : PTm n) (h : Γ ⊢[PRAAx] indicator N ≐ zero) :
    Γ ⊢[PRAAx] coefficient q ordinal c p N ≐ qzero := by
  have mask : Γ ⊢[PRAAx] naturalPoint (indicator N) ≐ naturalPoint zero := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [h]
      using [NonprincipalExponentCoefficient.subst_naturalPoint]
  exact (qmul_congr (mask) (.eqRefl _)).eqTrans
    (qmul_zero_left _)

theorem coefficient_at_zero (q ordinal c p : PTm n) :
    Γ ⊢[PRAAx] coefficient q ordinal c p zero ≐ qzero :=
  coefficient_inactive q ordinal c p zero (indicator_at_small zero (le_succ_self one))

theorem coefficient_at_one (q ordinal c p : PTm n) :
    Γ ⊢[PRAAx] coefficient q ordinal c p one ≐ qzero :=
  coefficient_inactive q ordinal c p one (indicator_at_small one (le_refl two))

theorem coefficient_at_power (q ordinal c p b j : PTm n) (hb : Γ ⊢[PRAAx] prime b)
    (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] coefficient q ordinal c p (pw b j) ≐
      qmul (sample q ordinal c (pw b j)) (logSample p b) := by
  let N := pw b j
  have mask : Γ ⊢[PRAAx] naturalPoint (indicator N) ≐ naturalPoint one := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [indicator_at_power b j hb hj]
      using [NonprincipalExponentCoefficient.subst_naturalPoint]
  have log : Γ ⊢[PRAAx] logSample p (base N) ≐ logSample p b := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [.eqRefl _,base_at_power b j hb hj]
      using [ComplexPhase.subst_logSample]
  exact (qmul_congr mask (qmul_congr (.eqRefl _) log)).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ (qmul_canonical _ _)))

/-- The original unit reserve and dyadic logarithm bound combine on
every actual coefficient index up to `Y`. -/
theorem coefficient_bound (q ordinal c p N Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hY : Γ ⊢[PRAAx] le N Y) :
    Γ ⊢[PRAAx] bounded (coefficient q ordinal c p N) (num 65*binaryLength Y) (num 64) := by
  let B := num 65*binaryLength Y
  let D : PTm n := num 64
  have hD : Γ ⊢[PRAAx] le one D := le_of_eq_add (d := num 63) (by dsimp only [D]; ipra_ring)
  refine .orE (indicator_cases N) ?_ ?_
  · have z := coefficient_inactive (Γ := (indicator N ≐ zero) :: Γ) q ordinal c p N Prf.hyp0
    exact bound_congr z.eqSymm (.eqRefl B) (.eqRefl D)
      ((GaussianReconstructionRoots.distance_zero_iff _ _ _ hD.wk).iffMp
        (GaussianRationalDistanceOrder.distance_radius_mono_same hD.wk (zero_le B)
          (GaussianRationalPowerDifference.distance_refl_zero qzero D hD.wk)))
  · have hN := ((indicator_iff (Γ := (indicator N ≐ one) :: Γ) N).iffMp Prf.hyp0).andE₁
    have bp := base_prime (Γ := (indicator N ≐ one) :: Γ) N
    have live := (base_divides N hN).andE₂
    have hlog := NonprincipalHarmonicLogDyadicBound.log_sample_bounded p (base N) (binaryLength Y)
      (le_trans Common.one_le_two bp.andE₁)
      (le_trans live (le_trans hY.wk (binary_length_correct Y).andE₁))
    have hchar := LocalEulerScheduledUnit.sample_unit_reserve (Γ := (indicator N ≐ one) :: Γ) q ordinal c N
      (Common.pos_of_one_le hq.wk) ho.wk hc.wk
    have product := bound_congr (.eqRefl _) (.eqRefl B) (Common.mul_one_right D)
      (bounded_product _ _ _ _ _ _ hD.wk (le_refl one) hchar hlog)
    have active : (indicator N ≐ one) :: Γ ⊢[PRAAx] indicator N ≐ one := Prf.hyp0
    have mask := GaussianCoefficientNameBounds.bounded_radius_mono_one
      (le_congr active.eqSymm (.eqRefl one) (le_refl one))
      (CharacterPiRadius.natural_point_bounded (indicator N))
    exact bound_congr (.eqRefl _) (one_mul B) (.eqRefl D)
      (bounded_product_one_left hD.wk mask product)

/-- Data shared by the prime-power coefficient sum at both cutoffs. -/
def coefficientData (q ordinal c p : PTm n) : PTm n :=
  pairT q (pairT ordinal (pairT c p))

def coefficientBody : PTm 2 :=
  let q := fstT (var 1)
  let rest := sndT (var 1)
  let ordinal := fstT rest
  let clocks := sndT rest
  coefficient q ordinal (fstT clocks) (sndT clocks) (var 0)

ipra_subst coefficientData [subst_pairT]

theorem coefficient_body_at (q ordinal c p N : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficientBody N (coefficientData q ordinal c p) ≐ coefficient q ordinal c p N := by
  let x := coefficientData q ordinal c p
  have e : Γ ⊢[PRAAx] fstT x ≐ q := fst_pair _ _
  have f : Γ ⊢[PRAAx] sndT x ≐ pairT ordinal (pairT c p) := snd_pair _ _
  have g : Γ ⊢[PRAAx] sndT (sndT x) ≐ pairT c p := (congrSnd f).eqTrans (snd_pair _ _)
  simp only [inst2,coefficientBody,subst_coefficient,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [e,(congrFst f).eqTrans (fst_pair _ _),
      (congrFst g).eqTrans (fst_pair _ _),(congrSnd g).eqTrans (snd_pair _ _),.eqRefl _]

open RetainedPrimeAverageUnsmoothing (windowData windowBody cutoff rampBody literal_average_distance)
open GaussianUniformFiniteSumBound (summandsBounded)
open GaussianRationalFiniteSum (sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open GaussianRationalSyntheticDivision (canonicalCoefficients)

theorem coefficient_table_canonical (q ordinal c p N : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (sequence coefficientBody N (coefficientData q ordinal c p)) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_sequence,subst_coefficientData]
  let sh (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let x := coefficientData (sh q) (sh ordinal) (sh c) (sh p)
  let Δ := lt j (LeanProofs.IPRA.Foundations.SequenceComposition.length
    (sequence coefficientBody (sh N) x)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt j (sh N) :=
    lt_congr (.eqRefl _) (sequence_length coefficientBody (sh N) x) Prf.hyp0
  have row := (sequence_decode coefficientBody (x := x) live).eqTrans (coefficient_body_at _ _ _ _ _)
  exact GaussianRationalHorner.canonical_congr row (coefficient_canonical _ _ _ _ _)

theorem window_coefficients_bounded (q ordinal c p y h : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) :
    Γ ⊢[PRAAx] summandsBounded (windowBody coefficientBody) h
      (windowData y h (coefficientData q ordinal c p)) (num 65*binaryLength (y+h)) (num 64) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,RetainedPrimeAverageUnsmoothing.subst_windowData,subst_coefficientData,
    LeanProofs.IPRA.PTm.subst_mul,LeanProofs.IPRA.PTm.subst_add,LeanProofs.IPRA.PTm.subst_num,
    GaussianRootSchedule.subst_binaryLength]
  let sh (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh h) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt j (sh h) := Prf.hyp0
  have hj : Δ ⊢[PRAAx] le (sh y+succ j) (sh y+sh h) := add_le_add_left (sh y) live
  have qpos : Γ.map Fm.shift ⊢[PRAAx] le one (sh q) := Order.shift_one_le hq
  have ord : Γ.map Fm.shift ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_lt,GeneratedExponentTables.subst_count] using ho.shift
  have clock : Γ.map Fm.shift ⊢[PRAAx] le (num 552) (sh c) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_le,LeanProofs.IPRA.PTm.subst_num] using hc.shift
  have row := (RetainedPrimeAverageUnsmoothing.window_at (Γ := Δ) coefficientBody (sh y) (sh h)
      (coefficientData (sh q) (sh ordinal) (sh c) (sh p)) j).eqTrans (coefficient_body_at _ _ _ _ _)
  exact bound_congr row.eqSymm (.eqRefl _) (.eqRefl _)
    (coefficient_bound _ _ _ _ _ _ qpos.wk ord.wk clock.wk hj)

/-- The original retained prime-power coefficients pay the finite
one-sided unsmoothing cost at their actual sampling clocks. -/
theorem prime_average_distance (q ordinal c p y h : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hh : Γ ⊢[PRAAx] le one h) :
    let x := coefficientData q ordinal c p
    Γ ⊢[PRAAx] distanceBounded
      (sum (rampBody coefficientBody) (succ (y+h)) (windowData y h x))
      (cutoff coefficientBody y x) (h*(num 65*binaryLength (y+h))) (num 64) := by
  let x := coefficientData q ordinal c p
  have hD : Γ ⊢[PRAAx] le one (num 64) := le_of_eq_add (d := num 63) (by ipra_ring)
  exact literal_average_distance coefficientBody y h x _ _ hh hD
    (coefficient_table_canonical q ordinal c p (succ y)) (window_coefficients_bounded q ordinal c p y h hq ho hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerCoefficients
