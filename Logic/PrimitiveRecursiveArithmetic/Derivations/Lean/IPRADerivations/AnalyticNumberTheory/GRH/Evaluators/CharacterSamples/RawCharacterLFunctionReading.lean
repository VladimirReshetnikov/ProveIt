import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterStandardReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticContinuedReading

/-! # Standard identification of the growing-weight raw character name -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterLFunctionReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open StandardArithmetic (eval_add eval_mul eval_pw eval_two eval_succ eval_eq holds_le)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticTableReading
  (argument realArgument imaginaryArgument exactPhase observedPhase observedPhase_error roundedWeight
    rounded_weight_bound roundedPrefix exactPrefix term_error phaseLimits_compiled)
open CorrectedCharacterScheduledTail (rawFiniteValue)
open NonprincipalExponentCoefficient (valueTable TableMatches read_valueTable_error)
open GaussianCoefficientNameBounds (unit)
open GeneratedExponentTables (block)
open RawCharacterStandardReading (read_rawFiniteValue read_name_sample)
open Filter
open scoped BigOperators

variable {n : ℕ}

private theorem phase_norm (i tpos tneg den : ℕ) : ‖exactPhase i tpos tneg den‖ = 1 := by
  have h : -Complex.I * (imaginaryArgument tpos tneg den : ℂ) * (Real.log i : ℂ) =
      ((-imaginaryArgument tpos tneg den * Real.log i : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [exactPhase,h,Complex.norm_exp_ofReal_mul_I]

private theorem observed_phase_bound (p i tpos tneg den : ℕ) (hi : 0 < i) (hd : 0 < den) :
    ‖observedPhase p i tpos tneg den‖ ≤ 3 := by
  have h := norm_sub_norm_le (observedPhase p i tpos tneg den) (exactPhase i tpos tneg den)
  rw [phase_norm,norm_sub_rev] at h
  have err := observedPhase_error p hi (Nat.le_refl i) (phaseLimits_compiled i tpos tneg den hd)
  have hu : 1/(2 : ℝ)^p ≤ 1 := by
    apply (div_le_one (by positivity)).2
    exact one_le_pow₀ (by norm_num)
  linarith [h,err,hu]

/-- The standard finite Dirichlet prefix and the actual raw prefix
differ only by the three literal input errors. -/
theorem raw_prefix_error (N C q h c K p a b tpos tneg den : PTm n)
    (e : Fin n → ℕ) [NeZero (termValue q e)]
    (χ : DirichletCharacter ℂ (termValue q e))
    (horder : 0 < termValue h e) (hMatch : TableMatches C q h e χ)
    (hb : 0 < termValue b e) (hd : 0 < termValue den e) :
    ‖exactPrefix (χ ·) (termValue N e)
      (argument (termValue a e) (termValue b e) (termValue tpos e) (termValue tneg e) (termValue den e)) -
      readGaussian (rawFiniteValue N C q h c K p a b tpos tneg den) e‖ ≤
      (termValue N e : ℝ)*(1/(2 : ℝ)^(termValue K e)+1/(2 : ℝ)^(termValue p e)+3/(2 : ℝ)^(termValue c e)) := by
  let q₀ := termValue q e
  let k := termValue K e
  let p₀ := termValue p e
  let c₀ := termValue c e
  let a₀ := termValue a e
  let b₀ := termValue b e
  let x := termValue tpos e
  let y := termValue tneg e
  let d := termValue den e
  let z := argument a₀ b₀ x y d
  let m := termValue N e
  let f : ℕ → ℂ := fun i => readGaussian (entry (valueTable C q h c) (num (i % q₀))) e
  have hq : 0 < q₀ := NeZero.pos (termValue q e)
  rw [read_rawFiniteValue _ _ _ _ _ _ _ _ _ _ _ _ e hq, exactPrefix, roundedPrefix, ← Finset.sum_sub_distrib]
  change ‖∑ j ∈ Finset.range m,
    (LSeries.term (χ ·) z (j+1)-f (j+1)*(roundedWeight k a₀ b₀ (j+1) : ℂ)*observedPhase p₀ (j+1) x y d)‖ ≤
      (m : ℝ)*(1/(2 : ℝ)^k+1/(2 : ℝ)^p₀+3/(2 : ℝ)^c₀)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range m, (1/(2 : ℝ)^k+1/(2 : ℝ)^p₀+3/(2 : ℝ)^c₀) := by
      refine Finset.sum_le_sum fun j hj => ?_
      let i := j+1
      let W : ℂ := roundedWeight k a₀ b₀ i
      let P := observedPhase p₀ i x y d
      let U := χ (i : ℕ)*W*P
      let V := f i*W*P
      have hi : 0 < i := Nat.succ_pos _
      have hphase := observedPhase_error p₀ hi (Nat.succ_le_of_lt (Finset.mem_range.1 hj))
        (phaseLimits_compiled m x y d hd)
      have hU : ‖LSeries.term (χ ·) z i-U‖ ≤ 1/(2 : ℝ)^k+1/(2 : ℝ)^p₀ :=
        term_error (χ ·) k p₀ a₀ b₀ i x y d hb hi (χ.norm_le_one _) hphase
      have hChar := read_valueTable_error C q h c e χ horder hMatch (i % q₀) (Nat.mod_lt i hq)
      change ‖f i-χ (((i % q₀ : ℕ) : ZMod q₀))‖ ≤ (1/2 : ℝ)^c₀ at hChar
      rw [ZMod.natCast_mod, norm_sub_rev, one_div, inv_pow] at hChar
      have hV : ‖U-V‖ ≤ 3/(2 : ℝ)^c₀ := by
        have he : U-V = (χ (i : ℕ)-f i)*W*P := by dsimp only [U,V]; ring
        rw [he, norm_mul, norm_mul]
        have hfirst := (mul_le_of_le_one_right (norm_nonneg (χ (i : ℕ)-f i))
          (rounded_weight_bound k a₀ b₀ i)).trans hChar
        simpa only [div_eq_mul_inv, _root_.mul_comm (3 : ℝ)] using
          (mul_le_mul_of_nonneg_right hfirst (norm_nonneg P)).trans
            (mul_le_mul_of_nonneg_left (observed_phase_bound p₀ i x y d hi hd) (by positivity : 0 ≤ ((2 : ℝ)^c₀)⁻¹))
      change ‖LSeries.term (χ ·) z i-V‖ ≤ _
      rw [← sub_add_sub_cancel (LSeries.term (χ ·) z i) U V]
      exact (norm_add_le _ _).trans (add_le_add hU hV)
    _ = _ := by
      simp [nsmul_eq_mul]
      ring

/-- Identify the actual raw value at any positive aligned cutoff using
the existing ordered half-plane bound of the source. -/
theorem raw_LFunction_error (N C q h c K p a b tpos tneg den : PTm n)
    (e : Fin n → ℕ) [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e))
    (hχ : χ ≠ 1) (horder : 0 < termValue h e) (hMatch : TableMatches C q h e χ)
    (hb : 0 < termValue b e) (hd : 0 < termValue den e)
    (hN : 0 < termValue N e) (hperiod : termValue q e ∣ termValue N e)
    (hσ : 1/2 ≤ realArgument (termValue a e) (termValue b e))
    {B : ℝ} (hB : ‖argument (termValue a e) (termValue b e) (termValue tpos e)
      (termValue tneg e) (termValue den e)‖ ≤ B) :
    ‖χ.LFunction (argument (termValue a e) (termValue b e) (termValue tpos e) (termValue tneg e) (termValue den e)) -
      readGaussian (rawFiniteValue N C q h c K p a b tpos tneg den) e‖ ≤
      2*(termValue q e : ℝ)*B/((termValue N e).sqrt : ℝ) +
        (termValue N e : ℝ)*(1/(2 : ℝ)^(termValue K e)+1/(2 : ℝ)^(termValue p e)+3/(2 : ℝ)^(termValue c e)) := by
  let z := argument (termValue a e) (termValue b e) (termValue tpos e) (termValue tneg e) (termValue den e)
  let S := exactPrefix (χ ·) (termValue N e) z
  have hσ' : 1/2 ≤ z.re := by simpa [z,argument,Complex.mul_re] using hσ
  have htail : ‖χ.LFunction z-S‖ ≤ 2*(termValue q e : ℝ)*B/((termValue N e).sqrt : ℝ) :=
    OrderedDirichletSeries.norm_LFunction_sub_prefix_le_natSqrt (χ : ZMod (termValue q e) → ℂ)
      (χ.sum_eq_zero_of_ne_one hχ) (fun i => χ.norm_le_one i) hσ' hB hN hperiod
  have hround := raw_prefix_error N C q h c K p a b tpos tneg den e χ horder hMatch hb hd
  rw [← sub_add_sub_cancel (χ.LFunction z) S]
  exact (norm_add_le _ _).trans (add_le_add htail hround)

private theorem eval_unit (t : PTm n) (e : Fin n → ℕ) : termValue (unit t) e = 2^termValue t e := by
  rw [unit,eval_pw,eval_two]

set_option maxHeartbeats 300000 in
/-- The actual three clocks at the geometric stage pay the whole finite
prefix error, leaving the ordered tail on the same dyadic scale. -/
theorem cofinal_LFunction_error (t q ordinal a b tpos tneg den : PTm n)
    (e : Fin n → ℕ) [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e))
    (hχ : χ ≠ 1) (horder : 0 < termValue (fstT (entry (block q) ordinal)) e)
    (hMatch : TableMatches (sndT (entry (block q) ordinal)) q (fstT (entry (block q) ordinal)) e χ)
    (hb : 0 < termValue b e) (hd : 0 < termValue den e)
    (hσ : 1/2 ≤ realArgument (termValue a e) (termValue b e))
    {B : ℝ} (hB : ‖argument (termValue a e) (termValue b e) (termValue tpos e)
      (termValue tneg e) (termValue den e)‖ ≤ B) :
    ‖χ.LFunction (argument (termValue a e) (termValue b e) (termValue tpos e) (termValue tneg e) (termValue den e)) -
      readGaussian (RawCharacterWeightPrecision.cofinalWeightSample t q ordinal a b tpos tneg den) e‖ ≤
        (2*(termValue q e : ℝ)*B+5)/(2 : ℝ)^(termValue t e) := by
  let T := entry (block q) ordinal
  let Q := termValue q e
  let u := termValue t e
  let J := ComplexQuarticDyadicTail.dyadic t
  let N := q*J
  let M := termValue N e
  let p := RawCharacterPrecision.cutoffClock q t
  let K := RawCharacterWeightPrecision.weightClock q t
  let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
  have hq : 0 < Q := NeZero.pos (termValue q e)
  have cut : M = Q*(2^u)^2 := by
    simp only [M,N,J,u,Q,eval_mul,ComplexQuarticDyadicTail.dyadic,eval_unit,eval_two]
    rw [Nat.mul_comm 2 (termValue t e), pow_mul]
  have hN : 0 < M := by rw [cut]; positivity
  have hperiod : Q ∣ M := by rw [cut]; exact dvd_mul_right _ _
  have hsqrt : (2 : ℝ)^u ≤ (M.sqrt : ℝ) := by
    have hs : 2^u ≤ M.sqrt := Nat.le_sqrt'.2 <| by
      rw [cut]
      simpa using Nat.mul_le_mul_right ((2^u)^2) hq
    exact_mod_cast hs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have tail : 2*(Q : ℝ)*B/(M.sqrt : ℝ) ≤ 2*Q*B/(2 : ℝ)^u :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt
  have pay : (M : ℝ)*(2 : ℝ)^u ≤ (2 : ℝ)^(termValue p e) := by
    have h := (holds_le _ _ e).1 (naturalTerms_sound (Γ := [])
      (RawCharacterPrecision.cutoff_work q t) e (by simp))
    change termValue (N*unit t) e ≤ termValue (unit p) e at h
    rw [eval_mul,eval_unit,eval_unit] at h
    exact_mod_cast h
  have hK : termValue p e ≤ termValue K e := by
    change termValue p e ≤ termValue (p+t) e
    rw [eval_add]
    exact Nat.le_add_right _ _
  have hc : termValue p e ≤ termValue c e := by
    have pr : ([] : List (Fm PTm n)) ⊢[PRAAx] le p c := by
      unfold c RetainedCharacterDyadicCycle.cycleSamplePrecision CharacterRootPhaseCutoffs.phasePrecisionFloor
        RetainedCharacterDyadicCycle.cyclePrecision
      exact le_trans (le_add_left p _) (le_add_right _ _)
    exact (holds_le p c e).1 (naturalTerms_sound pr e (by simp))
  have hpPay : (M : ℝ)/(2 : ℝ)^(termValue p e) ≤ 1/(2 : ℝ)^u :=
    (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa only [_root_.one_mul] using pay)
  have hKPay : (M : ℝ)/(2 : ℝ)^(termValue K e) ≤ 1/(2 : ℝ)^u :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK)).trans hpPay
  have hcPay : (M : ℝ)/(2 : ℝ)^(termValue c e) ≤ 1/(2 : ℝ)^u :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc)).trans hpPay
  have bound := raw_LFunction_error N (sndT T) q (fstT T) c K p a b tpos tneg den e χ hχ horder hMatch
    hb hd hN hperiod hσ hB
  change ‖χ.LFunction _ - readGaussian (rawFiniteValue N (sndT T) q (fstT T) c K p a b tpos tneg den) e‖ ≤
    (2*(Q : ℝ)*B+5)/(2 : ℝ)^u
  refine bound.trans ?_
  calc
    _ = 2*(Q : ℝ)*B/(M.sqrt : ℝ) +
        ((M : ℝ)/(2 : ℝ)^(termValue K e)+(M : ℝ)/(2 : ℝ)^(termValue p e)+3*((M : ℝ)/(2 : ℝ)^(termValue c e))) := by
      ring
    _ ≤ 2*Q*B/(2 : ℝ)^u + (1/(2 : ℝ)^u+1/(2 : ℝ)^u+3*(1/(2 : ℝ)^u)) :=
      add_le_add tail (add_le_add (add_le_add hKPay hpPay) (mul_le_mul_of_nonneg_left hcPay (by norm_num)))
    _ = _ := by ring

/-- At the actual name's reserved stage this is the standard-model error
of the value returned by the primitive-recursive program. -/
theorem name_LFunction_error (s q ordinal a b tpos tneg den R : PTm n)
    (e : Fin n → ℕ) [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e))
    (hχ : χ ≠ 1) (horder : 0 < termValue (fstT (entry (block q) ordinal)) e)
    (hMatch : TableMatches (sndT (entry (block q) ordinal)) q (fstT (entry (block q) ordinal)) e χ)
    (hb : 0 < termValue b e) (hd : 0 < termValue den e)
    (hσ : 1/2 ≤ realArgument (termValue a e) (termValue b e))
    {B : ℝ} (hB : ‖argument (termValue a e) (termValue b e) (termValue tpos e)
      (termValue tneg e) (termValue den e)‖ ≤ B) :
    ‖χ.LFunction (argument (termValue a e) (termValue b e) (termValue tpos e) (termValue tneg e) (termValue den e)) -
      readGaussian (ap2 RawCharacterGrowingWeightName.nameF s
        (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R)) e‖ ≤
        (2*(termValue q e : ℝ)*B+5)/(2 : ℝ)^(termValue s e+
          termValue (RawCharacterGrowingWeightName.reserve q R) e) := by
  rw [read_name_sample]
  have tail := cofinal_LFunction_error (RawCharacterGrowingWeightName.stage s q R)
    q ordinal a b tpos tneg den e χ hχ horder hMatch hb hd hσ hB
  simpa only [RawCharacterGrowingWeightName.sample, RawCharacterGrowingWeightName.stage, eval_add] using tail

/-- The actual raw Gaussian name converges, in the standard model,
to the source's continued Dirichlet L-function. -/
theorem name_tendsto_LFunction (q ordinal a b tpos tneg den R : PTm n)
    (e : Fin n → ℕ) [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e))
    (hχ : χ ≠ 1) (horder : 0 < termValue (fstT (entry (block q) ordinal)) e)
    (hMatch : TableMatches (sndT (entry (block q) ordinal)) q (fstT (entry (block q) ordinal)) e χ)
    (hb : 0 < termValue b e) (hd : 0 < termValue den e)
    (hσ : 1/2 ≤ realArgument (termValue a e) (termValue b e)) :
    let z := argument (termValue a e) (termValue b e) (termValue tpos e) (termValue tneg e) (termValue den e)
    Tendsto (fun s : ℕ => readGaussian (ap2 RawCharacterGrowingWeightName.nameF (num s)
      (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R)) e) atTop (nhds (χ.LFunction z)) := by
  let z := argument (termValue a e) (termValue b e) (termValue tpos e) (termValue tneg e) (termValue den e)
  let val := χ.LFunction z
  let r := termValue (RawCharacterGrowingWeightName.reserve q R) e
  let C : ℝ := 2*(termValue q e : ℝ)*‖z‖+5
  let f (s : ℕ) := readGaussian (ap2 RawCharacterGrowingWeightName.nameF (num s)
        (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R)) e
  have hClock : Tendsto (fun s : ℕ => s+r) atTop atTop :=
    tendsto_atTop_mono (fun s => Nat.le_add_right s r) tendsto_id
  have hDecay : Tendsto (fun t : ℕ => C/(2 : ℝ)^t) atTop (nhds 0) := by
    have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by positivity) (by norm_num)
    simpa [div_eq_mul_inv,inv_pow] using Tendsto.const_mul C hPow
  have hErr : Tendsto (fun s => val-f s) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun s => by
        have er := name_LFunction_error (num s) q ordinal a b tpos tneg den R e
          χ hχ horder hMatch hb hd hσ (_root_.le_refl ‖z‖)
        simpa only [val,z,f,C,r,eval_numeral,Function.comp_apply] using er) (hDecay.comp hClock))
  have hConst : Tendsto (fun _ : ℕ => val) atTop (nhds val) := tendsto_const_nhds
  simpa only [sub_sub_cancel,sub_zero] using hConst.sub hErr

/-- The exact live packet used by the raw evaluator has a matching
nonprincipal character in the standard model. -/
theorem live_packet_matches (q ordinal : PTm n) (e : Fin n → ℕ) [NeZero (termValue q e)]
    (hi : termValue ordinal e < termValue (GeneratedExponentTables.count q) e) :
    let T := entry (block q) ordinal
    0 < termValue (fstT T) e ∧ ∃ χ : DirichletCharacter ℂ (termValue q e),
      χ ≠ 1 ∧ TableMatches (sndT T) q (fstT T) e χ := by
  let T := entry (block q) ordinal
  let P := entry (entry (GeneratedExponentTables.tables q) q) ordinal
  have hq : termValue q e < termValue (succ q) e := by rw [eval_succ]; exact Nat.lt_succ_self _
  have leIndex : termValue ordinal e <
      termValue (Foundations.SequenceComposition.length (entry (GeneratedExponentTables.tables q) q)) e := by
    rw [GeneratedExponentTables.read_block_length q q e hq]
    exact hi
  obtain ⟨hp,χ,hχ,hMatch⟩ := GeneratedExponentTables.produced_packet_matches q q ordinal e hq leIndex
  have code_eq : ([] : List (Fm PTm n)) ⊢[PRAAx] P ≐ T :=
    Foundations.SequenceComposition.entry_congr
      (GeneratedExponentTables.tables_block q q (Order.lt_succ_of_le (le_refl q))) (.eqRefl _)
  have hC := StandardArithmetic.eval_eq e (congrSnd code_eq)
  have hH := StandardArithmetic.eval_eq e (congrFst code_eq)
  exact ⟨hH ▸ hp,χ,hχ,GeneratedExponentTables.matches_congr _ _ _ _ _ e χ hC.symm hH.symm hMatch⟩

/-- Every actual live raw name admits the continued L-function of its
matching retained character as its standard-model value. -/
theorem live_name_tendsto_LFunction (q ordinal a b tpos tneg den R : PTm n)
    (e : Fin n → ℕ) [NeZero (termValue q e)]
    (hi : termValue ordinal e < termValue (GeneratedExponentTables.count q) e)
    (hb : 0 < termValue b e) (hd : 0 < termValue den e)
    (hσ : 1/2 ≤ realArgument (termValue a e) (termValue b e)) :
    let T := entry (block q) ordinal
    let z := argument (termValue a e) (termValue b e) (termValue tpos e) (termValue tneg e) (termValue den e)
    ∃ χ : DirichletCharacter ℂ (termValue q e), χ ≠ 1 ∧
      TableMatches (sndT T) q (fstT T) e χ ∧
      Tendsto (fun s : ℕ => readGaussian (ap2 RawCharacterGrowingWeightName.nameF (num s)
        (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R)) e) atTop (nhds (χ.LFunction z)) := by
  obtain ⟨horder,χ,hχ,hMatch⟩ := live_packet_matches q ordinal e hi
  exact ⟨χ,hχ,hMatch,name_tendsto_LFunction q ordinal a b tpos tneg den R e χ hχ horder hMatch hb hd hσ⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterLFunctionReading
