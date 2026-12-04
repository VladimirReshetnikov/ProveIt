import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicLogReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds

/-! # Computed rational bounds for the exact horizontal report charge -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReportCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB tail_lower)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open HarmonicLogReading (read_scaled_harmonic harmonic_gap_log_bounds)
open StandardArithmetic (eval_add eval_mul eval_monus eval_factF holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact positive integer whose logarithm is used by the report. -/
def chargeArgument (q J : PTm n) : PTm n := num 1600*q*(J+num 8)*(J+num 8)

private def factor (q J P : PTm n) : PTm n := fact (P*chargeArgument q J)

/-- A common denominator for the lower and upper charge bounds. -/
def denominator (q J P : PTm n) : PTm n := P*factor q J P

def lowerNumerator (q J P : PTm n) : PTm n :=
  P*monus (S (P*chargeArgument q J) (factor q J P)) (S P (factor q J P))

def upperNumerator (q J P : PTm n) : PTm n := lowerNumerator q J P+factor q J P

ipra_subst chargeArgument [PTm.subst_num]
ipra_subst factor [subst_ap2, ConciseIPRA.PTm.subst_zero]
ipra_subst denominator
ipra_subst lowerNumerator [subst_ap2, PTm.subst_monus]
ipra_subst upperNumerator

theorem denominator_positive (q J P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (denominator q J P) :=
  GaussianRationalHorner.positive_product _ _ hP (GammaEulerMesh.factorial_positive _)

private theorem harmonic_double_gap (F d : PTm n)
    (h : Γ ⊢[PRAAx] dvd (d+d) F) (positive : Γ ⊢[PRAAx] le one (d+d)) :
    Γ ⊢[PRAAx] le (two*S d F+F) (two*S (d+d) F) := by
  have tail := mul_le_mul_left two (tail_lower (Γ := Γ) (M := d) (d := d) (B := d+d) F (le_refl _))
  have scale : Γ ⊢[PRAAx] (d+d)*quo F (d+d) ≐ F :=
    (eq_of_dvd' (Common.pos_of_one_le positive) h).eqSymm
  exact le_congr (by ipra_lc natEq scale) (.eqRefl _) tail

/-- At the actual precision sixteen, the lower logarithm numerator
already pays one copy of its denominator for every positive modulus. -/
theorem lower_charge_at_least_one (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (denominator q J (num 16)) (lowerNumerator q J (num 16)) := by
  let P := (num 16 : PTm n)
  let U := P*chargeArgument q J
  let F := factor q J P
  have anchor : Γ ⊢[PRAAx] le one (J+num 8) :=
    le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  have base : Γ ⊢[PRAAx] le (num 4) (num 1600*q) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (num 4) (num 1596)))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 1600) hq))
  have once : Γ ⊢[PRAAx] le (num 4) (num 1600*q*(J+num 8)) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul base anchor)
  have N : Γ ⊢[PRAAx] le (num 4) (chargeArgument q J) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul once anchor)
  have h64 : Γ ⊢[PRAAx] le (num 64) U :=
    le_congr (by unfold P; ipra_ring) (.eqRefl _) (mul_le_mul_left P N)
  have d32 : Γ ⊢[PRAAx] dvd (num 32) F :=
    AnalyticNumberTheory.Primes.dvd_fact (d' := num 31)
      (le_trans (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (num 32) (num 32))) h64)
  have d64 : Γ ⊢[PRAAx] dvd (num 64) F :=
    AnalyticNumberTheory.Primes.dvd_fact (d' := num 63) h64
  have step32 := harmonic_double_gap F P
    (dvd_congr_left (by unfold P; ipra_ring) d32)
    (le_trans (Common.one_le_succ (num 15)) (le_add_right P P))
  have step64 := harmonic_double_gap F (num 32)
    (dvd_congr_left (by ipra_ring) d64)
    (le_trans (Common.one_le_succ (num 31)) (le_add_right (num 32) (num 32)))
  have e32 : Γ ⊢[PRAAx] S (P+P) F ≐ S (num 32) F :=
    congrAp2 (sumF hB) (by unfold P; ipra_ring) (.eqRefl _)
  have e64 : Γ ⊢[PRAAx] S (num 32+num 32) F ≐ S (num 64) F :=
    congrAp2 (sumF hB) (by ipra_ring) (.eqRefl _)
  have twoSteps : Γ ⊢[PRAAx] le (two*(S P F+F)) (two*S (num 64) F) :=
    le_trans (le_congr (by ipra_ring) (congrAdd (congrMul (.eqRefl _) e32) (.eqRefl _))
      (add_le_add_right F step32)) (le_congr (.eqRefl _) (congrMul (.eqRefl _) e64) step64)
  have diff : Γ ⊢[PRAAx] le (S P F+F) (S (num 64) F) := Common.mul_cancel_le Common.one_le_two twoSteps
  let d := monus U (num 64)
  have whole : Γ ⊢[PRAAx] le (S (num 64) F) (S U F) := by
    have suffix := le_trans (le_add_right (S (num 64) F) _) (tail_lower F (M := num 64) (d := d) (B := U)
      (le_congr (eq_add_of_le h64) (.eqRefl _) (le_refl U)))
    exact le_congr (.eqRefl _) (congrAp2 (sumF hB) (eq_add_of_le h64).eqSymm (.eqRefl _)) suffix
  let rest := monus (S U F) (S P F+F)
  have total : Γ ⊢[PRAAx] S U F ≐ (F+rest)+S P F :=
    (eq_add_of_le (le_trans diff whole)).eqTrans (by ipra_ring)
  have exactGap := (congrMonus total (.eqRefl (S P F))).eqTrans (add_monus (F+rest) (S P F))
  exact mul_le_mul_left P (le_congr (.eqRefl _) exactGap.eqSymm (le_add_right F rest))

theorem read_chargeArgument (q J : PTm n) (e : Fin n → ℕ) :
    (termValue (chargeArgument q J) e : ℝ) =
      1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2 := by
  simp only [chargeArgument,eval_mul,eval_add,eval_numeral,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

/-- The two literal natural numerators enclose the original logarithmic
charge at the same denominator, with width exactly one mesh unit. -/
theorem charge_enclosure (q J P : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hP : 0 < termValue P e) :
    let d := Real.log (1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2)
    let B : ℝ := termValue (denominator q J P) e
    let lo : ℝ := termValue (lowerNumerator q J P) e
    let hi : ℝ := termValue (upperNumerator q J P) e
    0 < B ∧ lo/B ≤ d ∧ d ≤ hi/B ∧ hi/B-lo/B = 1/(termValue P e : ℝ) := by
  intro d B lo hi
  let N := chargeArgument q J
  let U := P*N
  let F := factor q J P
  let p : ℝ := termValue P e
  let f : ℝ := termValue F e
  let gap := (harmonic (termValue P e*termValue N e) : ℝ)-harmonic (termValue P e)
  have hN : 0 < termValue N e := by
    have pos : (0 : ℝ) < termValue N e := by
      change (0 : ℝ) < termValue (chargeArgument q J) e
      rw [read_chargeArgument]
      have hq' : (0 : ℝ) < termValue q e := Nat.cast_pos.mpr hq
      positivity
    exact Nat.cast_pos.mp pos
  have hp : 0 < p := Nat.cast_pos.mpr hP
  have mf : termValue F e = (termValue U e).factorial := eval_factF U zero e
  have hf : 0 < f := Nat.cast_pos.mpr (mf.symm ▸ Nat.factorial_pos _)
  have hle : termValue P e ≤ termValue U e := by
    rw [show U = P*N from rfl,eval_mul]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (termValue P e) (Nat.succ_le_of_lt hN)
  have scale (X : PTm n) (hX : termValue X e ≤ termValue U e) :
      (termValue (S X F) e : ℝ) = f*(harmonic (termValue X e) : ℝ) := by
    change (termValue (S X (fact U)) e : ℝ) = _
    rw [read_scaled_harmonic X U e hX]
    rw [← mf]
  have source := harmonic_gap_log_bounds (termValue N e) (termValue P e) hN hP
  change 0 ≤ gap ∧ gap ≤ Real.log (termValue N e) ∧
    Real.log (termValue N e)-gap ≤ 1/p at source
  have gev : (termValue (S U F) e : ℝ)-(termValue (S P F) e : ℝ) = f*gap := by
    rw [scale U le_rfl,scale P hle]
    simp only [U,eval_mul,gap]
    ring
  have order : termValue (S P F) e ≤ termValue (S U F) e := by
    have h : 0 ≤ (termValue (S U F) e : ℝ)-(termValue (S P F) e : ℝ) := by
      rw [gev]
      exact mul_nonneg hf.le source.1
    exact Nat.cast_le.mp (sub_nonneg.mp h)
  have den : B = p*f := by
    simp only [B,denominator,eval_mul,Nat.cast_mul,p,f,F]
  have low : lo = p*(f*gap) := by
    simp only [lo,lowerNumerator,eval_mul,Nat.cast_mul,eval_monus]
    change p*((termValue (S U F) e-termValue (S P F) e : ℕ) : ℝ) = _
    rw [Nat.cast_sub order,gev]
  have high : hi = lo+f := by simp only [hi,upperNumerator,lo,f,F,eval_add,Nat.cast_add]
  have lower : lo/B = gap := by rw [den,low]; field_simp [hp.ne',hf.ne']
  have upper : hi/B = gap+1/p := by rw [den,high,low]; field_simp [hp.ne',hf.ne']
  have target : Real.log (termValue N e) = d := congrArg Real.log (read_chargeArgument q J e)
  refine ⟨den.symm ▸ mul_pos hp hf, ?_, ?_, ?_⟩
  · rw [lower,← target]
    exact source.2.1
  · rw [upper,← target]
    linarith only [source.2.2]
  · rw [upper,lower]
    ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReportCharge
