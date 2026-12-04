import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistedCharacterReading
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightReading
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistedEvaluatorOneEnclosure

/-!
# The standard value of the compiled twisted evaluator at one

The actual principal-twist table has the rounded series reading at every
cutoff and precision. A cofinal sequence of observations converges to the
named Dirichlet L-function. The finite object bounds give a positive lower
bound on its real part at one.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistedTableReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst naturalTerms naturalTerms_sound)
open StandardArithmetic
open TwistedCharacterReading
open scoped BigOperators Topology
open Filter

variable {k : Nat}

private theorem eval_weight (K n : PTm k) (e : Fin k → Nat) :
    termValue (rootWeight K one one n) e =
      RootWeightReading.weight (termValue K e) 1 1 (termValue n e) := by
  have raw : Syn.subst ![K,one,one,n] (rootWeight (var 0 : PTm 4) (var 1) (var 2) (var 3)) =
      rootWeight K one one n := by
    rw [subst_rootWeight]
    rfl
  rw [← raw, term_subst, RootWeightReading.weight]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem eval_series (C : PTm 2) (N K d Q : PTm k) (e : Fin k → Nat)
    (hd : Nat.Prime (termValue d e)) (ho : termValue d e % 2 = 1) (hQ : 0 < termValue Q e)
    (hc : Nat.Coprime (termValue Q e) (termValue d e))
    (support : ∀ {j : Nat} {Γ : List (Fm PTm j)} {p q : PTm j},
      (Γ ⊢[PRAAx] Primes.prime p) → (Γ ⊢[PRAAx] le one q) →
        (Γ ⊢[PRAAx] charCarriesUnits C (p*q) (quadTwistPar p q))) :
    termValue (ap2 (sumF (tabSerB rwG C)) N (pairT (d*Q) (pairT (oneWeightParam K) (quadTwistPar d Q)))) e =
      ∑ j ∈ Finset.range (termValue N e),
        coefficient C (termValue d e) (termValue Q e) ((j+1) % (termValue d e * termValue Q e)) *
          RootWeightReading.weight (termValue K e) 1 1 (j+1) := by
  rw [eval_sumF]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let e' : Fin (k+1) → Nat := Fin.cases j e
  let d' := Syn.shift d
  let Q' := Syn.shift Q
  let K' := Syn.shift K
  let i : PTm (k+1) := var 0
  have shD : termValue d' e' = termValue d e := eval_shift d e j
  have shQ : termValue Q' e' = termValue Q e := eval_shift Q e j
  have shK : termValue K' e' = termValue K e := eval_shift K e j
  have sem := context_sound d' Q' e' (by rw [shD]; exact hd) (by rw [shD]; exact ho)
    (by rw [shQ]; exact hQ) (by rw [shD, shQ]; exact hc)
  have hq := rcc_one_le_mod (rcc_prime_one_le (primeProof d' Q')) (secondPositive d' Q') (.eqRefl (d'*Q'))
  have r := naturalTerms_sound (real_one_table_series_at C hq (support (primeProof d' Q') (secondPositive d' Q')) i K') e' sem
  change termValue (inst2 (tabSerB rwG C) i (pairT (d'*Q') (pairT (oneWeightParam K') (quadTwistPar d' Q')))) e' =
    termValue (inst2 (perB C) (succ i) (pairT (d'*Q') (quadTwistPar d' Q')) * rootWeight K' one one (succ i)) e' at r
  have read := StandardArithmetic.eval_eq e' (perB_at C (succ i) (d'*Q') (quadTwistPar d' Q'))
  have pos : 0 < termValue (d'*Q') e' := by rw [eval_mul, shD, shQ]; exact Nat.mul_pos hd.pos hQ
  rw [eval_mul, read, eval_coefficient, eval_rem _ _ _ pos, eval_weight, eval_mul, shD, shQ, shK, eval_succ, eval_var] at r
  have sh1 : Syn.shift (one : PTm k) = one := by simp [Syn.shift]
  have shiftZ : Syn.shift (pairT (d*Q) (pairT (oneWeightParam K) (quadTwistPar d Q))) =
      pairT (d'*Q') (pairT (oneWeightParam K') (quadTwistPar d' Q')) := by
    simp only [d', Q', K', shift_pairT, oneWeightParam, rcc_shift_mul, sh1]
  rw [← shiftZ, eval_inst2, eval_var, eval_shift] at r
  exact r

/-- Read the divided difference of the two actual evaluator parts. -/
noncomputable def readTable (N d Q K : PTm k) (e : Fin k → Nat) : ℂ :=
  let U := twistedOneTable N d Q K
  ((termValue U.pos e : ℂ) - termValue U.neg e) / (2 : ℂ)^(termValue K e)

/-- At every cutoff and precision, the standard value of the compiled
principal-twist evaluator is the rounded prefix of its named character. -/
theorem readTable_eq_roundedPrefix (N K d Q : PTm k) (e : Fin k → Nat)
    (hd : Nat.Prime (termValue d e)) (ho : termValue d e % 2 = 1) (hQ : 0 < termValue Q e)
    (hc : Nat.Coprime (termValue Q e) (termValue d e)) :
    readTable N d Q K e =
      RootWeightReading.roundedPrefix (fun n => character (termValue d e) (termValue Q e) hd ho hQ hc n)
        (termValue N e) (termValue K e) 1 1 := by
  let U := twistedOneTable N d Q K
  let z := pairT (d*Q) (pairT (oneWeightParam K) (quadTwistPar d Q))
  have h := twisted_one_table_parts N K (primeProof d Q) (secondPositive d Q)
  have hq := rcc_one_le_mod (rcc_prime_one_le (primeProof d Q)) (secondPositive d Q) (.eqRefl (d*Q))
  have f := tab_eval rwG quadTwistP quadTwistM (N := N) (y := oneWeightParam K) (t := quadTwistPar d Q) hq
  have he := context_sound d Q e hd ho hQ hc
  have readP : termValue U.pos e = termValue (ap2 (sumF (tabSerB rwG quadTwistP)) N z) e :=
    naturalTerms_sound (h.andE₁.eqTrans f.andE₁) e he
  have readM : termValue U.neg e = termValue (ap2 (sumF (tabSerB rwG quadTwistM)) N z) e :=
    naturalTerms_sound (h.andE₂.eqTrans f.andE₂) e he
  change ((termValue U.pos e : ℂ) - termValue U.neg e) / (2 : ℂ)^(termValue K e) = _
  rw [readP, readM, eval_series quadTwistP N K d Q e hd ho hQ hc twist_unit_factorP,
    eval_series quadTwistM N K d Q e hd ho hQ hc twist_unit_factorM]
  simp only [RootWeightReading.roundedPrefix, Nat.cast_sum, Nat.cast_mul,
    character_natCast, residueValue, Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  push_cast
  ring

/-- The standard value of a call to the compiled signed table. -/
noncomputable def tableValue (N d Q K : Nat) : ℂ :=
  readTable (var 0 : PTm 4) (var 1) (var 2) (var 3) ![N,d,Q,K]

theorem tableValue_eq_roundedPrefix {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) (N K : Nat) :
    tableValue N d Q K =
      RootWeightReading.roundedPrefix (fun n => character d Q hd ho hQ hc n) N K 1 1 :=
  readTable_eq_roundedPrefix (var 0 : PTm 4) (var 3) (var 1) (var 2) ![N,d,Q,K] hd ho hQ hc

/-- A cofinal sequence of literal evaluator calls at exponent one. -/
noncomputable def standardSample (s d Q : Nat) : ℂ := tableValue (2^s) d Q (s+s)

/-- At one the cofinal observations converge to the Mathlib L-function
of the actual twisted quadratic character. -/
theorem standardSample_tendsto_LFunction {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) :
    letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
    Tendsto (fun s => standardSample s d Q) atTop (nhds ((character d Q hd ho hQ hc).LFunction 1)) := by
  letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
  let χ := character d Q hd ho hQ hc
  have ordered := OrderedDirichletSeries.tendsto_LFunction χ 1 (character_period_sum hd ho hQ hc)
    (fun x => χ.norm_le_one x) (s := 1) (by simp)
  have h := RootWeightReading.roundedPrefix_tendsto_of_ordered (χ ·) 1 1 (by decide)
    (fun n => χ.norm_le_one n) (by simpa using ordered)
  refine h.congr (fun s => ?_)
  simpa only [standardSample, Nat.one_mul, χ] using (tableValue_eq_roundedPrefix hd ho hQ hc (2^s) (s+s)).symm

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private theorem later_margin (d Q M r : PTm k) :
    let q := d*Q
    let K := realOnePrecision q
    let V := twistedOneTable M d Q (K+r)
    context d Q ⊢[PRAAx] le (realOneCutoff q) M ⟶
      le (num 19 * pw two (K+r) + num 64 * q * V.neg) (num 64 * q * V.pos) := by
  refine .impI ?_
  let Γ := le (realOneCutoff (d*Q)) M :: context d Q
  let q := d*Q
  let K := realOnePrecision q
  let D := pw two K
  let E := pw two (K+r)
  let S := pw two r
  let C := num 64 * q
  let U := twistedOneTable (realOneCutoff q) d Q K
  let V := twistedOneTable M d Q (K+r)
  let A := V.pos + S * U.neg
  let B := V.neg + S * U.pos
  have h := twisted_one_later_table_enclosure (Γ := Γ) r (primeProof d Q).wk (oddProof d Q).wk
    (secondPositive d Q).wk (coprimeProof d Q).wk Prf.hyp0
  have base := twisted_one_table_margin (Γ := Γ) (primeProof d Q).wk (oddProof d Q).wk
    (secondPositive d Q).wk (coprimeProof d Q).wk
  have delta : Γ ⊢[PRAAx] le (C * B) (C * A + num 4 * E) :=
    le_trans (le_congr (.eqRefl _) (mul_add _ _ _) (mul_le_mul_left C (AbsDiff.le_absd_r A B)))
      (add_le_add_left _ h)
  have ebase := natEq (eq_add_of_le base)
  have edelta := natEq (eq_add_of_le delta)
  have eK := natEq (pw_add (Γ := Γ) two K r)
  refine le_of_eq_add (d := S * monus (C * U.pos) (num 23 * D + C * U.neg) +
    monus (C * A + num 4 * E) (C * B)) ?_
  ipra_lc [A, B, C, D, E, K, S, q] 𝔞 S * ebase + edelta - 23 * eK

private theorem eval_num (n : Nat) (e : Fin k → Nat) : termValue (num n) e = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change termValue (succ (num n)) e = n+1
    rw [eval_succ, ih]

private def basePrecision (d Q : Nat) : Nat :=
  termValue (realOnePrecision ((var 0 : PTm 2) * var 1)) ![d,Q]

private theorem table_lower {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) (M r : Nat) (hM : 64 * ((d*Q)*(d*Q)) ≤ M) :
    (19 : ℝ) / (64 * (d : ℝ) * Q) ≤ (tableValue M d Q (basePrecision d Q+r)).re := by
  let D : PTm 2 := var 0
  let P : PTm 2 := var 1
  let e : Fin 2 → Nat := ![d,Q]
  let L := num (n := 2) M
  let R := num (n := 2) r
  let K := realOnePrecision (D*P) + R
  let V := twistedOneTable L D P K
  have hL : naturalTerms.Holds (le (realOneCutoff (D*P)) L) e := by
    apply (holds_le _ _ e).2
    simp only [realOneCutoff, L, eval_mul, eval_num]
    exact hM
  have sem := context_sound D P e hd ho hQ hc
  have he := (holds_le _ _ e).1 ((naturalTerms_sound (later_margin D P L R) e sem) hL)
  have hK : termValue K e = basePrecision d Q+r := by rw [eval_add, eval_num]; rfl
  have hRead : readTable L D P K e = tableValue M d Q (basePrecision d Q+r) := by
    rw [readTable_eq_roundedPrefix L K D P e hd ho hQ hc, eval_num, hK,
      tableValue_eq_roundedPrefix hd ho hQ hc]
    rfl
  change termValue (num 19 * pw two K + num 64 * (D*P) * V.neg) e ≤
    termValue (num 64 * (D*P) * V.pos) e at he
  simp only [eval_add, eval_mul, eval_num, eval_pw, eval_two, eval_var, D, P, e,
    Matrix.cons_val_zero, Matrix.cons_val_one] at he
  have hr : (19 : ℝ)*(2 : ℝ)^(termValue K e) +
      (64 * ((d : ℝ) * Q))*(termValue V.neg e : ℝ) ≤ (64 * ((d : ℝ) * Q))*(termValue V.pos e : ℝ) := by
    exact_mod_cast he
  rw [← hRead]
  have hRe : (readTable L D P K e).re =
      ((termValue V.pos e : ℝ) - termValue V.neg e) / (2 : ℝ)^(termValue K e) := by
    have v : readTable L D P K e =
        (((termValue V.pos e : ℝ) - termValue V.neg e) / (2 : ℝ)^(termValue K e) : ℝ) := by
      push_cast
      rfl
    exact congrArg Complex.re v
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  rw [hRe, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hr]

/-- The positive margin at one survives every sufficiently fine observation
and hence holds for the named Mathlib L-function itself. -/
theorem LFunction_one_re_lower {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) :
    letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
    (19 : ℝ) / (64 * (d : ℝ) * Q) ≤ ((character d Q hd ho hQ hc).LFunction 1).re := by
  letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
  have h₁ : ∀ᶠ s : Nat in atTop, 64*((d*Q)*(d*Q)) ≤ 2^s :=
    (eventually_ge_atTop (64*((d*Q)*(d*Q)))).mono fun s hs => hs.trans Nat.lt_two_pow_self.le
  have h₂ : ∀ᶠ s : Nat in atTop, basePrecision d Q ≤ s+s :=
    (eventually_ge_atTop (basePrecision d Q)).mono (fun s hs => by omega)
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (standardSample_tendsto_LFunction hd ho hQ hc))
  filter_upwards [h₁, h₂] with s hs hK
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hK
  change _ ≤ (tableValue (2^s) d Q (s+s)).re
  rw [hr]
  exact table_lower hd ho hQ hc _ _ hs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistedTableReading
