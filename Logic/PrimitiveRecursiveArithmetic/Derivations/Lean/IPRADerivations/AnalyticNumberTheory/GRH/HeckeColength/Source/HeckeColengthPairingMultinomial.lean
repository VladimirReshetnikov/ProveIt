import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthBinomialValuation
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthExponentReading
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrimePowerComparator
import Mathlib.Data.Nat.Choose.Multinomial
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul

/-! Compute the literal product of multinomial denominators in the
original Hecke coefficient order and bound its prime valuation. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPairingMultinomial

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_mul eval_add eval_monus eval_quo eval_factF eval_succ eval_inst2)
open StandardGaussianFiniteFolds (eval_numeral)
open PrimePowerComparator (eval_prodF)
open HeckeColengthPackedMinor (read_digit)
open HeckeColengthExponentReading (exponentEquiv)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (prime_shift)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_one val_congr val_mul binom_pos)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthBinomialValuation (val_binom_below_power)
open HeckeColengthExponentWords (letterCount variableCount degree exponentDigit subst_exponentDigit
  blockPrefixDegree subst_blockPrefixDegree block_prefix_degree_succ block_prefix_degree_le eval_block_prefix_degree
  blockDegree subst_blockDegree exponentCount exponentWords retained_exponent_degree_at)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A positive denominator with an explicit budget for its prime exponent. -/
def positiveValuationBound (p M x : PTm k) : Fm PTm k :=
  (x ≐ succ (pred x)) ⋏ le (val p x) M
ipra_subst positiveValuationBound [Fm.subst_and, Fm.subst_eq, subst_le, PTm.subst_pred, val, Search.mu, subst_ap2,
  subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem positive_valuation_bound_congr (p M : PTm k) {x y : PTm k}
    (eq : Γ ⊢[PRAAx] x ≐ y) (h : Γ ⊢[PRAAx] positiveValuationBound p M y) :
    Γ ⊢[PRAAx] positiveValuationBound p M x :=
  .andI (pos_of_eq_succ (eq.eqTrans h.andE₁))
    (le_congr (val_congr p eq).eqSymm (.eqRefl M) h.andE₂)

/-- A finite product of positive factors pays the sum of their
uniform valuation allowances. -/
theorem product_valuation_bound (body : PTm 2) (p N x M : PTm k) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ positiveValuationBound
      (Syn.shift p) (Syn.shift M) (inst2 body (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] positiveValuationBound p (N*M) (ap2 (prodF body) N x) := by
  let sh (t : PTm k) := Syn.shift t
  let s : PTm (k+1) := var 0
  let I := positiveValuationBound (sh p) (s*sh M) (ap2 (prodF body) s (sh x))
  have proof : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (by dsimp [I, positiveValuationBound]; trivial) ?_ ?_
    · have h₀ : Γ ⊢[PRAAx] positiveValuationBound p (zero*M) one := by
        refine .andI (Common.succ_pos zero) ?_
        exact le_congr (val_one hp.andE₁).eqSymm (zero_mul M).eqSymm (le_refl zero)
      simpa only [I, s, sh, subst_positiveValuationBound, subst_ap2, PTm.subst_mul,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
          positive_valuation_bound_congr p (zero*M) (prod_zero body x) h₀
    · refine .impI ?_
      let Δ := lt s (sh N) :: I :: Γ.map Fm.shift
      let before := ap2 (prodF body) s (sh x)
      let next := inst2 body s (sh x)
      have old : Δ ⊢[PRAAx] positiveValuationBound (sh p) (s*sh M) before := Prf.hyp0.wk
      have factor : Δ ⊢[PRAAx] positiveValuationBound (sh p) (sh M) next :=
        h.allOpen.wk.wk.impE Prf.hyp0
      have prime' : Δ ⊢[PRAAx] prime (sh p) := (prime_shift hp).wk.wk
      have add := le_congr (val_mul prime' old.andE₁ factor.andE₁).eqSymm
        (succ_mul s (sh M)).eqSymm (Common.add_le_add old.andE₂ factor.andE₂)
      have step : Δ ⊢[PRAAx] positiveValuationBound (sh p) (succ s*sh M) (ap2 (prodF body) (succ s) (sh x)) :=
        positive_valuation_bound_congr _ _ (prod_succ body s (sh x)) (.andI (pos_mul' old.andE₁ factor.andE₁) add)
      simpa only [I, s, sh, subst_positiveValuationBound, subst_ap2, PTm.subst_mul,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using step
  simpa only [I, s, sh, subst_positiveValuationBound, subst_ap2, PTm.subst_mul,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using proof

private def digitBinomial (P W s b : PTm k) : PTm k :=
  binom (blockPrefixDegree P W s (succ b)) (exponentDigit P W s b)
ipra_subst digitBinomial [binom, bden, fact, quo, PTm.subst_monus, subst_ap2,
  subst_blockPrefixDegree, subst_exponentDigit, ConciseIPRA.PTm.subst_succ]

private def digitData (P W s : PTm k) : PTm k := pairT P (pairT W s)
ipra_subst digitData [subst_pairT]

private def digitBinomialBody : PTm 2 :=
  digitBinomial (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem digit_binomial_at (P W s b : PTm k) :
    Γ ⊢[PRAAx] inst2 digitBinomialBody b (digitData P W s) ≐ digitBinomial P W s b := by
  simp only [digitBinomialBody, digitData, inst2, subst_digitBinomial, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have ws := snd_pair (Γ := Γ) P (pairT W s)
  ipra_congr (digitBinomial (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair P (pairT W s), ws.fstE, ws.sndE, .eqRefl b]

/-- The multinomial coefficient of one original letter, as the
product of the binomial insertions of its exponents. -/
def letterMultinomial (P W s : PTm k) : PTm k :=
  ap2 (prodF digitBinomialBody) (variableCount P) (digitData P W s)
ipra_subst letterMultinomial [subst_ap2, subst_digitData, subst_fstT, subst_sndT]

private theorem digit_binomial_budget (P W p f s b : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] lt b (variableCount P))
    (hsmall : Γ ⊢[PRAAx] lt (blockDegree P W s) (pw p f)) :
    Γ ⊢[PRAAx] positiveValuationBound p f (digitBinomial P W s b) := by
  let next := exponentDigit P W s b
  let pref := blockPrefixDegree P W s b
  have sum := block_prefix_degree_succ (Γ := Γ) P W s b
  have comm := sum.eqTrans (add_comm pref next)
  have small := lt_congr comm (.eqRefl _) (lt_of_le_of_lt (block_prefix_degree_le P W s (succ b) hb) hsmall)
  have exactBinom : Γ ⊢[PRAAx] digitBinomial P W s b ≐ binom (next+pref) next := by
    unfold digitBinomial
    ipra_congr (binom (var 0) (var 1) : PTm 2) with [comm, .eqRefl next]
  exact positive_valuation_bound_congr p f exactBinom
    (.andI (binom_pos (le_add_right next pref)) (val_binom_below_power p next pref f hp small))

/-- For the source's degree bound, one literal letter multinomial
costs at most one full digit width per variable. -/
theorem letter_multinomial_budget (P W p f s : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hsmall : Γ ⊢[PRAAx] lt (blockDegree P W s) (pw p f)) :
    Γ ⊢[PRAAx] positiveValuationBound p (variableCount P*f) (letterMultinomial P W s) := by
  refine product_valuation_bound digitBinomialBody p (variableCount P) (digitData P W s) f hp (.allI (.impI ?_))
  let sh (t : PTm k) := Syn.shift t
  let b : PTm (k+1) := var 0
  let Δ := lt b (sh (variableCount P)) :: Γ.map Fm.shift
  have prime' : Δ ⊢[PRAAx] prime (sh p) := (prime_shift hp).wk
  have bound' : Δ ⊢[PRAAx] lt b (variableCount (sh P)) := by
    simpa only [Δ, b, sh, Syn.shift, variableCount, subst_sndT, subst_fstT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt b (sh (variableCount P)))
  have small' : Δ ⊢[PRAAx] lt (blockDegree (sh P) (sh W) (sh s)) (pw (sh p) (sh f)) := by
    simpa only [Δ, sh, Syn.shift, subst_blockDegree, pw, subst_ap2] using (Order.shift_lt hsmall).wk
  have read := digit_binomial_at (Γ := Δ) (sh P) (sh W) (sh s) b
  simpa only [Δ, b, sh, Syn.shift, subst_digitData] using
    positive_valuation_bound_congr (sh p) (sh f) read (digit_binomial_budget (sh P) (sh W) (sh p) (sh f)
      (sh s) b prime' bound' small')

private def letterMultinomialBody : PTm 2 :=
  letterMultinomial (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem letter_multinomial_at (P W s : PTm k) :
    Γ ⊢[PRAAx] inst2 letterMultinomialBody s (pairT P W) ≐ letterMultinomial P W s := by
  simp only [letterMultinomialBody, inst2, subst_letterMultinomial, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (letterMultinomial (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair P W, snd_pair P W, .eqRefl s]

/-- The source denominator `b′` is a product of the original
multinomials, over the actual number of letters. -/
def pairingDenominator (P W : PTm k) : PTm k :=
  ap2 (prodF letterMultinomialBody) (letterCount P) (pairT P W)
ipra_subst pairingDenominator [subst_ap2, subst_pairT, subst_fstT]

/-- The literal retained exponent word pays the original multinomial
valuation budget. The linear-in-rank bound is sufficient for the
source's square-in-rank scale. -/
theorem retained_pairing_denominator_budget (P i p f : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i (exponentCount P))
    (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f)) :
    let W := entry (exponentWords P) i
    Γ ⊢[PRAAx] positiveValuationBound p (letterCount P*(variableCount P*f)) (pairingDenominator P W) := by
  intro W
  refine product_valuation_bound letterMultinomialBody p (letterCount P) (pairT P W) (variableCount P*f) hp (.allI (.impI ?_))
  let sh (t : PTm k) := Syn.shift t
  let s : PTm (k+1) := var 0
  let Δ := lt s (sh (letterCount P)) :: Γ.map Fm.shift
  let W' := entry (exponentWords (sh P)) (sh i)
  have prime' : Δ ⊢[PRAAx] prime (sh p) := (prime_shift hp).wk
  have hi' : Δ ⊢[PRAAx] lt (sh i) (exponentCount (sh P)) := by
    simpa only [Δ, sh, Syn.shift, HeckeColengthExponentWords.subst_exponentCount] using (Order.shift_lt hi).wk
  have hs : Δ ⊢[PRAAx] lt s (letterCount (sh P)) := by
    simpa only [Δ, s, sh, Syn.shift, letterCount, subst_fstT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt s (sh (letterCount P)))
  have deg' : Δ ⊢[PRAAx] lt (degree (sh P)) (pw (sh p) (sh f)) := by
    simpa only [Δ, sh, Syn.shift, degree, pw, subst_ap2, subst_sndT] using (Order.shift_lt degreeBound).wk
  have small := lt_congr (retained_exponent_degree_at (sh P) (sh i) s hi' hs).eqSymm (.eqRefl _) deg'
  have read := letter_multinomial_at (Γ := Δ) (sh P) W' s
  simpa only [Δ, s, sh, Syn.shift, W', W, PTm.subst_mul, variableCount, subst_sndT, subst_fstT,
    subst_pairT, subst_entry, HeckeColengthExponentWords.subst_exponentWords] using
      positive_valuation_bound_congr (sh p) (variableCount (sh P)*sh f) read
        (letter_multinomial_budget (sh P) W' (sh p) (sh f) s prime' small)

private theorem eval_binomial (n j : PTm k) (e : Fin k → ℕ) (h : termValue j e ≤ termValue n e) :
    termValue (binom n j) e = (termValue n e).choose (termValue j e) := by
  have positive : 0 < termValue (bden n j) e := by
    simp only [bden, fact, eval_mul, eval_monus, eval_factF]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [binom, eval_quo _ _ e positive, bden, eval_mul, fact, eval_factF, eval_factF, eval_factF, eval_monus]
  exact (Nat.choose_eq_factorial_div_factorial h).symm

private theorem multinomial_range (d : ℕ → ℕ) (K : ℕ) :
    (∏ b ∈ Finset.range K, (d b + (∑ t ∈ Finset.range b, d t)).choose (d b)) =
      Nat.multinomial (Finset.range K) d := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.prod_range_succ, ih, Finset.range_add_one, Nat.multinomial_insert Finset.notMem_range_self]
      exact Nat.mul_comm _ _

/-- The finite letter product reads exactly the native multinomial of
the original exponent digits, at arbitrary arithmetic assignments. -/
theorem letter_multinomial_reads (P W s : PTm k) (e : Fin k → ℕ) :
    let r := termValue (degree P) e+2
    let K := termValue (variableCount P) e
    let d := fun b : ℕ => (termValue W e / r^(b+K*termValue s e)) % r
    termValue (letterMultinomial P W s) e = Nat.multinomial (Finset.range K) d := by
  intro r K d
  unfold letterMultinomial
  rw [eval_prodF, ← multinomial_range d K]
  refine Finset.prod_congr rfl fun b _ => ?_
  let b' : PTm k := num b
  have digit : termValue (exponentDigit P W s b') e = d b := by
    have pos : 0 < termValue (succ (succ (degree P))) e := by simp only [eval_succ]; omega
    rw [exponentDigit, read_digit _ _ _ e pos, eval_add, eval_mul, eval_numeral, eval_succ, eval_succ]
  have pref : termValue (blockPrefixDegree P W s b') e = ∑ j ∈ Finset.range b, d j := by
    have read := eval_block_prefix_degree P W s b' e
    rw [eval_numeral] at read
    change termValue (blockPrefixDegree P W s b') e = ∑ j : Fin b, d j.val at read
    exact read.trans (Fin.sum_univ_eq_sum_range d b)
  have total : termValue (blockPrefixDegree P W s (succ b')) e = d b + ∑ j ∈ Finset.range b, d j := by
    have exact := StandardArithmetic.eval_eq e (block_prefix_degree_succ P W s b')
    rw [eval_add, pref, digit] at exact
    exact exact.trans (Nat.add_comm _ _)
  have le : termValue (exponentDigit P W s b') e ≤ termValue (blockPrefixDegree P W s (succ b')) e := by
    rw [digit, total]
    exact Nat.le_add_right _ _
  have read := StandardArithmetic.eval_eq e (digit_binomial_at P W s b')
  rw [eval_inst2, eval_numeral] at read
  rw [read, digitBinomial, eval_binomial _ _ e le, total, digit]

/-- The denominator produced from the actual retained code is the
product of native multinomials in exactly its source coefficient row. -/
theorem retained_pairing_denominator_reads (P : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue (exponentCount P) e)) :
    let W := entry (exponentWords P) (num i.val)
    let A := exponentEquiv P e i
    termValue (pairingDenominator P W) e =
      ∏ s : Fin (termValue (letterCount P) e), Nat.multinomial Finset.univ (A.val s) := by
  intro W A
  unfold pairingDenominator
  rw [eval_prodF, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun s _ => ?_
  let s' : PTm k := num s.val
  have read := StandardArithmetic.eval_eq e (letter_multinomial_at P W s')
  rw [eval_inst2, eval_numeral] at read
  rw [read, letter_multinomial_reads]
  let r := termValue (degree P) e+2
  let K := termValue (variableCount P) e
  let d := fun b : ℕ => termValue W e / r^(b+K*s.val) % r
  have value (b : Fin (termValue (variableCount P) e)) : A.val s b = d b.val := rfl
  simp only [s', eval_numeral]
  change Nat.multinomial (Finset.range K) d = Nat.multinomial Finset.univ (A.val s)
  simp only [Nat.multinomial, value]
  rw [Fin.sum_univ_eq_sum_range d K, Fin.prod_univ_eq_prod_range (fun b => (d b).factorial) K]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPairingMultinomial
