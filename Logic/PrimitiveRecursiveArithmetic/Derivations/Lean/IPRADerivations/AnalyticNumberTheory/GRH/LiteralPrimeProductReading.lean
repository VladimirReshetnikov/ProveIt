import IPRADerivations.AnalyticNumberTheory.GRH.ProgressionEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.PrimePowerComparator
import IPRADerivations.AnalyticNumberTheory.GRH.StandardGaussianFiniteFolds
import IPRADerivations.AnalyticNumberTheory.Riemann.ArithmeticReading
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Read the literal prime product against its linear gcd layer

The iPRA factorization and higher-layer bound are read in the natural
model. This keeps the original root-degree program for every higher slot
and identifies only the linear layer with the gcd weights.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralPrimeProductReading

open_ipra
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open RiemannIPRA (primeProduct)
open RiemannIPRA (termValue naturalTerms_sound naturalTerms)
open StandardArithmetic
open StandardEuclideanReading (eval_gcd)
open PrimePowerComparator (eval_prodF)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

variable {k : ℕ}

/-- The cyclotomic product used by the report's closed sentence. -/
def literalProduct (m y : PTm k) : PTm k :=
  app RiemannIPRA.primeProduct (five m zero zero (succ zero) y)

/-- The part shared with the gcd comparator, indexed only by primes. -/
def primeLayer (m y : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (y+1)).filter Nat.Prime, p ^ m.gcd (p-1)

theorem primeLayer_positive (m y : ℕ) : 0 < primeLayer m y := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Finset.mem_filter.mp hp).2.pos _

private theorem eval_ap1 (f : PR 1) (x : PTm k) (e : Fin k → ℕ) :
    termValue (ap1 f x) e = value f (fun _ => termValue x e) := by
  rw [ap1, termValue]
  congr 1
  funext i
  fin_cases i
  rfl

theorem eval_blog (y : PTm k) (e : Fin k → ℕ) :
    termValue (blog y) e = Nat.log 2 (termValue y e) := by
  rw [blog, eval_ap1, value_logCode]
  exact Nat.log2_eq_log_two

theorem eval_isqrt (y : PTm k) (e : Fin k → ℕ) :
    termValue (isqrt y) e = (termValue y e).sqrt := by
  have low := (holds_le _ _ e).1 (naturalTerms_sound
    (isqrt_le (Γ := ([] : List (Fm PTm k))) y) e (by simp))
  have high := (holds_lt _ _ e).1 (naturalTerms_sound
    (lt_isqrt_succ_sq (Γ := ([] : List (Fm PTm k))) y) e (by simp))
  simp only [eval_mul, eval_add, eval_succ, eval_zero] at low high
  exact Nat.le_antisymm (Nat.le_sqrt.mpr low) (by
    have := Nat.sqrt_lt.mpr high
    omega)

private theorem eval_prime_code_bit (p : PTm k) (e : Fin k → ℕ) :
    termValue (ap1 primeCode p) e = if (termValue p e).Prime then 1 else 0 := by
  have hone : termValue (ap1 primeCode p) e = 1 ↔ (termValue p e).Prime := by
    rw [eval_ap1, value_primeCode, Nat.prime_def_lt']
    simp only [Nat.dvd_iff_mod_eq_zero]
  have bit : ([] : List (Fm PTm k)) ⊢[PRAAx] le (ap1 primeCode p) one :=
    le_congr (readPrimeCode p).eqSymm (.eqRefl _)
      (le_congr (.eqRefl _) (one_mul _)
        (Common.mul_le_mul (leBit_le_one _ _) (every_le_one _ _ _)))
  have bound := (holds_le _ _ e).1 (naturalTerms_sound bit e (by simp))
  have hz : termValue (ap1 primeCode p) e ≤ 1 := by
    simpa only [eval_succ,eval_zero] using bound
  by_cases hp : (termValue p e).Prime
  · simpa only [hp, if_true] using hone.mpr hp
  · rw [if_neg hp]
    exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (lt_of_le_of_ne hz (mt hone.mp hp)))

private theorem eval_signum (p : PTm k) (e : Fin k → ℕ) :
    termValue (LeanProofs.IPRA.Signum.sg p) e = if termValue p e = 0 then 0 else 1 := by
  simp only [LeanProofs.IPRA.Signum.sg,eval_monus,eval_succ,eval_zero]
  split <;> omega

private theorem eval_first_factor (p m : PTm k) (e : Fin k → ℕ) :
    termValue (inst2 layerOneB' p m) e =
      if (termValue p e).Prime then termValue p e ^ (termValue m e).gcd (termValue p e-1) else 1 := by
  rw [inst_layerOneB']
  rw [eval_add,eval_mul,eval_signum,eval_prime_code_bit]
  simp only [eval_succ,eval_zero,eval_monus,eval_pw]
  by_cases hp : (termValue p e).Prime
  · have hpos : 0 < termValue (monus p (succ zero)) e := by
      simp only [eval_monus,eval_succ,eval_zero]
      exact Nat.sub_pos_of_lt hp.one_lt
    have ge := eval_gcd m (monus p (succ zero)) e hpos
    simp only [eval_monus,eval_succ,eval_zero,Nat.zero_add] at ge
    simp only [hp, if_true, Nat.zero_add, Nat.one_ne_zero, if_false, Nat.one_mul, ge]
    rw [Nat.add_comm, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))]
  · simp only [hp, if_false, if_true, Nat.zero_add, Nat.zero_mul, Nat.add_zero]

/-- The first layer of the actual packet reads the prime-indexed gcd product. -/
theorem eval_first_layer (m y : PTm k) (e : Fin k → ℕ) :
    termValue (firstLayer' m y) e = primeLayer (termValue m e) (termValue y e) := by
  rw [firstLayer', eval_prodF, eval_succ, primeLayer, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  have reading := eval_first_factor (num p) m e
  simpa only [eval_inst2,eval_numeral] using reading

/-- The literal product lies between its first layer and that layer times
an explicit power of two. The upper error is supported at bases at most
the square root of the cutoff. -/
theorem literal_product_sandwich (m y : PTm k) (e : Fin k → ℕ)
    (hm : 1 ≤ termValue m e) (hy : 2 ≤ termValue y e) :
    let F := primeLayer (termValue m e) (termValue y e)
    let b := Nat.log 2 (termValue y e)
    let B := (b+1)*termValue m e*b*((termValue y e).sqrt+1)
    F ≤ termValue (literalProduct m y) e ∧ termValue (literalProduct m y) e ≤ F*2^B := by
  let M : Fm PTm k := le one m
  let Y : Fm PTm k := le two y
  let Γ := [M,Y]
  have ctx : ∀ φ ∈ Γ, naturalTerms.Holds φ e := by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact (holds_le _ _ e).2 (by simpa only [eval_succ,eval_zero] using hm)
    · have eq := List.mem_singleton.mp hφ
      subst φ
      exact (holds_le _ _ e).2 (by simpa only [eval_two] using hy)
  have hm' : Γ ⊢[PRAAx] le one m := Prf.hyp0
  have hy' : Γ ⊢[PRAAx] le two y := Prf.hyp1
  have split : termValue (literalProduct m y) e =
      primeLayer (termValue m e) (termValue y e) * termValue (higherLayers m y) e := by
    have h : termValue (literalProduct m y) e = termValue (firstLayer' m y * higherLayers m y) e :=
      naturalTerms_sound (prime_product_split m y hm' hy') e ctx
    simpa only [eval_mul,eval_first_layer] using h
  have pos := (holds_le _ _ e).1 (naturalTerms_sound (higher_layers_pos (Γ := Γ) m y) e ctx)
  have high := higher_layers_le m y hm' hy'
  have cap := le_trans high (nested_pw_le_dyadic (le_trans le_one_two hy') m (succ (isqrt y)))
  have h := (holds_le _ _ e).1 (naturalTerms_sound cap e ctx)
  simp only [eval_pw,eval_numeral,eval_mul,eval_succ,eval_blog,eval_isqrt] at h
  simp only [eval_succ,eval_zero] at pos
  dsimp only
  rw [split]
  exact ⟨Nat.le_mul_of_pos_right _ (by omega), Nat.mul_le_mul_left _ h⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralPrimeProductReading
