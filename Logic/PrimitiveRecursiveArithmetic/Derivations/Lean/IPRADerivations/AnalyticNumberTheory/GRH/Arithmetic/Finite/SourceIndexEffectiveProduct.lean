import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.SourceIndexProduct

/-!
# The source index product with an arithmetic exponent cap

Both exponent inputs are evaluated from natural source data. A single
binary length is shared by all exceptional-prime exponents.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceIndexEffectiveProduct

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open QuarticTaylorBudgets (strictBinaryLength read_strictBinaryLength)
open StandardArithmetic (eval_mul eval_pw eval_two)
open SourceIndexArithmetic (supportBit read_support)
open StandardGaussianFiniteFolds (eval_numeral)
open SourceIndexProduct (levelExponent indexProduct read_level_exponent read_index_product)
open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ}

/-- The common natural numerator for all exceptional-prime caps. -/
def numerator (f a b dim : PTm k) : PTm k :=
  f * a * dim * pw (strictBinaryLength b) two

/-- The source index product evaluated entirely on natural inputs. -/
def effectiveProduct (N cutoff d q m f a b dim : PTm k) : PTm k :=
  indexProduct N cutoff d q m (numerator f a b dim) (levelExponent m f b dim)

theorem read_numerator (f a b dim : PTm k) (e : Fin k → ℕ) :
    termValue (numerator f a b dim) e =
      termValue f e * termValue a e * termValue dim e * (Nat.log 2 (termValue b e) + 1)^2 := by
  simp only [numerator, eval_mul, eval_pw, eval_two, read_strictBinaryLength, Nat.succ_eq_add_one]

/-- Read the effective cap on exactly the certified source support. -/
theorem read_effective_product (N cutoff d q m f a b dim : PTm k) (e : Fin k → ℕ) (S : Finset ℕ)
    (hCover : S ⊆ Finset.range (termValue N e + 1 + termValue cutoff e))
    (hPositive : ∀ p ∈ S, 0 < p)
    (hSupport : ∀ p < termValue N e + 1 + termValue cutoff e,
      termValue (supportBit (num p) N cutoff d q m) e = if p ∈ S then 1 else 0) :
    termValue (effectiveProduct N cutoff d q m f a b dim) e =
      ∏ p ∈ S, p ^ (if p = termValue N e then termValue m e * termValue f e * termValue b e * termValue dim e
        else termValue f e * termValue a e * termValue dim e * (Nat.log 2 (termValue b e) + 1)^2 / p) := by
  unfold effectiveProduct
  rw [read_index_product _ _ _ _ _ _ _ e S hCover hPositive hSupport, read_numerator, read_level_exponent]

/-- The natural model of the source's exceptional-prime and level support. -/
noncomputable def indexPrimes (N cutoff d q m : ℕ) (hd : Nat.Prime d) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1 + cutoff)).filter fun p ↦ p = N ∨
    p.Prime ∧ p < cutoff ∧ QuadraticCharacterReading.character d hd p = -1 ∧
      ¬m ∣ p - 1 ∧ ¬m ∣ p + 1 ∧
      ∃ U : (ZMod q)ˣ, (U : ZMod q) = -(p : ZMod q) ∧
        Odd (orderOf U) ∧ p ^ (orderOf U - 1) < m

/-- The full program reads the source prime product with only the
original field-unit premise at inert primes. -/
theorem read_effective_product_at_source_inputs (N cutoff d q m f a b dim : PTm k) (e : Fin k → ℕ)
    (hN : Nat.Prime (termValue N e)) (hd : Nat.Prime (termValue d e))
    (hq : 1 < termValue q e) (hm : 0 < termValue m e)
    (hUnit : ∀ p : ℕ, p.Prime →
      QuadraticCharacterReading.character (termValue d e) hd p = -1 →
      ∃ U : (ZMod (termValue q e))ˣ, (U : ZMod (termValue q e)) = -(p : ZMod (termValue q e))) :
    termValue (effectiveProduct N cutoff d q m f a b dim) e =
      ∏ p ∈ indexPrimes (termValue N e) (termValue cutoff e) (termValue d e) (termValue q e)
          (termValue m e) hd,
        p ^ (if p = termValue N e then termValue m e * termValue f e * termValue b e * termValue dim e
          else termValue f e * termValue a e * termValue dim e * (Nat.log 2 (termValue b e) + 1)^2 / p) := by
  classical
  let S := indexPrimes (termValue N e) (termValue cutoff e) (termValue d e) (termValue q e) (termValue m e) hd
  refine read_effective_product N cutoff d q m f a b dim e S (Finset.filter_subset _ _) ?_ ?_
  · intro p hp
    rcases (Finset.mem_filter.1 hp).2 with hLevel | hExceptional
    · exact hLevel ▸ hN.pos
    · exact hExceptional.1.pos
  · intro p hp
    have hRead := read_support (num p) N cutoff d q m e hd hq hm
      (by simpa only [eval_numeral] using hUnit p)
    rw [eval_numeral] at hRead
    by_cases hMem : p ∈ S
    · have hCondition := hMem
      simp only [S, indexPrimes, Finset.mem_filter, Finset.mem_range, hp, true_and] at hCondition
      rw [if_pos hCondition] at hRead
      simpa only [if_pos hMem] using hRead
    · have hCondition := hMem
      simp only [S, indexPrimes, Finset.mem_filter, Finset.mem_range, hp, true_and] at hCondition
      rw [if_neg hCondition] at hRead
      simpa only [if_neg hMem] using hRead

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceIndexEffectiveProduct
