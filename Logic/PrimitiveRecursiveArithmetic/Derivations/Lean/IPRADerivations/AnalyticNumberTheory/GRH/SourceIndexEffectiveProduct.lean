import IPRADerivations.AnalyticNumberTheory.GRH.QuarticTaylorBudgets
import IPRADerivations.AnalyticNumberTheory.GRH.SourceIndexProduct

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
open SourceIndexArithmetic (supportBit)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceIndexEffectiveProduct
