import IPRADerivations.AnalyticNumberTheory.Sieve.QuadraticForms.SievePairCount

/-!
# The pair count bounds with their side conditions as indicator factors

Packet: `analytic-number-theory/prime_distribution_ipra`, `paper/sections/05_sieve.tex`, proof of `thm:finite-sieve`:
the estimate `eq:crt-count` is applied to every pair `(d, e)` of indices of the sieve weights and then summed.

`SievePairCount.pair_le` and `pair_ge` hold for `d, e ≥ 1` coprime to `q ≥ 1` and `gcd(a, q) = 1`. To sum them over
all pairs below a bound (where a monotonicity lemma for double sums needs the inequality at every index), the side
conditions are carried by the 0/1 factor

  `ind d e q a = [1 ≤ q] [gcd(a, q) = 1] [d ≥ 1] [gcd(d, q) = 1] [e ≥ 1] [gcd(e, q) = 1]`:

* `eqb_factor`, `sg_factor`, `one_factor`: an inequality `R A ≤ R B` under an extra hypothesis gives the inequality
  with the indicator of that hypothesis as a further factor, with no hypothesis;
* `pw_upper`: `ind · W · (q d e · K) ≤ ind · W · (gcd(d, e) X + q d e)` for every weight `W` and all terms;
* `pw_lower`: `ind · W · (gcd(d, e) X) ≤ ind · W · (q d e · K + q d e)`,

with `K = SieveCount.cnt X q (lc d e) a`. Where an indicator vanishes both sides are zero.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SievePairBound

open_ipra exports
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.SieveCount (cnt)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairCount (lc pair_le pair_ge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Indicator factors -/

private theorem indicator_factor {p p₀ : Fm PTm n} {i R A B : PTm n}
    (cases : Γ ⊢[PRAAx] p ⋎ p₀) (h₁ : (p :: Γ) ⊢[PRAAx] i ≐ one)
    (h₀ : (p₀ :: Γ) ⊢[PRAAx] i ≐ zero) (h : (p :: Γ) ⊢[PRAAx] le (R * A) (R * B)) :
    Γ ⊢[PRAAx] le ((i * R) * A) ((i * R) * B) := by
  refine .orE cases ?_ ?_
  · have e := (congrMul h₁ (.eqRefl R)).eqTrans (one_mul R)
    exact le_congr (congrMul e.eqSymm (.eqRefl A)) (congrMul e.eqSymm (.eqRefl B)) h
  · have z := zero_mul_l h₀ R
    exact le_congr (zero_mul_l z A).eqSymm (zero_mul_l z B).eqSymm (le_refl zero)

/-- An inequality under the hypothesis `s = t` holds outright with the factor `[s = t]`. -/
theorem eqb_factor {s t R A B : PTm n} (h : ((s ≐ t) :: Γ) ⊢[PRAAx] le (R * A) (R * B)) :
    Γ ⊢[PRAAx] le ((eqb s t * R) * A) ((eqb s t * R) * B) :=
  indicator_factor (eq_or_ne s t) (eqb_of_eq Prf.hyp0) (eqb_of_ne Prf.hyp0) h

/-- An inequality under the hypothesis `d ≥ 1` holds outright with the factor `[d ≥ 1]`. -/
theorem sg_factor {d R A B : PTm n} (h : ((d ≐ succ (pred d)) :: Γ) ⊢[PRAAx] le (R * A) (R * B)) :
    Γ ⊢[PRAAx] le ((sg d * R) * A) ((sg d * R) * B) :=
  indicator_factor (Prf.orE (zero_or_succ d) (.orI₂ Prf.hyp0) (.orI₁ Prf.hyp0)) (sg_pos Prf.hyp0)
    ((congrSg Prf.hyp0).eqTrans sg_zero) h

theorem one_factor {A B : PTm n} (h : Γ ⊢[PRAAx] le A B) : Γ ⊢[PRAAx] le (one * A) (one * B) :=
  le_congr (one_mul A).eqSymm (one_mul B).eqSymm h

/-! ## The pair bounds -/

/-- `[1 ≤ q] [gcd(a, q) = 1] [d ≥ 1] [gcd(d, q) = 1] [e ≥ 1] [gcd(e, q) = 1]`. -/
abbrev ind (d e q a : PTm n) : PTm n :=
  eqb (monus one q) zero * (eqb (gcd a q) one * (sg d * (eqb (gcd d q) one * (sg e * (eqb (gcd e q) one * one)))))

/-- The pair indicator discharges the positivity and coprimality hypotheses of a weighted inequality. -/
theorem le_with_indicator {W d e q a A B : PTm n}
    (h : ∀ {Δ : List (Fm PTm n)},
      (Δ ⊢[PRAAx] d ≐ succ (pred d)) → (Δ ⊢[PRAAx] e ≐ succ (pred e)) →
      (Δ ⊢[PRAAx] le one q) → (Δ ⊢[PRAAx] gcd d q ≐ one) → (Δ ⊢[PRAAx] gcd e q ≐ one) →
      (Δ ⊢[PRAAx] gcd a q ≐ one) → (Δ ⊢[PRAAx] le A B)) :
    Γ ⊢[PRAAx] le (ind d e q a * (W * A)) (ind d e q a * (W * B)) := by
  refine eqb_factor (eqb_factor (sg_factor (eqb_factor (sg_factor (eqb_factor
    (one_factor (le_mul_mono (le_refl W) (h ?_ ?_ ?_ ?_ ?_ ?_))))))))
  all_goals exact .hyp (by simp [le])

/-- The pair indicator also discharges the same hypotheses of a weighted equation. -/
theorem eq_with_indicator {W d e q a A B : PTm n}
    (h : ∀ {Δ : List (Fm PTm n)},
      (Δ ⊢[PRAAx] d ≐ succ (pred d)) → (Δ ⊢[PRAAx] e ≐ succ (pred e)) →
      (Δ ⊢[PRAAx] le one q) → (Δ ⊢[PRAAx] gcd d q ≐ one) → (Δ ⊢[PRAAx] gcd e q ≐ one) →
      (Δ ⊢[PRAAx] gcd a q ≐ one) → (Δ ⊢[PRAAx] A ≐ B)) :
    Γ ⊢[PRAAx] ind d e q a * (W * A) ≐ ind d e q a * (W * B) :=
  le_antisymm
    (le_with_indicator fun hd he hq hdq heq ha => le_congr (.eqRefl A) (h hd he hq hdq heq ha) (le_refl A))
    (le_with_indicator fun hd he hq hdq heq ha => le_congr (h hd he hq hdq heq ha) (.eqRefl A) (le_refl A))

/-- `ind · W · (q d e · K) ≤ ind · W · (gcd(d, e) X + q d e)`. -/
theorem pw_upper (W d e q a X : PTm n) :
    Γ ⊢[PRAAx] le (ind d e q a * (W * (q * (d * e) * cnt X q (lc d e) a)))
      (ind d e q a * (W * (gcd d e * X + q * (d * e)))) :=
  le_with_indicator (fun hd he hq hdq heq ha => pair_le X hd he hq hdq heq ha)

/-- `ind · W · (gcd(d, e) X) ≤ ind · W · (q d e · K + q d e)`. -/
theorem pw_lower (W d e q a X : PTm n) :
    Γ ⊢[PRAAx] le (ind d e q a * (W * (gcd d e * X)))
      (ind d e q a * (W * (q * (d * e) * cnt X q (lc d e) a + q * (d * e)))) :=
  le_with_indicator (fun hd he hq hdq heq ha => pair_ge X hd he hq hdq heq ha)

end LeanProofs.IPRA.AnalyticNumberTheory.SievePairBound
