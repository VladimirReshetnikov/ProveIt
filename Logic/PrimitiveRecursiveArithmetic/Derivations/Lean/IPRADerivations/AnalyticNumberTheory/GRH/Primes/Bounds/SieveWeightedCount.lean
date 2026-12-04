import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.SievePrimeProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.Harmonic
import IPRADerivations.AnalyticNumberTheory.Primes.Progressions.BrunElementary

/-!
# A dyadic bound for the weighted progression count

Use the finite sieve with `z = 2^(b(x) / 8)`, where `b` is the compiled binary
logarithm and division is natural quotient. For `x ≥ 16` and `1 ≤ r ≤ ⌊√x⌋`,
its count of primes `p ≤ x` congruent to `1` modulo `r` satisfies
`φ(r) · (b(x) + 1) · π(x; r, 1) ≤ 25x` in the object calculus.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.DenominatorBound (Hz hzB inst2_hz finite_sieve_second)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev sieveIndex (x : PTm k) : PTm k := quo (blog x) (num 8)

/-- The sieve cutoff `2^⌊b(x)/8⌋`. -/
abbrev sieveDyadicCutoff (x : PTm k) : PTm k := pw (num 2) (sieveIndex x)

private theorem log_div_eight (x : PTm k) :
    Γ ⊢[PRAAx] (blog x ≐ num 8 * sieveIndex x + rem (blog x) (num 8)) ⋏ lt (rem (blog x) (num 8)) (num 8) :=
  div_mod_at (c := num 7) (.eqRefl _)

private theorem log_length_le (x : PTm k) : Γ ⊢[PRAAx] le (succ (blog x)) (num 8 * succ (sieveIndex x)) := by
  have division := log_div_eight (Γ := Γ) x
  exact le_congr ((congrSucc division.andE₁).eqTrans (add_succ _ _).eqSymm).eqSymm
    (mul_succ (num 8) (sieveIndex x)).eqSymm (add_le_add_left _ division.andE₂)

private theorem cutoff_positive (x : PTm k) : Γ ⊢[PRAAx] le (succ zero) (sieveDyadicCutoff x) :=
  pw_one_le le_one_two _

private theorem log_length_le_cutoff (x : PTm k) :
    Γ ⊢[PRAAx] le (succ (blog x)) (num 8 * sieveDyadicCutoff x) := by
  exact le_trans (log_length_le x)
    (mul_le_mul_left _ (AnalyticNumberTheory.BrunElementary.succ_le_two_pow (sieveIndex x)))

private theorem cutoff_pow_eight {x : PTm k} (hx : Γ ⊢[PRAAx] le (succ zero) x) :
    Γ ⊢[PRAAx] le (pw (sieveDyadicCutoff x) (num 8)) x := by
  have exponent := le_congr (mul_comm (num 8) (sieveIndex x)) (.eqRefl _)
    (le_of_eq_add (log_div_eight (Γ := Γ) x).andE₁)
  exact le_trans (le_congr (pw_pow (num 2) (sieveIndex x) (num 8)).eqSymm (.eqRefl _)
    (pw_le_pw_exp le_one_two exponent)) (blog_le_of_succ (Common.pos_of_one_le hx))

/-- The two harmonic sum bodies differ only by the zero term at divisor zero. -/
private theorem hz_eq_harmonic (z F : PTm k) : Γ ⊢[PRAAx] Hz F (succ z) ≐ AnalyticNumberTheory.Harmonic.S z F := by
  have initial : Γ ⊢[PRAAx] inst2 hzB zero F ≐ zero := by
    rw [inst2_hz]
    exact mul_eq_zero_of_left sg_zero
  have tail : Γ ⊢[PRAAx] ap2 (sumF (shiftBody hzB)) z F ≐ AnalyticNumberTheory.Harmonic.S z F := by
    refine sum_congr_bounded (shiftBody hzB) AnalyticNumberTheory.Harmonic.hB F F z (.allI (.impI ?_))
    rw [inst2_shiftBody, inst2_hz, AnalyticNumberTheory.Harmonic.inst2_h]
    exact mul_eq_of_left_one (sg_succ _)
  exact (sum_shift hzB z F).eqTrans ((congrAdd initial tail).eqTrans (zero_add _))

private theorem harmonic_normalization (x : PTm k) :
    Γ ⊢[PRAAx] le (succ (blog x) * fact (sieveDyadicCutoff x))
      (num 16 * Hz (fact (sieveDyadicCutoff x)) (succ (sieveDyadicCutoff x))) := by
  let z := sieveDyadicCutoff x
  let D := fact z
  let H := Hz D (succ z)
  have zpos := Common.pos_of_one_le (cutoff_positive (Γ := Γ) x)
  have hdiv : Γ ⊢[PRAAx] dvd z D := dvd_congr_left zpos.eqSymm
    (AnalyticNumberTheory.Primes.dvd_fact (le_congr zpos (.eqRefl _) (le_refl z)))
  have lower : Γ ⊢[PRAAx] le ((num 2 + sieveIndex x) * D) (num 2 * H) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) (hz_eq_harmonic z D).eqSymm)
      (AnalyticNumberTheory.Harmonic.dyadic hdiv)
  have width := log_length_le (Γ := Γ) x
  change Γ ⊢[PRAAx] le (succ (blog x) * D) (num 16 * H)
  ipra_le 8 * sl lower + 𝔞 D * sl width + 8 * 𝔞 D

private theorem normalized_count {x r z : PTm k} (hr : Γ ⊢[PRAAx] le (succ zero) r)
    (hz : Γ ⊢[PRAAx] le (succ zero) z)
    (hH : Γ ⊢[PRAAx] le (succ (blog x) * fact z) (num 16 * Hz (fact z) (succ z))) :
    Γ ⊢[PRAAx] le (phi r * succ (blog x) * sieveAPCount x r z)
      (num 16 * succ x + phi r * succ (blog x) * (z * z + z)) := by
  let D := fact z
  let H := Hz D (succ z)
  let count := phi r * sieveAPCount x r z
  let error := phi r * (z * z + z)
  have sieve : Γ ⊢[PRAAx] le ((phi r * H) * sieveAPCount x r z)
      (succ x * D + (phi r * H) * (z * z + z)) := finite_sieve_second hr (gcd_one_left r) hz
  have scaled : Γ ⊢[PRAAx] le ((num 16 * H) * count) (num 16 * succ x * D + (num 16 * H) * error) :=
    le_congr (by dsimp [count]; ipra_ring) (by dsimp [error]; ipra_ring) (mul_le_mul_left (num 16) sieve)
  have reduced := AnalyticNumberTheory.DenominatorBound.transfer hH scaled
  refine Common.mul_cancel_le (c := D) (Common.one_le_of_pos (AnalyticNumberTheory.Primes.fact_pos z)) ?_
  exact le_congr (by dsimp [count, D]; ipra_ring) (by dsimp [error, D]; ipra_ring) reduced

private theorem cutoff_pow_six {x : PTm k} (hx : Γ ⊢[PRAAx] le (num 16) x) :
    Γ ⊢[PRAAx] le (num 4 * pw (sieveDyadicCutoff x) (num 6)) x := by
  let z := sieveDyadicCutoff x
  have h8 := cutoff_pow_eight (le_trans (by ipra_le 15) hx)
  have h1 := cutoff_positive (Γ := Γ) x
  change Γ ⊢[PRAAx] le (num 4 * pw z (num 6)) x
  refine .orE (lt_or_le z (num 2)) ?_ ?_
  · have h : (lt z (num 2) :: Γ) ⊢[PRAAx] lt z (num 2) := Prf.hyp0
    have ez := le_antisymm (Order.le_of_lt_succ h) h1.wk
    have p := (congrAp2 powF (.eqRefl (num 6)) ez).eqTrans (pw_base_one _)
    exact le_congr ((congrMul (.eqRefl _) p).eqTrans (Common.mul_one_right _)).eqSymm (.eqRefl _)
      (le_trans (by ipra_le 12) hx.wk)
  · have h : (le (num 2) z :: Γ) ⊢[PRAAx] le (num 2) z := Prf.hyp0
    have square : (le (num 2) z :: Γ) ⊢[PRAAx] le (num 4) (pw z (num 2)) :=
      le_congr (by ipra_ring) (pw_two_eq z).eqSymm (Common.mul_le_mul h h)
    have split : (le (num 2) z :: Γ) ⊢[PRAAx] pw z (num 8) ≐ pw z (num 2) * pw z (num 6) :=
      (congrAp2 powF (by ipra_ring) (.eqRefl z)).eqTrans (pw_add z (num 2) (num 6))
    exact le_trans (le_congr (.eqRefl _) split.eqSymm (mul_le_mul_right _ square)) h8.wk

private theorem cutoff_root_product_le {x : PTm k} (hx : Γ ⊢[PRAAx] le (num 16) x) :
    Γ ⊢[PRAAx] le (num 2 * (isqrt x * pw (sieveDyadicCutoff x) (num 3))) x := by
  let z := sieveDyadicCutoff x
  have power : Γ ⊢[PRAAx] pw z (num 3) * pw z (num 3) ≐ pw z (num 6) :=
    (pw_add z (num 3) (num 3)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl z))
  have expand := congrMul (.eqRefl (isqrt x * isqrt x)) (congrMul (.eqRefl (num 4)) power.eqSymm)
  refine Common.le_of_sq_le (le_congr (expand.eqTrans ?_) (.eqRefl _)
    (Common.mul_le_mul (isqrt_le x) (cutoff_pow_six hx)))
  change Γ ⊢[PRAAx] (isqrt x * isqrt x) * (num 4 * (pw z (num 3) * pw z (num 3))) ≐
    (num 2 * (isqrt x * pw z (num 3))) * (num 2 * (isqrt x * pw z (num 3)))
  ipra_ring

private theorem sieve_error_le {x r : PTm k} (hx : Γ ⊢[PRAAx] le (num 16) x)
    (hr : Γ ⊢[PRAAx] le (succ zero) r) (hrx : Γ ⊢[PRAAx] le r (isqrt x)) :
    Γ ⊢[PRAAx] le (phi r * succ (blog x) * (sieveDyadicCutoff x * sieveDyadicCutoff x + sieveDyadicCutoff x))
      (num 8 * x) := by
  let z := sieveDyadicCutoff x
  have hphi := le_trans (AnalyticNumberTheory.SieveWeightFacts.phi_le (Common.pos_of_one_le hr)) hrx
  have hz := cutoff_positive (Γ := Γ) x
  have hB : Γ ⊢[PRAAx] le (z * z + z) (num 2 * (z * z)) := by
    ipra_le 𝔞 z * sl hz
  have scaled : Γ ⊢[PRAAx] le (phi r * succ (blog x) * (z * z + z))
      (isqrt x * (num 8 * z) * (num 2 * (z * z))) :=
    Common.mul_le_mul (Common.mul_le_mul hphi (log_length_le_cutoff x)) hB
  have reorder : Γ ⊢[PRAAx] isqrt x * (num 8 * z) * (num 2 * (z * z)) ≐
      num 8 * (num 2 * (isqrt x * (z * z * z))) := by ipra_ring
  exact le_trans (le_congr (.eqRefl _) (reorder.eqTrans
    (congrMul (.eqRefl _) (congrMul (.eqRefl _) (congrMul (.eqRefl _) (pw_three_eq z).eqSymm)))) scaled)
    (mul_le_mul_left (num 8) (cutoff_root_product_le hx))

/-- The weighted count of primes in `1 mod r` up to `x` is at most `25x`. -/
theorem sieve_ap_count_weighted_le {x r : PTm k} (hx : Γ ⊢[PRAAx] le (num 16) x)
    (hr : Γ ⊢[PRAAx] le (succ zero) r) (hrx : Γ ⊢[PRAAx] le r (isqrt x)) :
    Γ ⊢[PRAAx] le (phi r * succ (blog x) * sieveAPCount x r (sieveDyadicCutoff x)) (num 25 * x) := by
  have count := normalized_count hr (cutoff_positive x) (harmonic_normalization x)
  have main : Γ ⊢[PRAAx] le (num 16 * succ x) (num 17 * x) := by ipra_le sl hx
  exact le_trans count (le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add main (sieve_error_le hx hr hrx)))


/-- The totient-weighted progression product is at most `2^(25x)`. -/
theorem ap_prod_totient_le_sieve {x r : PTm k} (hx : Γ ⊢[PRAAx] le (num 16) x)
    (hr : Γ ⊢[PRAAx] le (succ zero) r) (hrx : Γ ⊢[PRAAx] le r (isqrt x)) :
    Γ ⊢[PRAAx] le (pw (apProd x r) (phi r)) (pw (num 2) (num 25 * x)) := by
  have product := ap_prod_le_sieve_count x (sieveDyadicCutoff x) hr
  have raised := le_congr (.eqRefl _) (pw_pow (num 2) _ (phi r)) (pw_le_pw (phi r) product)
  exact le_trans raised (pw_le_pw_exp le_one_two
    (le_congr (by ipra_ring) (.eqRefl _) (sieve_ap_count_weighted_le hx hr hrx)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
