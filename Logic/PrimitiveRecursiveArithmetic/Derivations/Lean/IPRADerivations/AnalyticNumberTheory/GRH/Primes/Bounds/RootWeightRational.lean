import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared

/-!
# Representation independence of the root weights

The admissibility tests for exponents `a/b` and `c/d` agree if `a*d = c*b`
and both denominators are positive. Raising the two tests to powers `d`
and `b` yields the same integer inequality. Their actual dyadic weights
are consequently equal at every index and precision.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem raised_term (j n a b d : PTm k) :
    Γ ⊢[PRAAx] pw (pw j b * pw n a) d ≐ pw j (b * d) * pw n (a * d) :=
  (pw_mul_bases _ _ _).eqTrans (congrMul (pw_pow j b d) (pw_pow n a d))

private theorem raised_bound (K b d : PTm k) :
    Γ ⊢[PRAAx] pw (pw two (K * b)) d ≐ pw two ((K * b) * d) :=
  pw_pow _ _ _

private theorem root_test_transport (K j n : PTm k) {a b c d : PTm k}
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] a * d ≐ c * b)
    (test : Γ ⊢[PRAAx] le (pw j b * pw n a) (pw two (K * b))) :
    Γ ⊢[PRAAx] le (pw j d * pw n c) (pw two (K * d)) := by
  have terms : Γ ⊢[PRAAx] pw (pw j b * pw n a) d ≐ pw (pw j d * pw n c) b :=
    (raised_term j n a b d).eqTrans ((congrMul (congrAp2 powF (mul_comm b d) (.eqRefl j))
      (congrAp2 powF h (.eqRefl n))).eqTrans (raised_term j n c d b).eqSymm)
  have bounds : Γ ⊢[PRAAx] pw (pw two (K * b)) d ≐ pw (pw two (K * d)) b :=
    (raised_bound K b d).eqTrans ((congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (raised_bound K d b).eqSymm)
  have exp := Common.pos_of_one_le hb
  exact PowerCleared.pw_le_cancel (le_congr (terms.eqTrans (congrAp2 powF exp (.eqRefl _)))
    (bounds.eqTrans (congrAp2 powF exp (.eqRefl _))) (pw_le_pw d test))

/-- The cleared integer tests agree for equivalent positive-denominator fractions. -/
theorem rw_equivalent_tests (K j n : PTm k) {a b c d : PTm k}
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] a * d ≐ c * b) :
    Γ ⊢[PRAAx] (le (pw j b * pw n a) (pw two (K * b)) ⟶ le (pw j d * pw n c) (pw two (K * d))) ⋏
      (le (pw j d * pw n c) (pw two (K * d)) ⟶ le (pw j b * pw n a) (pw two (K * b))) :=
  .andI (.impI (root_test_transport K j n hb.wk h.wk Prf.hyp0))
    (.impI (root_test_transport K j n hd.wk h.eqSymm.wk Prf.hyp0))

/-- The actual weights depend only on the represented rational exponent. -/
theorem rw_equivalent_exponents (K n : PTm k) {a b c d : PTm k}
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] a * d ≐ c * b) :
    Γ ⊢[PRAAx] rootWeight K a b n ≐ rootWeight K c d n := by
  let w := rootWeight K c d n
  refine rw_unique K a b n (rw_le K c d n) (root_test_transport K w n hd h.eqSymm (rw_spec_le K c d n hd)) ?_
  refine .impI ?_
  have bad := rw_spec_gt (Γ := lt w (pw two K) :: Γ) K c d n Prf.hyp0
  refine .orE (lt_or_le (pw two (K * b)) (pw (succ w) b * pw n a)) Prf.hyp0 ?_
  exact le_lt_absurd _ (root_test_transport K (succ w) n hb.wk.wk h.wk.wk Prf.hyp0) bad.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
