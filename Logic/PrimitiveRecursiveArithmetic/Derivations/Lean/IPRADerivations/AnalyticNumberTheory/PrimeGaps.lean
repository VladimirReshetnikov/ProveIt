import IPRADerivations.AnalyticNumberTheory.PrimeRank

/-!
# Arbitrarily long runs of composite numbers

Packet: `analytic-number-theory/prime-counting-ipra`, `sections/foundations.tex`, after the Theorem "Rank and
inverse rank": "Arbitrarily long constant stretches also have PR witnesses ... each integer `(s + 2)! + j` for
`2 ≤ j ≤ s + 2` is composite".

* `prime_no_divisor`: a prime has no divisor `d` with `2 ≤ d < p`;
* **`composite_run`**: `N! + j` is not prime for `2 ≤ j ≤ N` (it is divisible by `j`, and `j < N! + j`);
* `gap_step`: `π(N! + t + 2) = π(N! + t + 1)` for `t + 2 ≤ N`;
* **`pc_run`**: `π(N! + t + 1) = π(N! + 1)` for `t + 1 ≤ N`: the prime count is constant on
  `[N! + 1, N! + N]`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeGaps

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime dvd_fact fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeRank (pc pc_succ congrPc succ_le_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.PiTheta (piB inst2_piB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A prime has no divisor `d` with `2 ≤ d < p`. -/
theorem prime_no_divisor {p d : PTm n} (hp : Γ ⊢[PRAAx] prime p) (h2 : Γ ⊢[PRAAx] le two d)
    (hlt : Γ ⊢[PRAAx] lt d p) : Γ ⊢[PRAAx] neg (dvd d p) :=
  .impI (lt_irrefl d _ (le_congr (.eqRefl _) (prime_eq_of_dvd hp.wk h2.wk Prf.hyp0).eqSymm hlt.wk))

theorem lt_add_pos {f j : PTm n} (fp : Γ ⊢[PRAAx] f ≐ succ (pred f)) : Γ ⊢[PRAAx] lt j (f + j) :=
  le_congr ((succ_add zero j).eqTrans (congrSucc (zero_add j))) (.eqRefl _)
    (add_le_add_right j (Common.one_le_of_pos fp))

/-- `N! + j` is not prime for `2 ≤ j ≤ N`. -/
theorem composite_run {N j : PTm n} (h2 : Γ ⊢[PRAAx] le two j) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] isP (fact N + j) ≐ zero := by
  have hj1 := p_pos h2
  have df : Γ ⊢[PRAAx] dvd j (fact N) := dvd_congr_left hj1.eqSymm (dvd_fact (le_congr hj1 (.eqRefl _) hj))
  have dj : Γ ⊢[PRAAx] dvd j j := dvd_congr_left hj1.eqSymm (dvd_congr hj1.eqSymm (dvd_self (pred j)))
  have dN : Γ ⊢[PRAAx] dvd j (fact N + j) := dvd_add' hj1 df dj
  have hlt : Γ ⊢[PRAAx] lt j (fact N + j) := lt_add_pos (fact_pos N)
  refine .orE (isP_01 (fact N + j)) Prf.hyp0 ?_
  have hp := prime_of_isP (Γ := (isP (fact N + j) ≐ one) :: Γ) Prf.hyp0
  exact .botE _ (.impE (prime_no_divisor hp h2.wk hlt.wk) dN.wk)

theorem two_le_ss (t : PTm n) : Γ ⊢[PRAAx] le two (succ (succ t)) :=
  le_of_eq_add (d := t) (by ipra_ring)

/-- `π(N! + t + 2) = π(N! + t + 1)` for `t + 2 ≤ N`. -/
theorem gap_step {N t : PTm n} (h : Γ ⊢[PRAAx] le (succ (succ t)) N) :
    Γ ⊢[PRAAx] pc (fact N + succ (succ t)) ≐ pc (fact N + succ t) := by
  have es : Γ ⊢[PRAAx] fact N + succ (succ t) ≐ succ (fact N + succ t) := add_succ _ _
  have z : Γ ⊢[PRAAx] isP (succ (fact N + succ t)) ≐ zero :=
    (congrIsP es.eqSymm).eqTrans (composite_run (two_le_ss t) h)
  exact (congrPc es).eqTrans ((pc_succ _).eqTrans ((congrAdd (.eqRefl _) z).eqTrans (add_zero _)))

/-- The increase in the prime count over `(u, u + j]` is the offset sum of the primality bits. -/
theorem pc_interval (u j : PTm n) :
    Γ ⊢[PRAAx] pc (u + j) ≐ pc u + ap2 (sumF (offB piB)) j (pairT (succ u) zero) :=
  (congrAp2 (sumF piB) (succ_add u j).eqSymm (.eqRefl _)).eqTrans (sum_split piB (succ u) j zero)

/-- Variables: `0 = t`, `1 = N`. -/
abbrev runF : Fm PTm 2 :=
  le (succ (var 0)) (var 1) ⟶ (pc (fact (var 1) + succ (var 0)) ≐ pc (fact (var 1) + one))

/-- The prime count is constant on `[N! + 1, N! + N]`: `π(N! + t + 1) = π(N! + 1)` for `t + 1 ≤ N`. -/
theorem pc_run {N t : PTm n} (h : Γ ⊢[PRAAx] le (succ t) N) :
    Γ ⊢[PRAAx] pc (fact N + succ t) ≐ pc (fact N + one) := by
  have h' : (Γ.map Fm.shift) ⊢[PRAAx] le (succ (Syn.shift t)) (Syn.shift N) := by
    simpa [Syn.shift] using Order.shift_le h
  have z : Γ ⊢[PRAAx] ap2 (sumF (offB piB)) t (pairT (succ (fact N + one)) zero) ≐ zero := by
    refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
    have hs : Syn.shift (pairT (succ (fact N + one)) zero) =
        pairT (succ (fact (Syn.shift N) + one)) zero := by simp [Syn.shift]
    rw [hs, inst2_offB, inst2_piB]
    refine (congrIsP (congrAdd (fst_pair _ _) (.eqRefl _))).eqTrans ?_
    refine Prf.eqTrans ?_ (composite_run (two_le_ss (var 0)) (le_trans (succ_le_succ Prf.hyp0) h'.wk))
    exact congrIsP (by ipra_ring)
  exact (congrPc (by ipra_ring)).eqTrans
    ((pc_interval (fact N + one) t).eqTrans ((congrAdd (.eqRefl _) z).eqTrans (add_zero _)))

theorem run_open : ([] : List (Fm PTm 2)) ⊢[PRAAx] runF := .impI (pc_run Prf.hyp0)

/-! ## The increments of the prime count -/

/-- `π(u + j) ≤ π(u) + j`: with `PrimeRank.pc_mono`, `0 ≤ π(v) − π(u) ≤ v − u` for `u ≤ v`. -/
theorem pc_lipschitz (u j : PTm n) : Γ ⊢[PRAAx] le (pc (u + j)) (pc u + j) := by
  refine le_congr (pc_interval u j).eqSymm (congrAdd (.eqRefl _) (sum_one_body j zero)) ?_
  refine add_le_add₂ (le_refl _) (sum_le_params _ _ _ _ _ (.allI (.impI ?_)))
  rw [inst2_offB, inst2_piB, Mobius.one_inst]
  let i : PTm (n + 1) := fstT (Syn.shift (pairT (succ u) zero)) + var 0
  refine .orE (isP_01 i) ?_ ?_
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le one)
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl one)

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeGaps
