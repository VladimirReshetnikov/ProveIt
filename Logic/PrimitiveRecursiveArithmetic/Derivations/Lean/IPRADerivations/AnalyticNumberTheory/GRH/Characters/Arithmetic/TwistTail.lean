import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.EvaluatorTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.MeanZeroBridge
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistVector

/-!
# GRH in iPRA, step 71: the tail of the weighted twisted series

The auxiliary twist of the translation report (`chapters/disks.tex`, `dsk:group-twist`) states that "all tails at
real `u` are bounded by `Q d N^(−u)`". This module derives the finite, rational-weight form for the twisted real
character `κ·χ₀` modulo `d · Q` (`RealCharClosure.quadTwistP`/`quadTwistM`, parameter
`quadTwistPar d Q = ⟨⟨d, d⟩, ⟨Q, Q⟩⟩`; `d` an odd prime, `Q ≥ 1`, `gcd(Q, d) = 1`), mirroring the quadratic results
`quad_tail`, `quad_series_cauchy`, `quad_eval_cauchy` of `GRH/Evaluators/Shared/EvaluatorTail` (step 67), with the evaluator weights
`w_n = ⌊2^k n^(−a/b)⌋` (`EvaluatorTail.rwG`).

**Results** (in the order of the targets).

1. `twist_mean`: the two parts of the twisted character have equal sums over a period,
   `Σ_{c<dQ} twistP(c) = Σ_{c<dQ} twistM(c)` (`MeanZeroBridge.twist_sumP`/`twist_sumM`: both are
   `(Σ_{b<d} quad^±(b, d)) · Σ_{g<Q} prinP(g, Q)`, and `quad_orth` equates the first factors).
2. `twist_tail`: `EvaluatorTail.window_tail` at `q = d Q`, `t = quadTwistPar d Q` (bound `twist_bound`, mean zero
   from 1, `d Q ≥ 1` by `Common.pos_mul`, antitone weights `rwG_anti`):
   `|Σ_{i≤L} twist(s + i) w_{s+i}| ≤ 2 (d Q) w_s` as the distance of the two parts. `twist_tail_at` reads the
   summand `twist^±((s + i) mod dQ) · w_{s+i}`; `twist_tail_atP`, `twist_tail_atM` drop the reduction modulo
   `d Q` (`ttl_twistP_rem`, `ttl_twistM_rem`: `(c mod dQ) mod d = c mod d`, `(c mod dQ) mod Q = c mod Q`,
   `RealCharClosure.rcc_rem_rem`).
3. `twist_series_cauchy`: the series is the one the principal evaluation of the twisted vector produces
   (`TwistVector.tw_eval_principal_pos/neg`): `S^±(N) = Σ_{n<N} tabMassB (twWB rwG quad^±)` at
   `⟨Q, ⟨⟨k, ⟨a, b⟩⟩, ⟨d, d⟩⟩⟩`, whose summand is `w_{n+1} · twist^±(n + 1)` (`tw_series_twistP/M`; the unit
   factor modulo `Q` is already inside `quadTwistP`, so nothing is absorbed). For `N ≤ M`,
   `|(S⁺(M) + S⁻(N)) − (S⁻(M) + S⁺(N))| ≤ 2 (d Q) · w_{N+1}`. The tail `Σ_{N≤n<M}` is cut off by `sum_split`, its
   summand is re-indexed `(N + i) + 1 = (N + 1) + i` and reduced modulo `d Q` (`ttl_ser_tail_pt`,
   `ttl_ser_tail_sum`), so target 2 at `s = N + 1` applies (an empty tail is `0`, `ttl_twist_tail_le`); the common
   head cancels (`EvaluatorTail.etl_absd_cancel`).
4. `twist_eval_cauchy`: the same through the evaluations `evP`, `evM` of the twisted vector
   `(twTabPB rwG, twTabMB rwG)` at the principal character modulo `Q` (`gaUnitB`, `0`, `t = Q`), at
   `twPar N Q ⟨k, ⟨a, b⟩⟩ d` and `twPar M Q ⟨k, ⟨a, b⟩⟩ d`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_le le_absd_l le_absd_r)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Target 1: the twisted character has mean zero -/

/-- **Target 1**: `Σ_{c<dQ} twistP(c) = Σ_{c<dQ} twistM(c)` for an odd prime `d`, `Q ≥ 1`, `gcd(Q, d) = 1`. -/
theorem twist_mean {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF quadTwistP) (d * Q) (quadTwistPar d Q) ≐
      ap2 (sumF quadTwistM) (d * Q) (quadTwistPar d Q) := by
  have sP : Γ ⊢[PRAAx] ap2 (sumF quadTwistP) (d * Q) (quadTwistPar d Q) ≐
      ap2 (sumF quadP) d d * ap2 (sumF prinP) Q Q :=
    twist_sumP hp hQ hc
  have sM : Γ ⊢[PRAAx] ap2 (sumF quadTwistM) (d * Q) (quadTwistPar d Q) ≐
      ap2 (sumF quadM) d d * ap2 (sumF prinP) Q Q :=
    twist_sumM hp hQ hc
  have e : Γ ⊢[PRAAx] ap2 (sumF quadP) d d * ap2 (sumF prinP) Q Q ≐
      ap2 (sumF quadM) d d * ap2 (sumF prinP) Q Q :=
    congrMul (quad_orth hp hodd) (.eqRefl _)
  exact sP.eqTrans (e.eqTrans sM.eqSymm)

/-! ## The twisted character is read modulo `d` and modulo `Q` -/

/-- `twistP(c mod dQ) = twistP(c)` for `d, Q ≥ 1`. -/
theorem ttl_twistP_rem {d Q : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (c : PTm k) :
    Γ ⊢[PRAAx] inst2 quadTwistP (rem c (d * Q)) (quadTwistPar d Q) ≐ inst2 quadTwistP c (quadTwistPar d Q) := by
  have rd : Γ ⊢[PRAAx] rem (rem c (d * Q)) d ≐ rem c d := rcc_rem_rem (q := d * Q) hd hQ (.eqRefl _) c
  have rQ : Γ ⊢[PRAAx] rem (rem c (d * Q)) Q ≐ rem c Q := rcc_rem_rem (q := d * Q) hQ hd (mul_comm d Q) c
  have e : Γ ⊢[PRAAx] inst2 quadP (rem (rem c (d * Q)) d) d * inst2 prinP (rem (rem c (d * Q)) Q) Q ≐
      inst2 quadP (rem c d) d * inst2 prinP (rem c Q) Q :=
    congrMul (congrInst2 quadP rd (.eqRefl d)) (congrInst2 prinP rQ (.eqRefl Q))
  exact (tw_twistP_at (rem c (d * Q)) d Q).eqTrans (e.eqTrans (tw_twistP_at c d Q).eqSymm)

/-- `twistM(c mod dQ) = twistM(c)` for `d, Q ≥ 1`. -/
theorem ttl_twistM_rem {d Q : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (c : PTm k) :
    Γ ⊢[PRAAx] inst2 quadTwistM (rem c (d * Q)) (quadTwistPar d Q) ≐ inst2 quadTwistM c (quadTwistPar d Q) := by
  have rd : Γ ⊢[PRAAx] rem (rem c (d * Q)) d ≐ rem c d := rcc_rem_rem (q := d * Q) hd hQ (.eqRefl _) c
  have rQ : Γ ⊢[PRAAx] rem (rem c (d * Q)) Q ≐ rem c Q := rcc_rem_rem (q := d * Q) hQ hd (mul_comm d Q) c
  have e : Γ ⊢[PRAAx] inst2 quadM (rem (rem c (d * Q)) d) d * inst2 prinP (rem (rem c (d * Q)) Q) Q ≐
      inst2 quadM (rem c d) d * inst2 prinP (rem c Q) Q :=
    congrMul (congrInst2 quadM rd (.eqRefl d)) (congrInst2 prinP rQ (.eqRefl Q))
  exact (tw_twistM_at (rem c (d * Q)) d Q).eqTrans (e.eqTrans (tw_twistM_at c d Q).eqSymm)

/-! ## Target 2: the twisted window tail -/

/-- The summand of the twisted window: `twist((s + i) mod dQ) · ⌊2^k (s + i)^(−a/b)⌋`. -/
theorem twist_tail_at (χ : PTm 2) (i s d Q K a b : PTm k) :
    Γ ⊢[PRAAx] inst2 (tailB χ rwG) i
        (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b)))) ≐
      inst2 χ (rem (s + i) (d * Q)) (quadTwistPar d Q) * rootWeight K a b (s + i) :=
  (tailB_at χ rwG i s (d * Q) (quadTwistPar d Q) (pairT K (pairT a b))).eqTrans
    (congrMul (.eqRefl _) (rwG_at K a b (s + i)))

/-- The positive summand without the reduction: `twistP(s + i) · ⌊2^k (s + i)^(−a/b)⌋` (`d, Q ≥ 1`). -/
theorem twist_tail_atP {d Q : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (i s K a b : PTm k) :
    Γ ⊢[PRAAx] inst2 (tailB quadTwistP rwG) i
        (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b)))) ≐
      inst2 quadTwistP (s + i) (quadTwistPar d Q) * rootWeight K a b (s + i) :=
  (twist_tail_at quadTwistP i s d Q K a b).eqTrans (congrMul (ttl_twistP_rem hd hQ (s + i)) (.eqRefl _))

/-- The negative summand without the reduction: `twistM(s + i) · ⌊2^k (s + i)^(−a/b)⌋` (`d, Q ≥ 1`). -/
theorem twist_tail_atM {d Q : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (i s K a b : PTm k) :
    Γ ⊢[PRAAx] inst2 (tailB quadTwistM rwG) i
        (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b)))) ≐
      inst2 quadTwistM (s + i) (quadTwistPar d Q) * rootWeight K a b (s + i) :=
  (twist_tail_at quadTwistM i s d Q K a b).eqTrans (congrMul (ttl_twistM_rem hd hQ (s + i)) (.eqRefl _))

/-- **Target 2**: for the twisted character modulo `d Q` (`d` an odd prime, `Q ≥ 1`, `gcd(Q, d) = 1`) and the
weights `w_n = ⌊2^k n^(−a/b)⌋`, `|Σ_{i≤L} twist(s + i) w_{s+i}| ≤ 2 (d Q) · w_s`, as the distance of the two
parts (summands `twist_tail_at`). -/
theorem twist_tail {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b s L : PTm k) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tailB quadTwistP rwG)) (succ L)
          (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b)))))
        (ap2 (sumF (tailB quadTwistM rwG)) (succ L)
          (pairT (pairT s (pairT (d * Q) (quadTwistPar d Q))) (pairT s (pairT K (pairT a b))))))
      (two * (d * Q) * rootWeight K a b s) := by
  have hq : Γ ⊢[PRAAx] d * Q ≐ succ (pred (d * Q)) :=
    Common.pos_mul (prime_eq_succ_pred hp) (Common.pos_of_one_le hQ)
  have h := window_tail quadTwistP quadTwistM rwG (q := d * Q) (t := quadTwistPar d Q)
    (z := pairT K (pairT a b)) hq (twist_bound hp hQ) (twist_mean hp hodd hQ hc)
    (rwG_anti (pairT K (pairT a b))) s L
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (rwG_at K a b s)) h

/-! ## Target 3: the weighted twisted series -/

/-- One term of the series tail is one term of the window at `s = N + 1`: given the principal summand
`tabMassB (twWB W κ) (N + i) = W((N + i) + 1, y) · χ((N + i) + 1)` (`hs`) and the reduction modulo `d Q` (`hr`),
`offB (tabMassB (twWB W κ)) i = χ(((N + 1) + i) mod dQ) · W((N + 1) + i, y)`. -/
theorem ttl_ser_tail_pt (W κ χ : PTm 2) (i N Q y d : PTm k)
    (hs : Γ ⊢[PRAAx] inst2 (tabMassB (twWB W κ)) (N + i) (pairT Q (pairT y (pairT d d))) ≐
      inst2 W (succ (N + i)) y * inst2 χ (succ (N + i)) (quadTwistPar d Q))
    (hr : Γ ⊢[PRAAx] inst2 χ (rem (succ (N + i)) (d * Q)) (quadTwistPar d Q) ≐
      inst2 χ (succ (N + i)) (quadTwistPar d Q)) :
    Γ ⊢[PRAAx] inst2 (offB (tabMassB (twWB W κ))) i (pairT N (pairT Q (pairT y (pairT d d)))) ≐
      inst2 (tailB χ W) i (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) y)) := by
  have l1 : Γ ⊢[PRAAx] inst2 (offB (tabMassB (twWB W κ))) i (pairT N (pairT Q (pairT y (pairT d d)))) ≐
      inst2 (tabMassB (twWB W κ)) (N + i) (pairT Q (pairT y (pairT d d))) := by
    rw [inst2_offB]
    exact congrInst2 (tabMassB (twWB W κ))
      (congrAdd (LeanProofs.IPRA.fst_pair N (pairT Q (pairT y (pairT d d)))) (.eqRefl i))
      (LeanProofs.IPRA.snd_pair N (pairT Q (pairT y (pairT d d))))
  have es : Γ ⊢[PRAAx] succ N + i ≐ succ (N + i) := by ipra_ring
  have r1 : Γ ⊢[PRAAx]
      inst2 (tailB χ W) i (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) y)) ≐
        inst2 χ (rem (succ N + i) (d * Q)) (quadTwistPar d Q) * inst2 W (succ N + i) y :=
    tailB_at χ W i (succ N) (d * Q) (quadTwistPar d Q) y
  have r2 : Γ ⊢[PRAAx] inst2 χ (rem (succ N + i) (d * Q)) (quadTwistPar d Q) * inst2 W (succ N + i) y ≐
      inst2 χ (rem (succ (N + i)) (d * Q)) (quadTwistPar d Q) * inst2 W (succ (N + i)) y :=
    congrMul (congrInst2 χ (congrAp2 remF es (.eqRefl (d * Q))) (.eqRefl _)) (congrInst2 W es (.eqRefl y))
  have r3 : Γ ⊢[PRAAx] inst2 χ (rem (succ (N + i)) (d * Q)) (quadTwistPar d Q) * inst2 W (succ (N + i)) y ≐
      inst2 W (succ (N + i)) y * inst2 χ (succ (N + i)) (quadTwistPar d Q) :=
    (congrMul hr (.eqRefl _)).eqTrans (mul_comm _ _)
  exact l1.eqTrans (hs.eqTrans (r1.eqTrans (r2.eqTrans r3)).eqSymm)

/-- The series tail `Σ_{i<R} tabMassB (twWB W κ) (N + i)` is the window sum at `s = N + 1`. -/
theorem ttl_ser_tail_sum (W κ χ : PTm 2) {d Q : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (hs : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (n y' d' Q' : PTm m), (Δ ⊢[PRAAx] le (succ zero) Q') →
      (Δ ⊢[PRAAx] inst2 (tabMassB (twWB W κ)) n (pairT Q' (pairT y' (pairT d' d'))) ≐
        inst2 W (succ n) y' * inst2 χ (succ n) (quadTwistPar d' Q')))
    (hr : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (c d' Q' : PTm m), (Δ ⊢[PRAAx] le (succ zero) d') →
      (Δ ⊢[PRAAx] le (succ zero) Q') →
      (Δ ⊢[PRAAx] inst2 χ (rem c (d' * Q')) (quadTwistPar d' Q') ≐ inst2 χ c (quadTwistPar d' Q')))
    (R N y : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (offB (tabMassB (twWB W κ)))) R (pairT N (pairT Q (pairT y (pairT d d)))) ≐
      ap2 (sumF (tailB χ W)) R (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) y)) := by
  have hd' : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift d) :=
    Common.one_le_of_pos (Common.pos_shift (Common.pos_of_one_le hd))
  have hQ' : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift Q) :=
    Common.one_le_of_pos (Common.pos_shift (Common.pos_of_one_le hQ))
  refine sum_congr_bounded _ _ _ _ R (.allI (.impI ?_))
  simp only [mzb_sh_par, rcc_shift_mul, shift_pairT, shift_succ'']
  exact ttl_ser_tail_pt W κ χ (var 0) (Syn.shift N) (Syn.shift Q) (Syn.shift y) (Syn.shift d)
    (hs (Syn.shift N + var 0) (Syn.shift y) (Syn.shift d) (Syn.shift Q) hQ'.wk)
    (hr (succ (Syn.shift N + var 0)) (Syn.shift d) (Syn.shift Q) hd'.wk hQ'.wk)

/-- The tail bound of the twisted series: `|Σ_{N≤n<N+R} twistP-terms − Σ_{N≤n<N+R} twistM-terms| ≤
2 (d Q) · w_{N+1}`. -/
theorem ttl_twist_tail_le {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b N R : PTm k) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (offB (tabMassB (twWB rwG quadP)))) R
          (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))))
        (ap2 (sumF (offB (tabMassB (twWB rwG quadM)))) R
          (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))))))
      (two * (d * Q) * rootWeight K a b (succ N)) := by
  have hd : Γ ⊢[PRAAx] le (succ zero) d := rcc_prime_one_le hp
  have cP : Γ ⊢[PRAAx] ap2 (sumF (offB (tabMassB (twWB rwG quadP)))) R
        (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))) ≐
      ap2 (sumF (tailB quadTwistP rwG)) R
        (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) (pairT K (pairT a b)))) :=
    ttl_ser_tail_sum rwG quadP quadTwistP hd hQ (fun n y' d' Q' h => tw_series_twistP rwG n y' d' h)
      (fun c d' Q' h1 h2 => ttl_twistP_rem h1 h2 c) R N (pairT K (pairT a b))
  have cM : Γ ⊢[PRAAx] ap2 (sumF (offB (tabMassB (twWB rwG quadM)))) R
        (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))) ≐
      ap2 (sumF (tailB quadTwistM rwG)) R
        (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) (pairT K (pairT a b)))) :=
    ttl_ser_tail_sum rwG quadM quadTwistM hd hQ (fun n y' d' Q' h => tw_series_twistM rwG n y' d' h)
      (fun c d' Q' h1 h2 => ttl_twistM_rem h1 h2 c) R N (pairT K (pairT a b))
  refine .orE (zero_or_succ R) ?_ ?_
  · -- an empty tail
    let Δ : List (Fm PTm k) := (R ≐ zero) :: Γ
    have hR : Δ ⊢[PRAAx] R ≐ zero := Prf.hyp0
    have zP : Δ ⊢[PRAAx] ap2 (sumF (tailB quadTwistP rwG)) R
        (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) (pairT K (pairT a b)))) ≐
          zero :=
      (congrAp2 (sumF (tailB quadTwistP rwG)) hR (.eqRefl _)).eqTrans (sum_zero _ _)
    have zM : Δ ⊢[PRAAx] ap2 (sumF (tailB quadTwistM rwG)) R
        (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) (pairT K (pairT a b)))) ≐
          zero :=
      (congrAp2 (sumF (tailB quadTwistM rwG)) hR (.eqRefl _)).eqTrans (sum_zero _ _)
    have e0 : Δ ⊢[PRAAx]
        absd (ap2 (sumF (offB (tabMassB (twWB rwG quadP)))) R
            (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))))
          (ap2 (sumF (offB (tabMassB (twWB rwG quadM)))) R
            (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))))) ≐ zero :=
      (cps_absd_congr (cP.wk.eqTrans zP) (cM.wk.eqTrans zM)).eqTrans
        ((congrAdd (zero_monus zero) (zero_monus zero)).eqTrans (add_zero zero))
    exact Common.le_of_eq_zero e0
  · -- a nonempty tail: target 2 at `s = N + 1`
    let Δ : List (Fm PTm k) := (R ≐ succ (pred R)) :: Γ
    have hR : Δ ⊢[PRAAx] R ≐ succ (pred R) := Prf.hyp0
    have qt : Δ ⊢[PRAAx] le
        (absd (ap2 (sumF (tailB quadTwistP rwG)) (succ (pred R))
            (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) (pairT K (pairT a b)))))
          (ap2 (sumF (tailB quadTwistM rwG)) (succ (pred R))
            (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) (pairT K (pairT a b))))))
        (two * (d * Q) * rootWeight K a b (succ N)) :=
      twist_tail hp.wk hodd.wk hQ.wk hc.wk K a b (succ N) (pred R)
    have fP : Δ ⊢[PRAAx]
        ap2 (sumF (offB (tabMassB (twWB rwG quadP)))) R
            (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))) ≐
          ap2 (sumF (tailB quadTwistP rwG)) (succ (pred R))
            (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) (pairT K (pairT a b)))) :=
      cP.wk.eqTrans (congrAp2 (sumF (tailB quadTwistP rwG)) hR (.eqRefl _))
    have fM : Δ ⊢[PRAAx]
        ap2 (sumF (offB (tabMassB (twWB rwG quadM)))) R
            (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))) ≐
          ap2 (sumF (tailB quadTwistM rwG)) (succ (pred R))
            (pairT (pairT (succ N) (pairT (d * Q) (quadTwistPar d Q))) (pairT (succ N) (pairT K (pairT a b)))) :=
      cM.wk.eqTrans (congrAp2 (sumF (tailB quadTwistM rwG)) hR (.eqRefl _))
    exact le_congr (cps_absd_congr fP fM).eqSymm (.eqRefl _) qt

/-- **Target 3**: the truncations of the weighted twisted series at `N ≤ M` differ by at most `2 (d Q) · w_{N+1}`:
with `S±(N) = Σ_{n<N} [gcd(n+1, Q) = 1] w_{n+1} quad^±((n+1) mod d, d) = Σ_{n<N} w_{n+1} twist^±(n+1)`
(`tabMassB (twWB rwG quadP/quadM)` at `⟨Q, ⟨⟨k, ⟨a, b⟩⟩, ⟨d, d⟩⟩⟩`, the series of `tw_eval_principal_pos/neg`;
summands `tw_series_twistP/M`) and `w_n = ⌊2^k n^(−a/b)⌋`, in natural numbers
`|(S⁺(M) + S⁻(N)) − (S⁻(M) + S⁺(N))| ≤ 2 (d Q) · w_{N+1}`. -/
theorem twist_series_cauchy {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b : PTm k) {N M : PTm k}
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tabMassB (twWB rwG quadP))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
          ap2 (sumF (tabMassB (twWB rwG quadM))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))))
        (ap2 (sumF (tabMassB (twWB rwG quadM))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
          ap2 (sumF (tabMassB (twWB rwG quadP))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))))
      (two * (d * Q) * rootWeight K a b (succ N)) := by
  have eM : Γ ⊢[PRAAx] M ≐ N + monus M N := eq_add_of_le hNM
  have sP : Γ ⊢[PRAAx]
      ap2 (sumF (tabMassB (twWB rwG quadP))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) ≐
        ap2 (sumF (tabMassB (twWB rwG quadP))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
          ap2 (sumF (offB (tabMassB (twWB rwG quadP)))) (monus M N)
            (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))) :=
    (congrAp2 (sumF (tabMassB (twWB rwG quadP))) eM (.eqRefl _)).eqTrans
      (sum_split (tabMassB (twWB rwG quadP)) N (monus M N) (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))))
  have sM : Γ ⊢[PRAAx]
      ap2 (sumF (tabMassB (twWB rwG quadM))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) ≐
        ap2 (sumF (tabMassB (twWB rwG quadM))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
          ap2 (sumF (offB (tabMassB (twWB rwG quadM)))) (monus M N)
            (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))) :=
    (congrAp2 (sumF (tabMassB (twWB rwG quadM))) eM (.eqRefl _)).eqTrans
      (sum_split (tabMassB (twWB rwG quadM)) N (monus M N) (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))))
  have hT := ttl_twist_tail_le hp hodd hQ hc K a b N (monus M N)
  have eU : Γ ⊢[PRAAx]
      ap2 (sumF (tabMassB (twWB rwG quadP))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
          ap2 (sumF (tabMassB (twWB rwG quadM))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) ≐
        ap2 (sumF (offB (tabMassB (twWB rwG quadP)))) (monus M N)
            (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))) +
          (ap2 (sumF (tabMassB (twWB rwG quadP))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
            ap2 (sumF (tabMassB (twWB rwG quadM))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))) :=
    (congrAdd sP (.eqRefl _)).eqTrans (etl_ring_a _ _ _)
  have eV : Γ ⊢[PRAAx]
      ap2 (sumF (tabMassB (twWB rwG quadM))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
          ap2 (sumF (tabMassB (twWB rwG quadP))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) ≐
        ap2 (sumF (offB (tabMassB (twWB rwG quadM)))) (monus M N)
            (pairT N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))) +
          (ap2 (sumF (tabMassB (twWB rwG quadP))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) +
            ap2 (sumF (tabMassB (twWB rwG quadM))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d)))) :=
    (congrAdd sM (.eqRefl _)).eqTrans (etl_ring_b _ _ _)
  exact etl_absd_cancel eU eV hT

/-! ## Target 4: the evaluation form -/

/-- **Target 4**, through the principal evaluations of the twisted vector (`tw_eval_principal_pos`,
`tw_eval_principal_neg`; `χ⁺ = S`, `χ⁻ = 0`, `t = Q`): the signed values `evP − evM` of `(U⁺, U⁻)` with the
evaluator weights, at `N ≤ M`, differ by at most `2 (d Q) · w_{N+1}`. -/
theorem twist_eval_cauchy {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (K a b : PTm k) {N M : PTm k}
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q +
          evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q)
        (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q +
          evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q))
      (two * (d * Q) * rootWeight K a b (succ N)) := by
  have pM : Γ ⊢[PRAAx]
      evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q ≐
        ap2 (sumF (tabMassB (twWB rwG quadP))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) :=
    tw_eval_principal_pos rwG (N := M) (y := pairT K (pairT a b)) (d := d) hQ
  have pN : Γ ⊢[PRAAx]
      evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q ≐
        ap2 (sumF (tabMassB (twWB rwG quadP))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) :=
    tw_eval_principal_pos rwG (N := N) (y := pairT K (pairT a b)) (d := d) hQ
  have mM : Γ ⊢[PRAAx]
      evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q ≐
        ap2 (sumF (tabMassB (twWB rwG quadM))) M (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) :=
    tw_eval_principal_neg rwG (N := M) (y := pairT K (pairT a b)) (d := d) hQ
  have mN : Γ ⊢[PRAAx]
      evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q ≐
        ap2 (sumF (tabMassB (twWB rwG quadM))) N (pairT Q (pairT (pairT K (pairT a b)) (pairT d d))) :=
    tw_eval_principal_neg rwG (N := N) (y := pairT K (pairT a b)) (d := d) hQ
  exact le_congr (cps_absd_congr (congrAdd pM mN) (congrAdd mM pN)).eqSymm (.eqRefl _)
    (twist_series_cauchy hp hodd hQ hc K a b hNM)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
