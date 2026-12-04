import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.EvaluatorTail
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEval
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticOrthogonality

/-!
# Weighted truncations of the quartic character

For a prime `p = 4m + 1`, the four coefficient bodies are `quartC0`, …, `quartC3`.
The real and imaginary parts are the differences of classes `0, 2` and `1, 3`, respectively.
Both pairs have equal period sums. With a nonincreasing natural weight `G`, Abel's bound
gives a Gaussian L1 bound `4p · G(s)` on a weighted window starting at `s`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem quartic_pair_bounds {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift p) ⟶
        le (inst2 quartC0 (var 0) (Syn.shift m) + inst2 quartC2 (var 0) (Syn.shift m)) (succ zero)) ⋏
      Fm.all (lt (var 0) (Syn.shift p) ⟶
        le (inst2 quartC1 (var 0) (Syn.shift m) + inst2 quartC3 (var 0) (Syn.shift m)) (succ zero)) := by
  let Δ := lt (var 0) (Syn.shift p) :: Γ.map Fm.shift
  let a := inst2 quartC0 (var 0) (Syn.shift m)
  let b := inst2 quartC1 (var 0) (Syn.shift m)
  let c := inst2 quartC2 (var 0) (Syn.shift m)
  let d := inst2 quartC3 (var 0) (Syn.shift m)
  have allFour : Δ ⊢[PRAAx] le (a + b + c + d) (succ zero) :=
    .impE (quart_bound hp hpm).allOpen.wk Prf.hyp0
  have parts := le_congr (gauss_ring_swap a b c d) (.eqRefl _) allFour
  exact .andI (.allI (.impI (le_trans (le_add_right (a + c) (b + d)) parts)))
    (.allI (.impI (le_trans (le_add_left (b + d) (a + c)) parts)))

/-- The weighted sum of one class over `s ≤ x < s + R`. -/
abbrev quarticWindowSum (C G : PTm 2) (p m z s R : PTm k) : PTm k :=
  ap2 (sumF (tailB C G)) R (pairT (pairT s (pairT p m)) (pairT s z))

/-- The actual quartic character has a weighted window bound `4p · G(s, z)`. -/
theorem quartic_weighted_window (G : PTm 2) {p m z : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (s R : PTm k) :
    Γ ⊢[PRAAx] le (gnorm (quarticWindowSum quartC0 G p m z s R) (quarticWindowSum quartC1 G p m z s R)
      (quarticWindowSum quartC2 G p m z s R) (quarticWindowSum quartC3 G p m z s R))
      (num 4 * p * inst2 G s z) := by
  refine .orE (zero_or_succ R) ?_ ?_
  · let Δ := (R ≐ zero) :: Γ
    have er (C : PTm 2) : Δ ⊢[PRAAx] quarticWindowSum C G p m z s R ≐ zero :=
      (congrAp2 (sumF (tailB C G)) Prf.hyp0 (.eqRefl _)).eqTrans (sum_zero _ _)
    have re := (AbsDiff.absd_congr (er quartC0) (er quartC2)).eqTrans (ga_absd_zero zero)
    have im := (AbsDiff.absd_congr (er quartC1) (er quartC3)).eqTrans (ga_absd_zero zero)
    exact Common.le_of_eq_zero ((congrAdd re im).eqTrans (add_zero _))
  · let Δ := (R ≐ succ (pred R)) :: Γ
    have endAt (C : PTm 2) : Δ ⊢[PRAAx] quarticWindowSum C G p m z s (succ (pred R)) ≐ quarticWindowSum C G p m z s R :=
      congrAp2 (sumF (tailB C G)) Prf.hyp0.eqSymm (.eqRefl _)
    have pair := quartic_pair_bounds hp hpm
    have pos := prime_eq_succ_pred hp
    have re := window_tail (Γ := Δ) quartC0 quartC2 G pos.wk pair.andE₁.wk (quart_mean_re hp hpm).wk hG.wk s (pred R)
    have im := window_tail (Γ := Δ) quartC1 quartC3 G pos.wk pair.andE₂.wk (quart_mean_im hp hpm).wk hG.wk s (pred R)
    exact le_congr (congrAdd (AbsDiff.absd_congr (endAt quartC0) (endAt quartC2))
      (AbsDiff.absd_congr (endAt quartC1) (endAt quartC3))) (by ipra_ring) (Common.add_le_add re im)


/-! ## The actual evaluator table -/

/-- The four class bodies in the order of the coefficients of powers of `i`. -/
abbrev quarticClass (j : Fin 4) : PTm 2 := ![quartC0, quartC1, quartC2, quartC3] j

private abbrev quarticClassValue (j : Fin 4) (m : PTm k) : PTm k :=
  ![succ zero, qchJ m, qchW2 m, qchW3 m] j

private theorem inst2_quarticClass (j : Fin 4) (c m : PTm k) :
    inst2 (quarticClass j) c m = qchU m c * eqb (qchR m c) (quarticClassValue j m) := by
  fin_cases j
  · exact inst2_quartC0 c m
  · exact inst2_quartC1 c m
  · exact inst2_quartC2 c m
  · exact inst2_quartC3 c m

/-- Every class already carries the unit bit used in the evaluator table. -/
theorem quartic_unit (j : Fin 4) (x : PTm k) {p m : PTm k}
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 (quarticClass j) (rem x p) m ≐
      eqb (gcd x p) (succ zero) * inst2 (quarticClass j) (rem x p) m := by
  have g := (Multiplicative.gcd_rem hp x).eqSymm.eqTrans
    (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl _) hpm)
  refine et_absorb_bit (U := eqb (qchR m (rem x p)) (quarticClassValue j m)) ?_ (Common.congrEqb g (.eqRefl _))
  rw [inst2_quarticClass]
  exact .eqRefl _

/-- The series in the evaluator table and the weighted window use the same terms. -/
private theorem quartic_suffix_at (G : PTm 2) (j : Fin 4) (i N z : PTm k) {p m : PTm k}
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 (offB (tabSerB G (quarticClass j))) i (pairT N (pairT p (pairT z m))) ≐
      inst2 (tailB (quarticClass j) G) i (pairT (pairT (succ N) (pairT p m)) (pairT (succ N) z)) := by
  let C := quarticClass j
  have es := succ_add (Γ := Γ) N i
  have src := (offB_at (Γ := Γ) (tabSerB G C) i N (pairT p (pairT z m))).eqTrans
    (et_ser_at G C (N + i) p z m)
  have dst := (tailB_at (Γ := Γ) C G i (succ N) p m z).eqTrans
    (congrMul (congrInst2 C (congrAp2 remF es (.eqRefl _)) (.eqRefl _)) (congrInst2 G es (.eqRefl _)))
  exact src.eqTrans ((etl_ring_uwx _ _ _).eqTrans
    ((congrMul (.eqRefl _) (quartic_unit j _ hp hpm).eqSymm).eqTrans ((mul_comm _ _).eqTrans dst.eqSymm)))

/-- The prefix series for a quartic class in the evaluator's weighted table. -/
abbrev quarticSeriesSum (G : PTm 2) (p m z N : PTm k) (j : Fin 4) : PTm k :=
  ap2 (sumF (tabSerB G (quarticClass j))) N (pairT p (pairT z m))

private theorem quartic_series_split (G : PTm 2) (j : Fin 4) {p m z N M : PTm k}
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] quarticSeriesSum G p m z M j ≐ quarticSeriesSum G p m z N j +
      quarticWindowSum (quarticClass j) G p m z (succ N) (monus M N) := by
  let body := tabSerB G (quarticClass j)
  let R := monus M N
  let param := pairT p (pairT z m)
  refine ((congrAp2 (sumF body) (eq_add_of_le hNM) (.eqRefl _)).eqTrans (sum_split body N R param)).eqTrans ?_
  refine congrAdd (.eqRefl _) (sum_congr_bounded (offB body) (tailB (quarticClass j) G)
    (pairT N param) (pairT (pairT (succ N) (pairT p m)) (pairT (succ N) z)) R (.allI (.impI ?_)))
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift R) :: Γ.map Fm.shift
  simp only [body, param, shift_pairT, shift_succ'']
  exact quartic_suffix_at (Γ := Δ) G j (var 0) (Syn.shift N) (Syn.shift z)
    (p := Syn.shift p) (m := Syn.shift m) (Common.pos_shift hp).wk (qch_shift_pm hpm).wk

/-- The Gaussian L1 distance of two values stored as four nonnegative coefficients. -/
abbrev quarticDist (a b : Fin 4 → PTm k) : PTm k :=
  gnorm (a 0 + b 2) (a 1 + b 3) (a 2 + b 0) (a 3 + b 1)

/-- For `N ≤ M`, the two actual truncated series differ by at most `4p · G(N+1, z)`. -/
theorem quartic_series_cauchy (G : PTm 2) {p m z N M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx]
      le (quarticDist (quarticSeriesSum G p m z M) (quarticSeriesSum G p m z N)) (num 4 * p * inst2 G (succ N) z) := by
  have split (j : Fin 4) := quartic_series_split G j (z := z) (prime_eq_succ_pred hp) hpm hNM
  have e := congrAdd (cps_absd_cut (split 0) (split 2)) (cps_absd_cut (split 1) (split 3))
  exact le_congr e.eqSymm (.eqRefl _) (quartic_weighted_window G hp hpm hG (succ N) (monus M N))

/-- The four natural coefficients of the Gaussian evaluation of the actual weighted table. -/
abbrev quarticTableValues (G : PTm 2) (p m z N : PTm k) (j : Fin 4) : PTm k :=
  evP (tabB G) (zero : PTm 2) (quarticClass j) (quarticClass (j + 2)) p (tabPar N p z) m

/-- The evaluated tables obey the same bound with the certified root weights. -/
theorem quartic_eval_cauchy {p m N M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (hNM : Γ ⊢[PRAAx] le N M) (K a b : PTm k) :
    Γ ⊢[PRAAx]
      le (quarticDist (quarticTableValues rwG p m (pairT K (pairT a b)) M)
        (quarticTableValues rwG p m (pairT K (pairT a b)) N))
        (num 4 * p * rootWeight K a b (succ N)) := by
  let z := pairT K (pairT a b)
  have read (n : PTm k) (j : Fin 4) :
      Γ ⊢[PRAAx] quarticTableValues rwG p m z n j ≐ quarticSeriesSum rwG p m z n j :=
    tab_eval_pos rwG (quarticClass j) (quarticClass (j + 2)) (rcc_prime_one_le hp)
  have re := AbsDiff.absd_congr (congrAdd (read M 0) (read N 2)) (congrAdd (read M 2) (read N 0))
  have im := AbsDiff.absd_congr (congrAdd (read M 1) (read N 3)) (congrAdd (read M 3) (read N 1))
  exact le_congr (congrAdd re im).eqSymm (congrMul (.eqRefl _) (rwG_at K a b (succ N)))
    (quartic_series_cauchy rwG hp hpm (rwG_anti z) hNM)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
