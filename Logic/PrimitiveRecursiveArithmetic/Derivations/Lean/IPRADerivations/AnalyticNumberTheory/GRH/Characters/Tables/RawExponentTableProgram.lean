import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentCoefficient

/-!
# A packed exponent table from the digits of one natural number

The object program computes the root order by counting units and packs
one base-(h+1) digit per residue. The program reads those digits exactly,
so a separate bounded test can decide which vectors to retain.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawExponentTableProgram

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_succ eval_pw eval_quo eval_rem eval_eq_single eval_sumF holds_lt)
open StandardEuclideanReading (eval_gcd eval_eqb)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped Fm BigOperators

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Extract a residue's entry in the supplied radix vector. -/
def rawDigit (raw h i : PTm n) : PTm n := rem (quo raw (pw (succ h) i)) (succ h)

private def digitBody : PTm 2 := rawDigit (fstT (var 1)) (sndT (var 1)) (var 0)

/-- Pack the q radix digits in the actual sequence representation used by the evaluator. -/
def rawTable (raw q h : PTm n) : PTm n := sequence digitBody q (pairT raw h)

/-- The raw vector bound for all possible tables with q entries. -/
def rawBound (q h : PTm n) : PTm n := pw (succ h) q

/-- The order φ(q), computed by counting residue representatives coprime to q. -/
def totientT (q : PTm n) : PTm n :=
  ap2 (sumF (eqb (gcd (var 0 : PTm 2) (var 1)) one)) q q

ipra_subst rawDigit
ipra_subst rawTable [subst_sequence]
ipra_subst rawBound
ipra_subst totientT

private theorem digitBody_at (raw h i : PTm n) :
    Γ ⊢[PRAAx] inst2 digitBody i (pairT raw h) ≐ rawDigit raw h i := by
  simp only [inst2,digitBody,subst_rawDigit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair _ _,snd_pair _ _,.eqRefl _]

theorem rawTable_length (raw q h : PTm n) :
    Γ ⊢[PRAAx] length (rawTable raw q h) ≐ q := sequence_length _ _ _

/-- Object decoding computes the indexed radix digit. -/
theorem rawTable_entry (raw q h i : PTm n) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] entry (rawTable raw q h) i ≐ rawDigit raw h i :=
  (sequence_decode digitBody hi).eqTrans (digitBody_at raw h i)

theorem read_rawDigit (raw h i : PTm n) (e : Fin n → ℕ) :
    termValue (rawDigit raw h i) e =
      (termValue raw e/(termValue h e+1)^termValue i e)%(termValue h e+1) := by
  rw [rawDigit,eval_rem _ _ _ (by rw [eval_succ]; exact Nat.succ_pos _),
    eval_quo _ _ _ (by rw [eval_pw,eval_succ]; exact Nat.pow_pos (Nat.succ_pos _)),
    eval_pw,eval_succ]

theorem read_rawTable_digit (raw q h : PTm n) (e : Fin n → ℕ) (i : ℕ)
    (hi : i < termValue q e) :
    termValue (entry (rawTable raw q h) (num i)) e =
      (termValue raw e/(termValue h e+1)^i)%(termValue h e+1) := by
  let I : PTm n := num i
  have hI : LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.naturalTerms.Holds (lt I q) e :=
    (holds_lt I q e).2 (by simpa only [I,eval_numeral] using hi)
  have h := eval_eq_single e hI (rawTable_entry raw q h I Prf.hyp0)
  exact h.trans (by simp only [read_rawDigit,I,eval_numeral])

theorem read_rawBound (q h : PTm n) (e : Fin n → ℕ) :
    termValue (rawBound q h) e = (termValue h e+1)^termValue q e := by
  simp only [rawBound,eval_pw,eval_succ]

/-- The totient fold reads back Euler's totient at each positive modulus. -/
theorem read_totientT (q : PTm n) (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    termValue (totientT q) e = (termValue q e).totient := by
  let Q := termValue q e
  rw [totientT,eval_sumF,← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin Q, termValue (eqb (gcd (var 0 : PTm 2) (var 1)) one) ![i.val,Q]) = Q.totient
  have read_row (i : Fin Q) :
      termValue (eqb (gcd (var 0 : PTm 2) (var 1)) one) ![i.val,Q] =
        if Q.Coprime i.val then 1 else 0 := by
    have hQ : 0 < termValue (var 1 : PTm 2) ![i.val,Q] := hq
    rw [eval_eqb,eval_gcd _ _ _ hQ]
    change (if i.val.gcd Q = 1 then 1 else 0) = _
    exact if_congr Nat.coprime_comm rfl rfl
  simp_rw [read_row]
  let f : ℕ → ℕ := fun i => if Q.Coprime i then 1 else 0
  change (∑ i : Fin Q, f i.val) = Q.totient
  rw [Fin.sum_univ_eq_sum_range,Nat.totient_eq_card_coprime]
  exact Finset.sum_boole _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawExponentTableProgram
