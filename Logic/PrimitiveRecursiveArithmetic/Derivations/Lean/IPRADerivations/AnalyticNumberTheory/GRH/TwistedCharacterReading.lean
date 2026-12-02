import IPRADerivations.AnalyticNumberTheory.GRH.StandardArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.RealCharDivisor
import IPRADerivations.AnalyticNumberTheory.GRH.TwistTail
import IPRADerivations.AnalyticNumberTheory.GRH.OrderedDirichletSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The standard Dirichlet character of the compiled principal twist

The signed coefficient pair reads as a Mathlib Dirichlet character at the
product modulus. Its standard period sum comes from the object equality of
the positive and negative coefficient sums.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistedCharacterReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst naturalTerms naturalTerms_sound)
open StandardArithmetic
open scoped BigOperators

variable {k : Nat}

/-- The assumptions for the compiled quadratic character twisted by the
principal character at the second modulus. -/
abbrev context (d Q : PTm k) : List (Fm PTm k) :=
  [gcd Q d ≐ one, le one Q, par d ≐ one, Primes.prime d]

theorem coprimeProof (d Q : PTm k) : context d Q ⊢[PRAAx] gcd Q d ≐ one := Prf.hyp0
theorem secondPositive (d Q : PTm k) : context d Q ⊢[PRAAx] le one Q := Prf.hyp0.wk
theorem oddProof (d Q : PTm k) : context d Q ⊢[PRAAx] par d ≐ one := Prf.hyp0.wk.wk
theorem primeProof (d Q : PTm k) : context d Q ⊢[PRAAx] Primes.prime d := Prf.hyp0.wk.wk.wk

private theorem eval_gcd (a b : PTm k) (e : Fin k → Nat) (hb : 0 < termValue b e) :
    termValue (gcd a b) e = Nat.gcd (termValue a e) (termValue b e) := by
  let G := Nat.gcd (termValue a e) (termValue b e)
  let g := termValue (gcd a b) e
  have hB : naturalTerms.Holds (le one b) e := (holds_le one b e).2 hb
  have objectPos : [le one b] ⊢[PRAAx] gcd a b ≐ succ (pred (gcd a b)) :=
    AnalyticNumberTheory.Order.gcd_pos_right (Common.pos_of_one_le Prf.hyp0)
  have gp : 0 < g := (holds_le one (gcd a b) e).1
    (naturalTerms_sound (Common.one_le_of_pos objectPos) e (by simpa))
  have haB := naturalTerms_sound (gcd_dvd_at objectPos) e (by simpa)
  change termValue (rem a (gcd a b)) e = 0 ∧ termValue (rem b (gcd a b)) e = 0 at haB
  rw [eval_rem _ _ _ gp, eval_rem _ _ _ gp] at haB
  have divides : g ∣ G := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero haB.1) (Nat.dvd_of_mod_eq_zero haB.2)
  have bz := naturalTerms_sound (bezout_at (Γ := []) a b) e (by simp)
  let U := Bezout.cur zero one (succ b) a b * b
  let V := Bezout.cur one zero (succ b) a b * a
  change termValue (gcd a b + U) e = termValue V e ∨ termValue (gcd a b + V) e = termValue U e at bz
  rw [eval_add, eval_add] at bz
  have hu : G ∣ termValue U e := by
    dsimp only [U]
    rw [eval_mul]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have hv : G ∣ termValue V e := by
    dsimp only [V]
    rw [eval_mul]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  apply Nat.dvd_antisymm divides
  rcases bz with h | h
  · exact (Nat.dvd_add_iff_left hu).2 (h.symm ▸ hv)
  · exact (Nat.dvd_add_iff_left hv).2 (h.symm ▸ hu)

private theorem eval_par (x : PTm k) (e : Fin k → Nat) :
    termValue (par x) e = termValue x e % 2 := by
  have h := StandardArithmetic.eval_eq e (half_par x)
  rw [eval_add, eval_mul, eval_two] at h
  have c := naturalTerms_sound (par_cases (Γ := []) x) e (by simp)
  change termValue (par x) e = 0 ∨ termValue (par x) e = 1 at c
  omega

private theorem eval_eqb_zero_of_ne (a b : PTm k) (e : Fin k → Nat) (h : termValue a e ≠ termValue b e) :
    termValue (eqb a b) e = 0 := by
  have hobj : [neg (a ≐ b)] ⊢[PRAAx] eqb a b ≐ zero := eqb_of_ne Prf.hyp0
  have hsem : naturalTerms.Holds (neg (a ≐ b)) e := h
  exact eval_eq_single e hsem hobj

/-- The standard assumptions validate the object context. -/
theorem context_sound (d Q : PTm k) (e : Fin k → Nat)
    (hd : Nat.Prime (termValue d e)) (ho : termValue d e % 2 = 1) (hQ : 0 < termValue Q e)
    (hc : Nat.Coprime (termValue Q e) (termValue d e)) :
    ∀ A ∈ context d Q, naturalTerms.Holds A e := by
  intro A h
  simp only [context, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · change termValue (gcd Q d) e = 1
    rw [eval_gcd Q d e hd.pos]
    exact hc
  · exact (holds_le one Q e).2 hQ
  · change termValue (par d) e = 1
    rw [eval_par, ho]
  · exact holds_prime_of_prime d e hd

private def twistParameter (d Q : Nat) : Nat :=
  termValue (quadTwistPar (var 0 : PTm 2) (var 1)) ![d,Q]

private theorem eval_parameter (d Q : PTm k) (e : Fin k → Nat) :
    termValue (quadTwistPar d Q) e = twistParameter (termValue d e) (termValue Q e) := by
  have raw : Syn.subst ![d,Q] (quadTwistPar (var 0 : PTm 2) (var 1)) = quadTwistPar d Q := by
    simp only [quadTwistPar, subst_pairT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← raw, term_subst, twistParameter]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The literal natural part at a residue, with its actual packed parameter. -/
def coefficient (C : PTm 2) (d Q x : Nat) : Nat := termValue C ![x, twistParameter d Q]

theorem eval_coefficient (C : PTm 2) (c d Q : PTm k) (e : Fin k → Nat) :
    termValue (inst2 C c (quadTwistPar d Q)) e =
      coefficient C (termValue d e) (termValue Q e) (termValue c e) := by
  rw [eval_inst2, eval_parameter, coefficient]

/-- The real value given by the two compiled residue parts. -/
def residueValue (d Q x : Nat) : ℝ :=
  (coefficient quadTwistP d Q x : ℝ) - coefficient quadTwistM d Q x

private theorem read_periodic (C : PTm 2) (c d Q : PTm k) (e : Fin k → Nat) (hq : 0 < termValue (d * Q) e) :
    termValue (inst2 (perB C) c (pairT (d*Q) (quadTwistPar d Q))) e =
      coefficient C (termValue d e) (termValue Q e) (termValue c e % (termValue d e * termValue Q e)) := by
  rw [StandardArithmetic.eval_eq e (perB_at C c (d*Q) (quadTwistPar d Q)), eval_coefficient, eval_rem _ _ _ hq, eval_mul]

private theorem residue_mul {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1) (hQ : 0 < Q)
    (hc : Nat.Coprime Q d) (x y : Nat) (hx : x < d*Q) (hy : y < d*Q) :
    residueValue d Q ((x*y) % (d*Q)) = residueValue d Q x * residueValue d Q y := by
  let D : PTm 4 := var 2
  let P : PTm 4 := var 3
  let X : PTm 4 := var 0
  let Y : PTm 4 := var 1
  let e : Fin 4 → Nat := ![x,y,d,Q]
  have hm := context_sound D P e hd ho hQ hc
  obtain ⟨p, m, _, _, _⟩ := twist_char (primeProof D P) (oddProof D P) (secondPositive D P)
  have h := real_periodic_mul_at quadTwistP quadTwistM
    (real_periodic_mul quadTwistP quadTwistM (rcc_one_le_mod (rcc_prime_one_le (primeProof D P))
      (secondPositive D P) (.eqRefl _)) p m) X Y
  have he := naturalTerms_sound h e hm
  have hpos : 0 < termValue (D * P) e := by rw [eval_mul]; exact Nat.mul_pos hd.pos hQ
  let v (t : PTm 4) := (realPeriodicBody quadTwistP quadTwistM).val t (pairT (D*P) (quadTwistPar D P))
  change termValue ((v (X*Y)).pos + ((v X).pos * (v Y).neg + (v X).neg * (v Y).pos)) e =
    termValue (((v X).pos * (v Y).pos + (v X).neg * (v Y).neg) + (v (X*Y)).neg) e at he
  simp only [v, ZB.val, realPeriodicBody] at he
  simp only [eval_add, eval_mul, read_periodic _ _ _ _ _ hpos] at he
  change coefficient quadTwistP d Q ((x*y) % (d*Q)) +
      (coefficient quadTwistP d Q (x % (d*Q)) * coefficient quadTwistM d Q (y % (d*Q)) +
       coefficient quadTwistM d Q (x % (d*Q)) * coefficient quadTwistP d Q (y % (d*Q))) =
    (coefficient quadTwistP d Q (x % (d*Q)) * coefficient quadTwistP d Q (y % (d*Q)) +
     coefficient quadTwistM d Q (x % (d*Q)) * coefficient quadTwistM d Q (y % (d*Q))) +
      coefficient quadTwistM d Q ((x*y) % (d*Q)) at he
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at he
  have hreal := congrArg (fun n : Nat => (n : ℝ)) he
  push_cast at hreal
  unfold residueValue
  linear_combination hreal

private theorem residue_one {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1) (hQ : 0 < Q)
    (hc : Nat.Coprime Q d) : residueValue d Q 1 = 1 := by
  let D : PTm 2 := var 0
  let P : PTm 2 := var 1
  let e : Fin 2 → Nat := ![d,Q]
  have sem := context_sound D P e hd ho hQ hc
  have hq := Nat.mul_pos hd.pos hQ
  have hq1 : 1 < d*Q := _root_.lt_of_lt_of_le hd.one_lt (Nat.le_mul_of_pos_right _ hQ)
  have h : 0 < termValue (D * P) e := by rw [eval_mul]; exact hq
  have p := naturalTerms_sound (twist_oneP (primeProof D P) (secondPositive D P)) e sem
  have m := naturalTerms_sound (twist_oneM (primeProof D P) (secondPositive D P)) e sem
  change termValue (inst2 quadTwistP (rem one (D*P)) (quadTwistPar D P)) e = 1 at p
  change termValue (inst2 quadTwistM (rem one (D*P)) (quadTwistPar D P)) e = 0 at m
  rw [eval_coefficient, eval_rem _ _ _ h, eval_mul] at p m
  change coefficient quadTwistP d Q (1 % (d*Q)) = 1 at p
  change coefficient quadTwistM d Q (1 % (d*Q)) = 0 at m
  rw [Nat.mod_eq_of_lt hq1] at p m
  simp [residueValue, p, m]

private theorem residue_nonunit {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1) (hQ : 0 < Q)
    (hc : Nat.Coprime Q d) (x : Nat) (hx : ¬Nat.Coprime x (d*Q)) : residueValue d Q x = 0 := by
  let D : PTm 3 := var 1
  let P : PTm 3 := var 2
  let X : PTm 3 := var 0
  let e : Fin 3 → Nat := ![x,d,Q]
  have sem := context_sound D P e hd ho hQ hc
  have dPos := prime_eq_succ_pred (primeProof D P)
  have QPos := Common.pos_of_one_le (secondPositive D P)
  have hA : 0 < termValue (D * P) e := by rw [eval_mul]; exact Nat.mul_pos hd.pos hQ
  have ne : termValue (gcd X (D * P)) e ≠ termValue one e := by
    rw [eval_gcd _ _ _ hA, eval_mul]
    exact hx
  have hzero := eval_eqb_zero_of_ne _ _ e ne
  have hunit (C : PTm 2)
      (h : context D P ⊢[PRAAx] inst2 C X (quadTwistPar D P) ≐
        inst2 gaUnitB X (D*P) * inst2 C X (quadTwistPar D P)) : coefficient C d Q x = 0 := by
    rw [inst2_gaUnitB] at h
    have he := naturalTerms_sound h e sem
    change termValue (inst2 C X (quadTwistPar D P)) e =
      termValue (eqb (gcd X (D*P)) one * inst2 C X (quadTwistPar D P)) e at he
    rw [eval_mul, hzero, Nat.zero_mul, eval_coefficient] at he
    exact he
  simp [residueValue, hunit _ (mzb_twistP_unit dPos QPos), hunit _ (mzb_twistM_unit dPos QPos)]

/-- The Mathlib Dirichlet character whose values are the actual signed
quadratic-principal coefficients. -/
def character (d Q : Nat) (hd : Nat.Prime d) (ho : d % 2 = 1) (hQ : 0 < Q)
    (hc : Nat.Coprime Q d) : DirichletCharacter ℂ (d*Q) where
  toFun x := (residueValue d Q x.val : ℂ)
  map_one' := by
    have hq : 1 < d*Q := _root_.lt_of_lt_of_le hd.one_lt (Nat.le_mul_of_pos_right _ hQ)
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hq, residue_one hd ho hQ hc, Complex.ofReal_one]
  map_mul' x y := by
    letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
    rw [ZMod.val_mul, residue_mul hd ho hQ hc x.val y.val x.val_lt y.val_lt, Complex.ofReal_mul]
  map_nonunit' x hx := by
    letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
    have h : ¬Nat.Coprime x.val (d*Q) := fun h => hx (by
      rw [← ZMod.natCast_zmod_val x]
      exact (ZMod.isUnit_iff_coprime _ _).2 h)
    rw [residue_nonunit hd ho hQ hc x.val h, Complex.ofReal_zero]

theorem character_natCast {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1) (hQ : 0 < Q)
    (hc : Nat.Coprime Q d) (x : Nat) :
    character d Q hd ho hQ hc (x : ZMod (d*Q)) = (residueValue d Q (x % (d*Q)) : ℂ) := by
  change (residueValue d Q (x : ZMod (d*Q)).val : ℂ) = _
  rw [ZMod.val_natCast]

/-- The compiled positive and negative period sums give exact mean zero. -/
theorem character_period_sum {d Q : Nat} [NeZero (d*Q)] (hd : Nat.Prime d) (ho : d % 2 = 1) (hQ : 0 < Q)
    (hc : Nat.Coprime Q d) : ∑ x : ZMod (d*Q), character d Q hd ho hQ hc x = 0 := by
  let D : PTm 2 := var 0
  let P : PTm 2 := var 1
  let e : Fin 2 → Nat := ![d,Q]
  have h := naturalTerms_sound (twist_mean (primeProof D P) (oddProof D P)
    (secondPositive D P) (coprimeProof D P)) e (context_sound D P e hd ho hQ hc)
  change termValue (ap2 (sumF quadTwistP) (D*P) (quadTwistPar D P)) e =
    termValue (ap2 (sumF quadTwistM) (D*P) (quadTwistPar D P)) e at h
  rw [eval_sumF, eval_sumF, eval_mul] at h
  simp only [eval_parameter, D, P, e, eval_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  change (∑ i ∈ Finset.range (d*Q), coefficient quadTwistP d Q i) =
    ∑ i ∈ Finset.range (d*Q), coefficient quadTwistM d Q i at h
  rw [← OrderedDirichletSeries.sum_range_natCast_eq_sum]
  calc
    _ = ∑ i ∈ Finset.range (d*Q),
        ((coefficient quadTwistP d Q i : ℂ) - coefficient quadTwistM d Q i) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [character_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]
      simp [residueValue]
    _ = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (by exact_mod_cast h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistedCharacterReading
