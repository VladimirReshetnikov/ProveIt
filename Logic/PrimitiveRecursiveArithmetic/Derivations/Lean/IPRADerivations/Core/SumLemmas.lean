import IPRADerivations.Core.BoundedSums

/-!
# Manipulating finite sums

For bodies `f(i, x)`, with `S_f(M, x) = ∑_{i<M} f(i, x)`:

* `sum_shift`: `S_f(M + 1, x) = f(0, x) + ∑_{i<M} f(i + 1, x)`;
* `sum_add`: `∑ (f + g) = ∑ f + ∑ g`;
* `sum_congr_bounded`: sums agree when the bodies agree below the bound;
* `term_le_sum`: `i < M → f(i, x) ≤ S_f(M, x)`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The body `f(i + 1, x)`. -/
def shiftBody (f : PTm 2) : PTm 2 := Syn.subst ![succ (var 0), var 1] f

theorem inst2_shiftBody (f : PTm 2) (i x : PTm n) : inst2 (shiftBody f) i x = inst2 f (succ i) x := by
  simp only [inst2, shiftBody, Syn.subst_subst]
  congr 1; funext j; fin_cases j <;> simp

/-- `f + g` as a body. -/
def addBody (f g : PTm 2) : PTm 2 := f + g

theorem inst2_addBody (f g : PTm 2) (i x : PTm n) :
    inst2 (addBody f g) i x = inst2 f i x + inst2 g i x := by
  simp [inst2, addBody]

/-- Variables: `0 = M`, `1 = x`. -/
private abbrev shiftF (f : PTm 2) : Fm PTm 2 :=
  ap2 (sumF f) (succ (var 0)) (var 1) ≐ inst2 f zero (var 1) + ap2 (sumF (shiftBody f)) (var 0) (var 1)

private theorem sum_shift₀ (f : PTm 2) : ([] : List (Fm PTm 2)) ⊢[PRAAx] shiftF f := by
  ipra_ind [subst_ap2, subst_inst2]
  · exact (sum_singleton f (var 0)).eqTrans
      ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) (sum_zero _ _).eqSymm))
  · refine (sum_succ' f (succ (var 0)) (var 1)).eqTrans ?_
    refine (congrAdd Prf.hyp0 (.eqRefl _)).eqTrans ?_
    refine (add_assoc _ _ _).eqTrans (congrAdd (.eqRefl _) ?_)
    refine .eqTrans ?_ (sum_succ' (shiftBody f) (var 0) (var 1)).eqSymm
    rw [inst2_shiftBody]
    exact .eqRefl _

theorem sum_shift (f : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF f) (succ M) x ≐ inst2 f zero x + ap2 (sumF (shiftBody f)) M x := by
  have h := inst (Γ := Γ) (sum_shift₀ f) (![M, x] : Fin 2 → PTm n)
  simpa using h

/-- Moving the index forward replaces the first term with the endpoint. -/
theorem sum_shift_balance (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (shiftBody f)) N x + inst2 f zero x ≐
      ap2 (sumF f) N x + inst2 f N x :=
  (add_comm _ _).eqTrans ((sum_shift f N x).eqSymm.eqTrans (sum_succ' f N x))

/-- Variables: `0 = M`, `1 = x`. -/
private abbrev addF (f g : PTm 2) : Fm PTm 2 :=
  ap2 (sumF (addBody f g)) (var 0) (var 1) ≐ ap2 (sumF f) (var 0) (var 1) + ap2 (sumF g) (var 0) (var 1)

private theorem sum_add₀ (f g : PTm 2) : ([] : List (Fm PTm 2)) ⊢[PRAAx] addF f g := by
  ipra_ind [subst_ap2]
  · exact (sum_zero _ _).eqTrans ((add_zero _).eqSymm.eqTrans (congrAdd (sum_zero _ _) (sum_zero _ _)).eqSymm)
  · refine (sum_succ' _ (var 0) (var 1)).eqTrans ?_
    rw [inst2_addBody]
    refine withEq Prf.hyp0 fun e₁ => withEq (sum_succ' f (var 0) (var 1)) fun e₂ =>
      withEq (sum_succ' g (var 0) (var 1)) fun e₃ => ?_
    apply deriveNat; ipra_simps; rw [e₁, e₂, e₃]; ring

theorem sum_add (f g : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (addBody f g)) M x ≐ ap2 (sumF f) M x + ap2 (sumF g) M x := by
  have h := inst (Γ := Γ) (sum_add₀ f g) (![M, x] : Fin 2 → PTm n)
  simpa using h

/-- Sums agree when the bodies agree below the bound (with possibly different parameters). -/
theorem sum_congr_bounded (f g : PTm 2) (x y N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF g) N y := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF f) (var 0) (Syn.shift x) ≐ ap2 (sumF g) (var 0) (Syn.shift y)
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simpa [P] using (sum_zero (Γ := Γ) f x).eqTrans (sum_zero g y).eqSymm
    · simp only [P, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ((sum_succ' f (var 0) _).eqTrans (.eqTrans ?_ (sum_succ' g (var 0) _).eqSymm))
      exact congrAdd Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0)
  simpa [P] using atBound

theorem term_le_sum (f : PTm 2) {i M x : PTm n} (h : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] le (inst2 f i x) (ap2 (sumF f) M x) :=
  sum_term_le f h

/-- A pointwise scalar factor can be pulled outside a bounded sum. -/
theorem sum_scale_bounded (h f : PTm 2) (N K x y : PTm n)
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 h (var 0) (Syn.shift y) ≐ Syn.shift K * inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N y ≐ K * ap2 (sumF f) N x := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF h) (var 0) (Syn.shift y) ≐ Syn.shift K * ap2 (sumF f) (var 0) (Syn.shift x)
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have base := (sum_zero (Γ := Γ) h y).eqTrans
        ((congrMul (.eqRefl K) (sum_zero f x)).eqTrans (mul_zero K)).eqSymm
      simpa [P] using base
    · simp only [P, Fm.subst_eq, subst_ap2, PTm.subst_mul, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ((sum_succ' h (var 0) _).eqTrans ?_)
      refine (congrAdd Prf.hyp1 (.impE hp.allOpen.wk.wk Prf.hyp0)).eqTrans ?_
      exact (mul_add _ _ _).eqSymm.eqTrans (congrMul (.eqRefl _) (sum_succ' f (var 0) _).eqSymm)
  simpa [P] using atBound

/-! ## Adding sums with separate parameters -/

namespace PairedSum

/-- `f(i, fst z)`. -/
def fstB (f : PTm 2) : PTm 2 := Syn.subst ![var 0, fstT (var 1)] f
/-- `f(i, snd z)`. -/
def sndB (f : PTm 2) : PTm 2 := Syn.subst ![var 0, sndT (var 1)] f

theorem inst2_fstB (f : PTm 2) (i z : PTm n) : inst2 (fstB f) i z = inst2 f i (fstT z) := by
  simp only [inst2, fstB, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp

theorem inst2_sndB (f : PTm 2) (i z : PTm n) : inst2 (sndB f) i z = inst2 f i (sndT z) := by
  simp only [inst2, sndB, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp

/-- `f(i, fst z) + g(i, snd z)`. -/
def mixB (f g : PTm 2) : PTm 2 := addBody (fstB f) (sndB g)

theorem mix_at (f g : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (mixB f g) i (pairT x y) ≐ inst2 f i x + inst2 g i y := by
  rw [mixB, inst2_addBody, inst2_fstB, inst2_sndB]
  exact congrAdd (congrInst2 f (.eqRefl _) (fst_pair x y)) (congrInst2 g (.eqRefl _) (snd_pair x y))

/-- `Σ_{i<N} (f(i, x) + g(i, y)) = Σ_{i<N} f(i, x) + Σ_{i<N} g(i, y)`. -/
theorem sum_mix (f g : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (mixB f g)) N (pairT x y) ≐ ap2 (sumF f) N x + ap2 (sumF g) N y := by
  have shifted : Syn.shift (pairT x y) = pairT (Syn.shift x) (Syn.shift y) := by simp [Syn.shift]
  have cf : Γ ⊢[PRAAx] ap2 (sumF (fstB f)) N (pairT x y) ≐ ap2 (sumF f) N x := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [shifted, inst2_fstB]
    exact congrInst2 f (.eqRefl _) (fst_pair _ _)
  have cg : Γ ⊢[PRAAx] ap2 (sumF (sndB g)) N (pairT x y) ≐ ap2 (sumF g) N y := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [shifted, inst2_sndB]
    exact congrInst2 g (.eqRefl _) (snd_pair _ _)
  exact (sum_add (fstB f) (sndB g) N (pairT x y)).eqTrans (congrAdd cf cg)

end PairedSum

namespace GeometricSum

private abbrev powers : PTm 2 := pw (var 1) (var 0)

private theorem inst2_powers (i b : PTm n) : inst2 powers i b = pw b i := by simp [inst2, powers]

/-- Shifting a geometric sum multiplies its tail by the base. -/
theorem sum_pow_succ (b N : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF powers) (succ N) b ≐ b * ap2 (sumF powers) N b + one := by
  have scaled := sum_scale_bounded (Γ := Γ) (shiftBody powers) powers N b b b (.allI (.impI (by
    rw [inst2_shiftBody, inst2_powers, inst2_powers]
    exact (pw_succ _ _).eqTrans (mul_comm _ _))))
  have first : Γ ⊢[PRAAx] inst2 powers zero b ≐ one := by
    rw [inst2_powers]
    exact pw_zero b
  exact (sum_shift powers N b).eqTrans ((congrAdd first scaled).eqTrans (add_comm _ _))

/-- The cleared geometric-sum identity for a summand that equals `b^i` below the bound. -/
theorem sum_eq_pow (f : PTm 2) (N x : PTm n) {a b : PTm n} (hb : Γ ⊢[PRAAx] b ≐ a + one)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ pw (Syn.shift b) (var 0)))) :
    Γ ⊢[PRAAx] a * ap2 (sumF f) N x + one ≐ pw b N := by
  let total := ap2 (sumF powers) N b
  have sums := sum_congr_bounded f powers x b N (.allI (.impI (by
    rw [inst2_powers]
    exact .impE h.allOpen.wk Prf.hyp0)))
  have last : Γ ⊢[PRAAx] ap2 (sumF powers) (succ N) b ≐ total + pw b N := by
    have step := sum_succ' (Γ := Γ) powers N b
    rw [inst2_powers] at step
    exact step
  have distribute : Γ ⊢[PRAAx] b * total + one ≐ total + (a * total + one) := by
    have scale := (congrMul hb (.eqRefl total)).eqTrans (add_mul a one total)
    exact (congrAdd (scale.eqTrans ((congrAdd (.eqRefl _) (one_mul _)).eqTrans (add_comm _ _)))
      (.eqRefl _)).eqTrans (add_assoc _ _ _)
  refine (congrAdd (congrMul (.eqRefl _) sums) (.eqRefl _)).eqTrans (add_left_cancel (a := total) ?_)
  exact distribute.eqSymm.eqTrans ((sum_pow_succ b N).eqSymm.eqTrans last)

end GeometricSum

end LeanProofs.IPRA
