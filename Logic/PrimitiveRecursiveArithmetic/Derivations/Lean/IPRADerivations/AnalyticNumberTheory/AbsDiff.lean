import IPRADerivations.AnalyticNumberTheory.SymmetryBound

/-!
# The natural distance `|a − b|` (`pnt_ipra_constructive_2026-11-14`, towards `sb:weighted-sum`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `lean_plan.tex` §"An exact arithmetic statement":
"`dist(a, b) = (a ∸ b) + (b ∸ a)`, where `∸` is truncated subtraction". Selberg's weighted inequality
(`selberg.tex`, `sb:weighted-sum`) and its successors take absolute values `|R(x/n)|` inside finite sums, so they
need the distance as a term. This module develops its order calculus once:

* `absd_le`: `a ≤ b + c` and `b ≤ a + c` give `|a − b| ≤ c`; `le_absd_l`/`le_absd_r`: `a ≤ b + |a − b|`,
  `b ≤ a + |a − b|` — together, `|a − b| ≤ c` is equivalent to the two one-sided bounds;
* `absd_symm`, `absd_triangle`, `absd_add` (`|(a + b) − (c + d)| ≤ |a − c| + |b − d|`), `absd_scale`
  (`|ka − kb| ≤ k|a − b|`), `scale_absd` (`k|a − b| ≤ |ka − kb|`), `absd_shift` (`|(a + e) − (b + e)| ≤ |a − b|`);
* `absd_sum`: `|Σ f − Σ g| ≤ Σ |f − g|` for two sum bodies with a common parameter.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff

open_ipra exports

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|a − b| = (a ∸ b) + (b ∸ a)`. -/
abbrev absd (a b : PTm n) : PTm n := monus a b + monus b a

theorem absd_le {a b c : PTm n} (h₁ : Γ ⊢[PRAAx] le a (b + c)) (h₂ : Γ ⊢[PRAAx] le b (a + c)) :
    Γ ⊢[PRAAx] le (absd a b) c := by
  refine .orE (le_total a b) ?_ ?_
  · exact le_congr ((congrAdd Prf.hyp0 (.eqRefl _)).eqTrans (zero_add _)).eqSymm (.eqRefl _)
      (Order.monus_le_of_le_add h₂.wk)
  · exact le_congr ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _)).eqSymm (.eqRefl _)
      (Order.monus_le_of_le_add h₁.wk)

theorem le_absd_l (a b : PTm n) : Γ ⊢[PRAAx] le a (b + absd a b) :=
  le_trans (Common.le_add_monus a b)
    (le_congr (.eqRefl _) (add_assoc _ _ _) (le_add_right _ _))

theorem le_absd_r (a b : PTm n) : Γ ⊢[PRAAx] le b (a + absd a b) :=
  le_congr (.eqRefl _) (congrAdd (.eqRefl _) (add_comm _ _)) (le_absd_l b a)

theorem absd_symm (a b : PTm n) : Γ ⊢[PRAAx] absd a b ≐ absd b a := add_comm _ _

theorem absd_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] absd a b ≐ absd a' b' :=
  congrAdd (congrMonus ha hb) (congrMonus hb ha)

theorem absd_triangle (a b c : PTm n) : Γ ⊢[PRAAx] le (absd a c) (absd a b + absd b c) := by
  have p := le_absd_l (Γ := Γ) a b; have q := le_absd_l (Γ := Γ) b c
  have p' := le_absd_r (Γ := Γ) a b; have q' := le_absd_r (Γ := Γ) b c
  exact absd_le (by ipra_le sl p + sl q) (by ipra_le sl p' + sl q')

theorem absd_add (a b c d : PTm n) : Γ ⊢[PRAAx] le (absd (a + b) (c + d)) (absd a c + absd b d) := by
  have p := le_absd_l (Γ := Γ) a c; have q := le_absd_l (Γ := Γ) b d
  have p' := le_absd_r (Γ := Γ) a c; have q' := le_absd_r (Γ := Γ) b d
  exact absd_le (by ipra_le sl p + sl q) (by ipra_le sl p' + sl q')

theorem absd_shift (a b e : PTm n) : Γ ⊢[PRAAx] le (absd (a + e) (b + e)) (absd a b) := by
  have p := le_absd_l (Γ := Γ) a b; have p' := le_absd_r (Γ := Γ) a b
  exact absd_le (by ipra_le sl p) (by ipra_le sl p')

private theorem scaled_monus (k a b : PTm n) : Γ ⊢[PRAAx] monus (k * a) (k * b) ≐ k * monus a b := by
  refine .orE (le_total a b) ?_ ?_
  · exact (le_scale k Prf.hyp0).eqTrans (mul_eq_zero_of_right Prf.hyp0).eqSymm
  · have h : le b a :: Γ ⊢[PRAAx] le b a := Prf.hyp0
    exact Common.monus_of_eq (by ipra_lc 𝔞 k * natEq (eq_add_of_le h))

/-- Scaling both arguments scales their distance. -/
theorem absd_scale_eq (k a b : PTm n) : Γ ⊢[PRAAx] absd (k * a) (k * b) ≐ k * absd a b :=
  (congrAdd (scaled_monus k a b) (scaled_monus k b a)).eqTrans (mul_add _ _ _).eqSymm

theorem absd_scale (k a b : PTm n) : Γ ⊢[PRAAx] le (absd (k * a) (k * b)) (k * absd a b) :=
  le_congr (.eqRefl _) (absd_scale_eq k a b) (le_refl _)

theorem scale_absd (k a b : PTm n) : Γ ⊢[PRAAx] le (k * absd a b) (absd (k * a) (k * b)) :=
  le_congr (absd_scale_eq k a b) (.eqRefl _) (le_refl _)

/-! ## Sums -/

/-- `|f − g|` as a body. -/
abbrev adB (f g : PTm 2) : PTm 2 := absd f g

theorem inst2_adB (f g : PTm 2) (k y : PTm n) : inst2 (adB f g) k y = absd (inst2 f k y) (inst2 g k y) := by
  simp [inst2]

/-- `|Σ_{k<N} f(k) − Σ_{k<N} g(k)| ≤ Σ_{k<N} |f(k) − g(k)|`. -/
theorem absd_sum (f g : PTm 2) (N y : PTm n) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF f) N y) (ap2 (sumF g) N y)) (ap2 (sumF (adB f g)) N y) := by
  let I : Fm PTm 2 := le (absd (ap2 (sumF f) (var 0) (var 1)) (ap2 (sumF g) (var 0) (var 1)))
    (ap2 (sumF (adB f g)) (var 0) (var 1))
  have bound : ([] : List (Fm PTm 2)) ⊢[PRAAx] I := by
    ipra_ind (le_QF _ _) [I, subst_le, subst_ap2]
    · exact le_congr ((absd_congr (sum_zero f _) (sum_zero g _)).eqTrans
          ((congrAdd (monus_zero _) (monus_zero _)).eqTrans (zero_add _))).eqSymm
        (sum_zero _ _).eqSymm (le_refl _)
    · have first := absd_congr (sum_succ' (Γ := [I]) f (var 0) (var 1)) (sum_succ' g (var 0) (var 1))
      have next := sum_succ' (Γ := [I]) (adB f g) (var 0) (var 1)
      rw [inst2_adB] at next
      exact le_congr first.eqSymm next.eqSymm
        (le_trans (absd_add _ _ _ _) (add_le_add₂ Prf.hyp0 (le_refl _)))
  simpa [I] using inst (Γ := Γ) bound (![N, y] : Fin 2 → PTm n)

end LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff

export_ipra AnalyticNumberTheory.AbsDiff (absd absd_le absd_sum adB inst2_adB le_absd_l le_absd_r scale_absd)
