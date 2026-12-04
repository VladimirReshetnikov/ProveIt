import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.TauLogAbel

/-!
# Floor telescoping and the cube identity (`pnt_ipra_constructive_2026-11-14`, towards `sb:symmetry`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, proof of Lemma `sb:symmetry`:
"a finite rectangle comparison gives `Σ_{d≤x} d^{−3/4} ≤ 1 + ∫_1^x t^{−3/4} dt ≤ 4x^{1/4}`. Consequently the last
error is at most `1280x`." The integer route to these sublinear sums is a layer-cake count over fourth roots,
whose two arithmetic ingredients are proved here:

* `cube_sum`: `Σ_{j<N} (3j² + 3j + 1) = N³`;
* `floor_step`: `⌊x/(N+1)²⌋ + ⌊x/(N+1)⌋ ≤ ⌊x/N⌋` for `N ≥ 1`
  (`(1/(N+1)² + 1/(N+1)) N ≤ 1` and `⌊a⌋ + ⌊b⌋ ≤ ⌊a + b⌋`);
* `floor_square_sum`: `Σ_{j≤N} ⌊x/j²⌋ ≤ 2x` — the integer form of `ζ(2) ≤ 2`, by telescoping `floor_step`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.FloorTelescope

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.TauLogAbel (quo_one')
open LeanProofs.IPRA.DiophantineNumberTheory.HurwitzLoop (quo_mul_le)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The cube identity -/

/-- `3j² + 3j + 1`. -/
abbrev cB : PTm 2 := succ (succ two * (var 0 * var 0 + var 0))

theorem inst2_cB (j x : PTm n) : inst2 cB j x = succ (succ two * (j * j + j)) := by simp [inst2]

/-- `Σ_{j<N} (3j² + 3j + 1) = N³`. -/
theorem cube_sum (N x : PTm n) : Γ ⊢[PRAAx] ap2 (sumF cB) N x ≐ N * N * N := by
  let cube : PTm 2 := var 0 * var 0 * var 0
  have increments : Γ ⊢[PRAAx] ap2 (sumF (shiftBody cube)) N x ≐ ap2 (sumF cube) N x + ap2 (sumF cB) N x := by
    refine (sum_congr_bounded (shiftBody cube) (addBody cube cB) x x N
      (.allI (.impI ?_))).eqTrans (sum_add _ _ _ _)
    rw [inst2_shiftBody, inst2_addBody, inst2_cB]
    simp only [cube, inst2, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero]
    ipra_ring
  have balance := sum_shift_balance (Γ := Γ) cube N x
  simp only [cube, inst2, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero] at balance
  ipra_lc natEq balance - natEq increments

/-! ## Floor telescoping -/

theorem sq_pos (N : PTm n) : Γ ⊢[PRAAx] succ N * succ N ≐ succ (pred (succ N * succ N)) :=
  Common.pos_mul (Common.succ_pos N) (Common.succ_pos N)

/-- `⌊x/(N+1)²⌋ + ⌊x/(N+1)⌋ ≤ ⌊x/N⌋` for `N ≥ 1`. -/
theorem floor_step {N : PTm n} (x : PTm n) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] le (quo x (succ N * succ N) + quo x (succ N)) (quo x N) := by
  have squarePos := sq_pos (Γ := Γ) N
  refine le_quo_of_mul_le hN (Common.mul_cancel_le (Common.one_le_of_pos squarePos) ?_)
  have squareBound := le_scale N (quo_mul_le (x := x) squarePos)
  have linearBound := le_scale (N * succ N) (quo_mul_le (Γ := Γ) (x := x) (Common.succ_pos N))
  have budget := le_congr (add_comm _ _) (succ_mul N (succ N)).eqSymm
    (add_le_add_left (N * succ N) (le_succ_self (Γ := Γ) N))
  have scaled := le_congr (add_mul _ _ _) (.eqRefl _) (mul_le_mul_right x budget)
  exact le_congr (by ipra_ring) (.eqRefl _) (le_trans (Common.add_le_add squareBound linearBound) scaled)

/-- The body `⌊x/(j+1)²⌋`. -/
abbrev qB : PTm 2 := quo (var 1) (succ (var 0) * succ (var 0))

theorem inst2_qB (j x : PTm n) : inst2 qB j x = quo x (succ j * succ j) := by simp [inst2]

/-- `Σ_{j≤k+1} ⌊x/j²⌋ ≤ 2x`. -/
theorem floor_square_sum (k x : PTm n) : Γ ⊢[PRAAx] le (ap2 (sumF qB) (succ k) x) (two * x) := by
  let g : PTm 2 := quo (var 1) (succ (var 0))
  have h := sum_le_of_decrease (Γ := Γ) (shiftBody qB) g k x (.allI (.impI (by
    rw [inst2_shiftBody, inst2_qB]
    simpa [g, inst2] using floor_step (Syn.shift x) (Common.succ_pos (var 0)))))
  have first : Γ ⊢[PRAAx] inst2 g zero x ≐ x := by simpa [g, inst2] using quo_one' (Γ := Γ) x
  have qFirst := (congrAp2 quoF (.eqRefl x) (one_mul (Γ := Γ) one)).eqTrans (quo_one' x)
  have sumWithFirst := sum_shift (Γ := Γ) qB k x
  rw [inst2_qB] at sumWithFirst
  have tailBound := le_congr (.eqRefl _) first (le_trans (le_add_right _ _) h)
  have sumRead := sumWithFirst.eqTrans (congrAdd qFirst (.eqRefl _))
  have twice := (succ_mul (Γ := Γ) one x).eqTrans (congrAdd (one_mul x) (.eqRefl x))
  exact le_congr sumRead.eqSymm twice.eqSymm (Common.add_le_add (le_refl x) tailBound)

end LeanProofs.IPRA.AnalyticNumberTheory.FloorTelescope
