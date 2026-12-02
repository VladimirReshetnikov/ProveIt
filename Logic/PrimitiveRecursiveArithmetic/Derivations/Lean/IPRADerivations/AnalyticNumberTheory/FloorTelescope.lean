import IPRADerivations.AnalyticNumberTheory.TauLogAbel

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
  pos_of_lt_zero (le_of_eq_add (d := N * N + two * N) (by ipra_ring))

/-- `⌊x/(N+1)²⌋ + ⌊x/(N+1)⌋ ≤ ⌊x/N⌋` for `N ≥ 1`. -/
theorem floor_step {N : PTm n} (x : PTm n) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] le (quo x (succ N * succ N) + quo x (succ N)) (quo x N) := by
  refine le_quo_of_mul_le hN ?_
  have f1 := le_scale N (quo_mul_le (x := x) (sq_pos (Γ := Γ) N))
  have f2 := le_scale (N * succ N) (quo_mul_le (x := x) (congrSucc (pred_succ N).eqSymm : Γ ⊢[PRAAx] succ N ≐ succ (pred (succ N))))
  refine mul_le_cancel (d' := N * N + two * N) ?_
  have c : Γ ⊢[PRAAx] le (succ (N * N + two * N) * (N * (quo x (succ N * succ N) + quo x (succ N))))
      (succ (N * N + two * N) * x) := by
    ipra_le sl f1 + sl f2 + 𝔞 x
  exact c

/-- The body `⌊x/(j+1)²⌋`. -/
abbrev qB : PTm 2 := quo (var 1) (succ (var 0) * succ (var 0))

theorem inst2_qB (j x : PTm n) : inst2 qB j x = quo x (succ j * succ j) := by simp [inst2]

/-- `Σ_{j≤k+1} ⌊x/j²⌋ ≤ 2x`. -/
theorem floor_square_sum (k x : PTm n) : Γ ⊢[PRAAx] le (ap2 (sumF qB) (succ k) x) (two * x) := by
  let g : PTm 2 := quo (var 1) (succ (var 0))
  have compared := sum_le_params (Γ := Γ) (addBody (shiftBody qB) (shiftBody g)) g x x k
    (.allI (.impI (by
      rw [inst2_addBody, inst2_shiftBody, inst2_shiftBody, inst2_qB]
      simpa [g, inst2] using floor_step (Syn.shift x) (Common.succ_pos (var 0)))))
  have h := le_congr (sum_add (shiftBody qB) (shiftBody g) k x) (.eqRefl _) compared
  have first : Γ ⊢[PRAAx] inst2 g zero x ≐ x := by simpa [g, inst2] using quo_one' (Γ := Γ) x
  have qFirst := (congrAp2 quoF (.eqRefl x) (one_mul (Γ := Γ) one)).eqTrans (quo_one' x)
  have sumWithFirst := sum_shift (Γ := Γ) qB k x
  rw [inst2_qB] at sumWithFirst
  ipra_le sl h + sl (zero_le (Γ := Γ) (inst2 g k x)) with
    natEq sumWithFirst + natEq qFirst + natEq first - natEq (sum_shift_balance (Γ := Γ) g k x)

end LeanProofs.IPRA.AnalyticNumberTheory.FloorTelescope
