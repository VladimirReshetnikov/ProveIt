import IPRADerivations.AnalyticNumberTheory.GRH.GroupAlgebraEval
import IPRADerivations.AnalyticNumberTheory.GRH.GroupAlgebraAverage

/-!
# GRH in iPRA, step 63: the evaluator table and the eigenvalues of the regularized vector

The formal chapter `dsk:group-evaluator` of the translation report (`disks.tex`, lines 977–1012)
works with the table `A_N = Σ_{n≤N, (n,q)=1} w_n [n mod q]` of a weight sequence `w` and with the
regularized truncation `U_g = A_g + ((u − 2) Σ_h A_h + μ N w_N)/v` (`v = φ(q)`, `μ = v/q`,
`u = a/b`): at a nonprincipal character it gives the ordinary truncated series, and at the principal
character the eigenvalue `(u − 1) Â_N + μ N w_N`. Multiplied by `b q v` (and `μ q = v`), the
regularized vector is the signed element `(Ũ⁺, Ũ⁻)` with

    Ũ⁺(g) = b q v · A(g) + b v N w_N · S(g),        Ũ⁻(g) = q (2b − a) (Σ_h A(h)) · S(g),

where `S = gaUnitB` is the norm element of `GRH/GroupAlgebra` (`S(g) = [gcd(g, q) = 1]`). Only real
characters `χ = χ⁺ − χ⁻` (`GRH/GroupAlgebraEval`) are evaluated; the analytic error bounds of the
evaluator are not part of this module. The weights are an arbitrary body `W` read at `(n, y)`.

**Packings.**

* `tabB W` (the table `A`), read at the residue `c` and the parameter `tabPar N q y = ⟨N, ⟨q, y⟩⟩`:
  `A(c) = Σ_{n<N} [gcd(n+1, q) = 1] · ([(n+1) mod q = c] · W(n+1, y))`. It is `Core/Fubini.oB` of the
  cell `tabCellB W` (variables `0 = c`, `1 = n`, `2 = ⟨q, y⟩`), so `n + 1` runs over `1, …, N`.
* `regPB W`, `regMB W` (`Ũ⁺`, `Ũ⁻`), read at `regPar N q y a b = ⟨⟨N, ⟨q, y⟩⟩, ⟨a, b⟩⟩`:
  `Ũ⁺(c) = regKt q b · A(c) + regKp W N q y b · S(c, q)`, `Ũ⁻(c) = regKm W N q y a b · S(c, q)`, with
  `regKt q b = b q φ(q)`, `regKp W N q y b = b φ(q) N W(N, y)` and
  `regKm W N q y a b = q (2b ∸ a) Σ_{c<q} A(c)` (truncated subtraction; meaningful for `a ≤ 2b`).
* The weighted truncated character series `Σ_{n<N} [gcd(n+1, q) = 1] W(n+1, y) χ((n+1) mod q, t)` is
  the sum of `tabSerB W χ` at `⟨q, ⟨y, t⟩⟩`; the mass `Σ_{n<N} [gcd(n+1, q) = 1] W(n+1, y)` is the sum
  of `tabMassB W` at `⟨q, y⟩`.

**Results** (all for arbitrary bodies `W`, `χ⁺`, `χ⁻`; no character hypotheses unless stated).

1. `tab_eval_pos`, `tab_eval_neg` (`q ≥ 1`): `evP (A, 0) = Σ_n [..] W(n+1) χ⁺((n+1) mod q)` and the
   same for `evM` with `χ⁻` (exchange `Σ_c Σ_n` with `fubini`, collapse `Σ_c [(n+1) mod q = c] χ(c)`
   with `ga_sum_single`); `tab_mass`: `Σ_{c<q} A(c) = Σ_n [gcd(n+1, q) = 1] W(n+1, y)`.
2. `tab_off_units` (`q ≥ 1`): `A(c) = 0` when `gcd(c, q) ≠ 1`, in the shape of `ga_avg`'s hypothesis.
   It comes from the exact identity `A(c) = S(c) · A(c)` (`et_tab_unit_factor`), proved termwise from
   `gcd((n+1) mod q, q) = gcd(n+1, q)` (`Multiplicative.gcd_rem`).
3. `reg_eval_mean_zero_pos`, `reg_eval_mean_zero_neg`, `reg_eval_mean_zero`: if
   `Σ_c S(c) χ⁺(c) = Σ_c S(c) χ⁻(c)`, then
   `evP (Ũ⁺, Ũ⁻) = b q v · evP (A, 0) + K` and `evM (Ũ⁺, Ũ⁻) = b q v · evM (A, 0) + K` with the same
   term `K = regK W χ⁺ N q y a b t = (regKp + regKm) · Σ_c S(c) χ⁺(c)`: the signed value of `Ũ` at `χ`
   is `b q v` times the truncated series.
4. `reg_eval_principal_pos`, `reg_eval_principal_neg` (`χ⁺ = S`, `χ⁻ = 0`, `t = q`, `q ≥ 1`):
   `evP = b q v · ΣA + (b v N W(N)) · v` and `evM = (q (2b ∸ a) ΣA) · v`, i.e. the signed value is
   `b q v ((u − 1) ΣA + μ N w_N)`. Here `Σ_c A(c) S(c) = ΣA` (target 2), `Σ_c S(c)² = φ(q)`.
5. `tab_avg` (`q ≥ 2`, `c < q`): `(S ∗ A)(c) = (Σ_c A(c)) · S(c)` (`ga_avg` and target 2), i.e.
   `E ∗ A = (ΣA / v) S`, the step by which the report's `U = (e − E) ∗ A + E ∗ ((s−1) A + μ N^(1−s) e)`
   reduces to the coefficient formula above; `tab_avg_mass` rewrites `ΣA` by `tab_mass`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_le absd_sum absd_scale adB inst2_adB)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Definitions -/

/-- The table cell `[gcd(n+1, q) = 1] · ([(n+1) mod q = c] · W(n+1, y))`: variables `0 = c`, `1 = n`,
`2 = ⟨q, y⟩`. -/
def tabCellB (W : PTm 2) : PTm 3 :=
  eqb (gcd (succ (var 1)) (fstT (var 2))) (succ zero) *
    (eqb (rem (succ (var 1)) (fstT (var 2))) (var 0) * inst2 W (succ (var 1)) (sndT (var 2)))

/-- The table `A(c) = Σ_{n<N} cell(c, n, ⟨q, y⟩)`, read at `⟨N, ⟨q, y⟩⟩`. -/
abbrev tabB (W : PTm 2) : PTm 2 := oB (tabCellB W)

/-- The parameter `⟨N, ⟨q, y⟩⟩` of the table. -/
abbrev tabPar (N q y : PTm k) : PTm k := pairT N (pairT q y)

/-- The weighted cell `cell(c, n) · χ(c, t)`: variables `0 = c`, `1 = n`, `2 = ⟨q, ⟨y, t⟩⟩`. -/
def tabWCellB (W χ : PTm 2) : PTm 3 :=
  (eqb (gcd (succ (var 1)) (fstT (var 2))) (succ zero) *
      (eqb (rem (succ (var 1)) (fstT (var 2))) (var 0) * inst2 W (succ (var 1)) (fstT (sndT (var 2))))) *
    inst2 χ (var 0) (sndT (sndT (var 2)))

/-- The term `[gcd(n+1, q) = 1] · W(n+1, y) · χ((n+1) mod q, t)` of the truncated character series:
variable `0 = n`, variable `1 = ⟨q, ⟨y, t⟩⟩`. -/
def tabSerB (W χ : PTm 2) : PTm 2 :=
  (eqb (gcd (succ (var 0)) (fstT (var 1))) (succ zero) * inst2 W (succ (var 0)) (fstT (sndT (var 1)))) *
    inst2 χ (rem (succ (var 0)) (fstT (var 1))) (sndT (sndT (var 1)))

/-- The term `[gcd(n+1, q) = 1] · W(n+1, y)` of the mass: variable `0 = n`, variable `1 = ⟨q, y⟩`. -/
def tabMassB (W : PTm 2) : PTm 2 :=
  eqb (gcd (succ (var 0)) (fstT (var 1))) (succ zero) * inst2 W (succ (var 0)) (sndT (var 1))

/-- The parameter `⟨⟨N, ⟨q, y⟩⟩, ⟨a, b⟩⟩` of the regularized vector. -/
abbrev regPar (N q y a b : PTm k) : PTm k := pairT (tabPar N q y) (pairT a b)

/-- The coefficient `b q φ(q)` of the table in `Ũ⁺`. -/
abbrev regKt (q b : PTm k) : PTm k := b * q * Totient.phi q

/-- The coefficient `b φ(q) N W(N, y)` of `S` in `Ũ⁺`. -/
abbrev regKp (W : PTm 2) (N q y b : PTm k) : PTm k := b * Totient.phi q * N * inst2 W N y

/-- The coefficient `q (2b ∸ a) Σ_{c<q} A(c)` of `S` in `Ũ⁻`. -/
abbrev regKm (W : PTm 2) (N q y a b : PTm k) : PTm k :=
  q * monus (two * b) a * ap2 (sumF (tabB W)) q (tabPar N q y)

/-- `Ũ⁺(c) = b q φ(q) · A(c) + b φ(q) N W(N, y) · S(c)`, read at `⟨⟨N, ⟨q, y⟩⟩, ⟨a, b⟩⟩`. -/
def regPB (W : PTm 2) : PTm 2 :=
  (sndT (sndT (var 1)) * fstT (sndT (fstT (var 1))) * Totient.phi (fstT (sndT (fstT (var 1))))) *
      inst2 (tabB W) (var 0) (fstT (var 1)) +
    (sndT (sndT (var 1)) * Totient.phi (fstT (sndT (fstT (var 1)))) * fstT (fstT (var 1)) *
        inst2 W (fstT (fstT (var 1))) (sndT (sndT (fstT (var 1))))) *
      inst2 gaUnitB (var 0) (fstT (sndT (fstT (var 1))))

/-- `Ũ⁻(c) = q (2b ∸ a) (Σ_h A(h)) · S(c)`, read at `⟨⟨N, ⟨q, y⟩⟩, ⟨a, b⟩⟩`. -/
def regMB (W : PTm 2) : PTm 2 :=
  (fstT (sndT (fstT (var 1))) * monus (two * sndT (sndT (var 1))) (fstT (sndT (var 1))) *
      ap2 (sumF (tabB W)) (fstT (sndT (fstT (var 1)))) (fstT (var 1))) *
    inst2 gaUnitB (var 0) (fstT (sndT (fstT (var 1))))

/-- The common constant part `(b φ(q) N W(N, y) + q (2b ∸ a) ΣA) · Σ_{c<q} S(c) χ⁺(c, t)` of the two
evaluations of `Ũ` at a mean-zero character. -/
abbrev regK (W χp : PTm 2) (N q y a b t : PTm k) : PTm k :=
  (regKp W N q y b + regKm W N q y a b) * ap2 (sumF (gaEvB gaUnitB χp)) q (pairT q t)

/-! ## Substitution lemmas -/

theorem inst3_tabCellB (W : PTm 2) (c n z : PTm k) :
    inst3 (tabCellB W) c n z = eqb (gcd (succ n) (fstT z)) (succ zero) *
      (eqb (rem (succ n) (fstT z)) c * inst2 W (succ n) (sndT z)) := by
  first
  | (simp only [inst3, tabCellB, PTm.subst_mul, subst_eqb, subst_ex2, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; done)
  | (simp only [inst3, tabCellB, PTm.subst_mul, subst_eqb, subst_ex2, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rfl)
  | (simp [inst3, tabCellB]; done)

theorem inst3_tabWCellB (W χ : PTm 2) (c n z : PTm k) :
    inst3 (tabWCellB W χ) c n z = (eqb (gcd (succ n) (fstT z)) (succ zero) *
      (eqb (rem (succ n) (fstT z)) c * inst2 W (succ n) (fstT (sndT z)))) * inst2 χ c (sndT (sndT z)) := by
  first
  | (simp only [inst3, tabWCellB, PTm.subst_mul, subst_eqb, subst_ex2, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; done)
  | (simp only [inst3, tabWCellB, PTm.subst_mul, subst_eqb, subst_ex2, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rfl)
  | (simp [inst3, tabWCellB]; done)

theorem inst2_tabSerB (W χ : PTm 2) (n z : PTm k) :
    inst2 (tabSerB W χ) n z = (eqb (gcd (succ n) (fstT z)) (succ zero) * inst2 W (succ n) (fstT (sndT z))) *
      inst2 χ (rem (succ n) (fstT z)) (sndT (sndT z)) := by
  show Syn.subst ![n, z] (tabSerB W χ) = _
  first
  | (simp only [tabSerB, PTm.subst_mul, subst_eqb, subst_ex2, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp only [tabSerB, PTm.subst_mul, subst_eqb, subst_ex2, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]; rfl)
  | (simp [tabSerB]; done)

theorem inst2_tabMassB (W : PTm 2) (n z : PTm k) :
    inst2 (tabMassB W) n z = eqb (gcd (succ n) (fstT z)) (succ zero) * inst2 W (succ n) (sndT z) := by
  show Syn.subst ![n, z] (tabMassB W) = _
  first
  | (simp only [tabMassB, PTm.subst_mul, subst_eqb, subst_ex2, subst_fstT, subst_sndT, subst_inst2,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp only [tabMassB, PTm.subst_mul, subst_eqb, subst_ex2, subst_fstT, subst_sndT, subst_inst2,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]; rfl)
  | (simp [tabMassB]; done)

theorem inst2_regPB (W : PTm 2) (c R : PTm k) :
    inst2 (regPB W) c R =
      (sndT (sndT R) * fstT (sndT (fstT R)) * Totient.phi (fstT (sndT (fstT R)))) * inst2 (tabB W) c (fstT R) +
        (sndT (sndT R) * Totient.phi (fstT (sndT (fstT R))) * fstT (fstT R) *
            inst2 W (fstT (fstT R)) (sndT (sndT (fstT R)))) *
          inst2 gaUnitB c (fstT (sndT (fstT R))) := by
  show Syn.subst ![c, R] (regPB W) = _
  first
  | (simp only [regPB, PTm.subst_add, PTm.subst_mul, subst_ap2, subst_fstT, subst_sndT, subst_inst2,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp only [regPB, PTm.subst_add, PTm.subst_mul, subst_ap2, subst_fstT, subst_sndT, subst_inst2,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; rfl)
  | (simp [regPB]; done)

theorem inst2_regMB (W : PTm 2) (c R : PTm k) :
    inst2 (regMB W) c R =
      (fstT (sndT (fstT R)) * monus (two * sndT (sndT R)) (fstT (sndT R)) *
          ap2 (sumF (tabB W)) (fstT (sndT (fstT R))) (fstT R)) *
        inst2 gaUnitB c (fstT (sndT (fstT R))) := by
  show Syn.subst ![c, R] (regMB W) = _
  first
  | (simp only [regMB, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_fstT, subst_sndT, subst_inst2,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp only [regMB, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_fstT, subst_sndT, subst_inst2,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]; rfl)
  | (simp [regMB]; done)

/-! ## Shifts of the parameters and coefficients -/

theorem et_sh_tabPar (N q y : PTm k) :
    Syn.shift (tabPar N q y) = tabPar (Syn.shift N) (Syn.shift q) (Syn.shift y) := by
  show Syn.shift (pairT N (pairT q y)) = pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y))
  simp only [shift_pairT]

theorem et_sh_regPar (N q y a b : PTm k) :
    Syn.shift (regPar N q y a b) =
      regPar (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift a) (Syn.shift b) := by
  show Syn.shift (pairT (pairT N (pairT q y)) (pairT a b)) =
    pairT (pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y))) (pairT (Syn.shift a) (Syn.shift b))
  simp only [shift_pairT]

theorem et_sh_Kt (q b : PTm k) : Syn.shift (regKt q b) = regKt (Syn.shift q) (Syn.shift b) := by
  show Syn.shift (b * q * Totient.phi q) = Syn.shift b * Syn.shift q * Totient.phi (Syn.shift q)
  first
  | (simp only [Syn.shift, PTm.subst_mul, subst_ap2]; done)
  | (simp only [Syn.shift, PTm.subst_mul, subst_ap2]; rfl)
  | (simp [Syn.shift]; done)

theorem et_sh_Kp (W : PTm 2) (N q y b : PTm k) :
    Syn.shift (regKp W N q y b) = regKp W (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift b) := by
  show Syn.shift (b * Totient.phi q * N * inst2 W N y) =
    Syn.shift b * Totient.phi (Syn.shift q) * Syn.shift N * inst2 W (Syn.shift N) (Syn.shift y)
  first
  | (simp only [Syn.shift, PTm.subst_mul, subst_ap2, subst_inst2]; done)
  | (simp only [Syn.shift, PTm.subst_mul, subst_ap2, subst_inst2]; rfl)
  | (simp [Syn.shift]; done)

theorem et_sh_Km (W : PTm 2) (N q y a b : PTm k) :
    Syn.shift (regKm W N q y a b) =
      regKm W (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift a) (Syn.shift b) := by
  show Syn.shift (q * monus (two * b) a * ap2 (sumF (tabB W)) q (pairT N (pairT q y))) =
    Syn.shift q * monus (two * Syn.shift b) (Syn.shift a) *
      ap2 (sumF (tabB W)) (Syn.shift q) (pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y)))
  first
  | (simp only [Syn.shift, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]; done)
  | (simp only [Syn.shift, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]; rfl)
  | (simp [Syn.shift]; done)

/-! ## Reading the bodies at packed parameters -/

theorem et_cell_at (W : PTm 2) (c n q y : PTm k) :
    Γ ⊢[PRAAx] inst3 (tabCellB W) c n (pairT q y) ≐
      eqb (gcd (succ n) q) (succ zero) * (eqb (rem (succ n) q) c * inst2 W (succ n) y) := by
  rw [inst3_tabCellB]
  exact congrMul
    (Common.congrEqb (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl _) (fst_pair q y)) (.eqRefl _))
    (congrMul (Common.congrEqb (congrAp2 remF (.eqRefl _) (fst_pair q y)) (.eqRefl _))
      (congrInst2 W (.eqRefl _) (snd_pair q y)))

theorem et_wcell_at (W χ : PTm 2) (c n q y t : PTm k) :
    Γ ⊢[PRAAx] inst3 (tabWCellB W χ) c n (pairT q (pairT y t)) ≐
      (eqb (gcd (succ n) q) (succ zero) * (eqb (rem (succ n) q) c * inst2 W (succ n) y)) * inst2 χ c t := by
  rw [inst3_tabWCellB]
  have hq : Γ ⊢[PRAAx] fstT (pairT q (pairT y t)) ≐ q := fst_pair _ _
  have hy : Γ ⊢[PRAAx] fstT (sndT (pairT q (pairT y t))) ≐ y :=
    (congrFstT (snd_pair q (pairT y t))).eqTrans (fst_pair y t)
  have ht : Γ ⊢[PRAAx] sndT (sndT (pairT q (pairT y t))) ≐ t :=
    (congrSndT (snd_pair q (pairT y t))).eqTrans (snd_pair y t)
  exact congrMul
    (congrMul (Common.congrEqb (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl _) hq) (.eqRefl _))
      (congrMul (Common.congrEqb (congrAp2 remF (.eqRefl _) hq) (.eqRefl _)) (congrInst2 W (.eqRefl _) hy)))
    (congrInst2 χ (.eqRefl _) ht)

theorem et_ser_at (W χ : PTm 2) (n q y t : PTm k) :
    Γ ⊢[PRAAx] inst2 (tabSerB W χ) n (pairT q (pairT y t)) ≐
      (eqb (gcd (succ n) q) (succ zero) * inst2 W (succ n) y) * inst2 χ (rem (succ n) q) t := by
  rw [inst2_tabSerB]
  have hq : Γ ⊢[PRAAx] fstT (pairT q (pairT y t)) ≐ q := fst_pair _ _
  have hy : Γ ⊢[PRAAx] fstT (sndT (pairT q (pairT y t))) ≐ y :=
    (congrFstT (snd_pair q (pairT y t))).eqTrans (fst_pair y t)
  have ht : Γ ⊢[PRAAx] sndT (sndT (pairT q (pairT y t))) ≐ t :=
    (congrSndT (snd_pair q (pairT y t))).eqTrans (snd_pair y t)
  exact congrMul
    (congrMul (Common.congrEqb (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl _) hq) (.eqRefl _))
      (congrInst2 W (.eqRefl _) hy))
    (congrInst2 χ (congrAp2 remF (.eqRefl _) hq) ht)

theorem et_mass_at (W : PTm 2) (n q y : PTm k) :
    Γ ⊢[PRAAx] inst2 (tabMassB W) n (pairT q y) ≐ eqb (gcd (succ n) q) (succ zero) * inst2 W (succ n) y := by
  rw [inst2_tabMassB]
  exact congrMul
    (Common.congrEqb (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl _) (fst_pair q y)) (.eqRefl _))
    (congrInst2 W (.eqRefl _) (snd_pair q y))

/-- A cell of the table, read as a column term. -/
theorem et_cell_col (W : PTm 2) (c n q y : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB (tabCellB W)) c (pairT n (pairT q y)) ≐
      eqb (gcd (succ n) q) (succ zero) * (eqb (rem (succ n) q) c * inst2 W (succ n) y) :=
  (ga_col_at (tabCellB W) c n (pairT q y)).eqTrans (et_cell_at W c n q y)

/-- A cell of the table, read as a row term. -/
theorem et_cell_row (W : PTm 2) (n c q y : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (tabCellB W)) n (pairT c (pairT q y)) ≐
      eqb (gcd (succ n) q) (succ zero) * (eqb (rem (succ n) q) c * inst2 W (succ n) y) :=
  (ga_row_at (tabCellB W) c n (pairT q y)).eqTrans (et_cell_at W c n q y)

/-- A weighted cell, read as a column term. -/
theorem et_wcell_col (W χ : PTm 2) (c n q y t : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB (tabWCellB W χ)) c (pairT n (pairT q (pairT y t))) ≐
      (eqb (gcd (succ n) q) (succ zero) * (eqb (rem (succ n) q) c * inst2 W (succ n) y)) * inst2 χ c t :=
  (ga_col_at (tabWCellB W χ) c n (pairT q (pairT y t))).eqTrans (et_wcell_at W χ c n q y t)

/-- `A(c) = Σ_{n<N} row(n)`. -/
theorem et_tab_at (W : PTm 2) (c N q y : PTm k) :
    Γ ⊢[PRAAx] inst2 (tabB W) c (pairT N (pairT q y)) ≐ ap2 (sumF (rowB (tabCellB W))) N (pairT c (pairT q y)) :=
  oB_at (tabCellB W) c N (pairT q y)

/-! ## Small facts -/

/-- `S(c) = [gcd(c, q) = 1]` as a derivable equation. -/
theorem et_unit_at (c q : PTm k) : Γ ⊢[PRAAx] inst2 gaUnitB c q ≐ eqb (gcd c q) (succ zero) := by
  first
  | (rw [inst2_gaUnitB]; exact .eqRefl _)
  | (rw [inst2_gaUnitB])

/-- A bit is idempotent as a factor: `[a = b] X = [a = b] ([a = b] X)`. -/
theorem et_bit_idem (a b X : PTm k) : Γ ⊢[PRAAx] eqb a b * X ≐ eqb a b * (eqb a b * X) := by
  refine .orE (Common.eqb_zero_or_one a b) ?_ ?_
  · have h : ((eqb a b ≐ zero) :: Γ) ⊢[PRAAx] eqb a b ≐ zero := Prf.hyp0
    exact (mul_eq_zero_of_left (b := X) h).eqTrans (mul_eq_zero_of_left (b := eqb a b * X) h).eqSymm
  · have h : ((eqb a b ≐ one) :: Γ) ⊢[PRAAx] eqb a b ≐ one := Prf.hyp0
    have e : ((eqb a b ≐ one) :: Γ) ⊢[PRAAx] eqb a b * X ≐ X := (congrMul h (.eqRefl X)).eqTrans (one_mul X)
    exact congrMul (.eqRefl _) e.eqSymm

/-- `[a = b]² = [a = b]`. -/
theorem et_bit_sq (a b : PTm k) : Γ ⊢[PRAAx] eqb a b * eqb a b ≐ eqb a b := by
  refine .orE (Common.eqb_zero_or_one a b) ?_ ?_
  · have h : ((eqb a b ≐ zero) :: Γ) ⊢[PRAAx] eqb a b ≐ zero := Prf.hyp0
    exact (mul_eq_zero_of_left (b := eqb a b) h).eqTrans h.eqSymm
  · have h : ((eqb a b ≐ one) :: Γ) ⊢[PRAAx] eqb a b ≐ one := Prf.hyp0
    exact (congrMul h h).eqTrans ((one_mul (succ zero)).eqTrans h.eqSymm)

/-- `S(c)² = S(c)`. -/
theorem et_unit_sq (c q : PTm k) : Γ ⊢[PRAAx] inst2 gaUnitB c q * inst2 gaUnitB c q ≐ inst2 gaUnitB c q :=
  (congrMul (et_unit_at c q) (et_unit_at c q)).eqTrans ((et_bit_sq (gcd c q) (succ zero)).eqTrans (et_unit_at c q).eqSymm)

/-- `Σ_{c<q} f(c, u) · 0 = 0`. -/
theorem et_zero_weight (f : PTm 2) (q u t : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB f (zero : PTm 2))) q (pairT u t) ≐ zero := by
  refine sum_zero_of_all (gaEvB f (zero : PTm 2)) (pairT u t) (.allI ?_) q
  rw [shift_pairT]
  refine (gev_ev_at f (zero : PTm 2) (var 0) (Syn.shift u) (Syn.shift t)).eqTrans ?_
  rw [gev_inst2_zero]
  exact mul_eq_zero_of_right (.eqRefl _)

theorem et_ring_lin (K A L S X : PTm k) :
    Γ ⊢[PRAAx] (K * A + L * S) * X ≐ K * (A * X) + L * (S * X) := by ipra_ring

theorem et_ring_mz (K T P Q M : PTm k) :
    Γ ⊢[PRAAx] (K * T + P * M) + Q * M ≐ K * T + (P + Q) * M := by ipra_ring

/-! ## Target 1: the evaluation of the table is the truncated character series -/

/-- A weighted row term is `χ(c, t)` times the row term of the table. -/
theorem et_wcell_pt (W χ : PTm 2) (n c q y t : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (tabWCellB W χ)) n (pairT c (pairT q (pairT y t))) ≐
      inst2 χ c t * inst2 (rowB (tabCellB W)) n (pairT c (pairT q y)) :=
  (ga_row_at (tabWCellB W χ) c n (pairT q (pairT y t))).eqTrans ((et_wcell_at W χ c n q y t).eqTrans
    ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (et_cell_row W n c q y).eqSymm)))

/-- The coefficient `c`: `A(c) · χ(c, t) = Σ_{n<N} cell(c, n) χ(c, t)`. -/
theorem et_wcoef (W χ : PTm 2) (c N q y t : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaEvB (tabB W) χ) c (pairT (pairT N (pairT q y)) t) ≐
      inst2 (oB (tabWCellB W χ)) c (pairT N (pairT q (pairT y t))) := by
  have e1 : Γ ⊢[PRAAx] inst2 (gaEvB (tabB W) χ) c (pairT (pairT N (pairT q y)) t) ≐
      ap2 (sumF (rowB (tabCellB W))) N (pairT c (pairT q y)) * inst2 χ c t :=
    (gev_ev_at (tabB W) χ c (pairT N (pairT q y)) t).eqTrans (congrMul (et_tab_at W c N q y) (.eqRefl _))
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 (rowB (tabWCellB W χ)) (var 0) (Syn.shift (pairT c (pairT q (pairT y t)))) ≐
        Syn.shift (inst2 χ c t) * inst2 (rowB (tabCellB W)) (var 0) (Syn.shift (pairT c (pairT q y))))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, ga_sh_inst2]
    exact et_wcell_pt W χ (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift y) (Syn.shift t)
  have e2 : Γ ⊢[PRAAx] inst2 (oB (tabWCellB W χ)) c (pairT N (pairT q (pairT y t))) ≐
      inst2 χ c t * ap2 (sumF (rowB (tabCellB W))) N (pairT c (pairT q y)) :=
    (oB_at (tabWCellB W χ) c N (pairT q (pairT y t))).eqTrans
      (gev_sum_scale (rowB (tabWCellB W χ)) (rowB (tabCellB W)) (N := N) (K := inst2 χ c t)
        (x := pairT c (pairT q y)) (y := pairT c (pairT q (pairT y t))) hp)
  exact e1.eqTrans ((mul_comm _ _).eqTrans e2.eqSymm)

/-- The column `n`: `Σ_{c<q} cell(c, n) χ(c, t) = [gcd(n+1, q) = 1] W(n+1, y) χ((n+1) mod q, t)`. -/
theorem et_wcol (W χ : PTm 2) {n q y t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (pB (tabWCellB W χ)) n (pairT q (pairT q (pairT y t))) ≐
      inst2 (tabSerB W χ) n (pairT q (pairT y t)) := by
  have h1 : Γ ⊢[PRAAx] inst2 (pB (tabWCellB W χ)) n (pairT q (pairT q (pairT y t))) ≐
      ap2 (sumF (colB (tabWCellB W χ))) q (pairT n (pairT q (pairT y t))) :=
    ga_colSum_at (tabWCellB W χ) n q (pairT q (pairT y t))
  have hr : Γ ⊢[PRAAx] lt (rem (succ n) q) q := rem_lt (succ n) q hq
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (Syn.shift (rem (succ n) q) ≐ var 0) ⟶
      (inst2 (colB (tabWCellB W χ)) (var 0) (Syn.shift (pairT n (pairT q (pairT y t)))) ≐ zero))) := by
    simp only [shift_pairT, ga_sh_rem, shift_succ'']
    refine .allI (.impI (.impI ?_))
    exact (et_wcell_col W χ (var 0) (Syn.shift n) (Syn.shift q) (Syn.shift y) (Syn.shift t)).eqTrans
      (mul_eq_zero_of_left (mul_eq_zero_of_right (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0))))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (tabWCellB W χ))) q (pairT n (pairT q (pairT y t))) ≐
      inst2 (colB (tabWCellB W χ)) (rem (succ n) q) (pairT n (pairT q (pairT y t))) :=
    ga_sum_single (colB (tabWCellB W χ)) hr hz
  have hE : Γ ⊢[PRAAx] eqb (rem (succ n) q) (rem (succ n) q) * inst2 W (succ n) y ≐ inst2 W (succ n) y :=
    (congrMul (eqb_of_eq (.eqRefl (rem (succ n) q))) (.eqRefl _)).eqTrans (one_mul _)
  have h3 : Γ ⊢[PRAAx] inst2 (colB (tabWCellB W χ)) (rem (succ n) q) (pairT n (pairT q (pairT y t))) ≐
      (eqb (gcd (succ n) q) (succ zero) * inst2 W (succ n) y) * inst2 χ (rem (succ n) q) t :=
    (et_wcell_col W χ (rem (succ n) q) n q y t).eqTrans
      (congrMul (congrMul (.eqRefl _) hE) (.eqRefl _))
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (et_ser_at W χ n q y t).eqSymm))

/-- `Σ_{c<q} A(c) χ(c, t) = Σ_{n<N} [gcd(n+1, q) = 1] W(n+1, y) χ((n+1) mod q, t)` for `q ≥ 1`. -/
theorem tab_weighted (W χ : PTm 2) {N q y t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB (tabB W) χ)) q (pairT (tabPar N q y) t) ≐
      ap2 (sumF (tabSerB W χ)) N (pairT q (pairT y t)) := by
  have h1 : Γ ⊢[PRAAx] ap2 (sumF (gaEvB (tabB W) χ)) q (pairT (pairT N (pairT q y)) t) ≐
      ap2 (sumF (oB (tabWCellB W χ))) q (pairT N (pairT q (pairT y t))) := by
    refine sum_congr_bounded (gaEvB (tabB W) χ) (oB (tabWCellB W χ)) (pairT (pairT N (pairT q y)) t)
      (pairT N (pairT q (pairT y t))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact et_wcoef W χ (var 0) (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift t)
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (oB (tabWCellB W χ))) q (pairT N (pairT q (pairT y t))) ≐
      ap2 (sumF (pB (tabWCellB W χ))) N (pairT q (pairT q (pairT y t))) :=
    fubini (tabWCellB W χ) q N (pairT q (pairT y t))
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (pB (tabWCellB W χ))) N (pairT q (pairT q (pairT y t))) ≐
      ap2 (sumF (tabSerB W χ)) N (pairT q (pairT y t)) := by
    refine sum_congr_bounded (pB (tabWCellB W χ)) (tabSerB W χ) (pairT q (pairT q (pairT y t)))
      (pairT q (pairT y t)) N (.allI (.impI ?_))
    simp only [shift_pairT]
    exact et_wcol W χ (Order.shift_one_le hq).wk
  exact h1.eqTrans (h2.eqTrans h3)

/-- `evP (A, 0) = Σ_c A(c) χ⁺(c, t)`. -/
theorem et_tab_evP (W χp χm : PTm 2) (N q y t : PTm k) :
    Γ ⊢[PRAAx] evP (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t ≐
      ap2 (sumF (gaEvB (tabB W) χp)) q (pairT (tabPar N q y) t) :=
  (sum_add (gaEvB (tabB W) χp) (gaEvB (zero : PTm 2) χm) q (pairT (tabPar N q y) t)).eqTrans
    ((congrAdd (.eqRefl _) (gev_zero_mass χm q (tabPar N q y) t)).eqTrans (add_zero _))

/-- `evM (A, 0) = Σ_c A(c) χ⁻(c, t)`. -/
theorem et_tab_evM (W χp χm : PTm 2) (N q y t : PTm k) :
    Γ ⊢[PRAAx] evM (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t ≐
      ap2 (sumF (gaEvB (tabB W) χm)) q (pairT (tabPar N q y) t) :=
  (sum_add (gaEvB (tabB W) χm) (gaEvB (zero : PTm 2) χp) q (pairT (tabPar N q y) t)).eqTrans
    ((congrAdd (.eqRefl _) (gev_zero_mass χp q (tabPar N q y) t)).eqTrans (add_zero _))

/-- Target 1, positive part: `evP (A, 0) = Σ_{n<N} [gcd(n+1, q) = 1] W(n+1, y) χ⁺((n+1) mod q, t)`. -/
theorem tab_eval_pos (W χp χm : PTm 2) {N q y t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] evP (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t ≐
      ap2 (sumF (tabSerB W χp)) N (pairT q (pairT y t)) :=
  (et_tab_evP W χp χm N q y t).eqTrans (tab_weighted W χp hq)

/-- Target 1, negative part: `evM (A, 0) = Σ_{n<N} [gcd(n+1, q) = 1] W(n+1, y) χ⁻((n+1) mod q, t)`. -/
theorem tab_eval_neg (W χp χm : PTm 2) {N q y t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] evM (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t ≐
      ap2 (sumF (tabSerB W χm)) N (pairT q (pairT y t)) :=
  (et_tab_evM W χp χm N q y t).eqTrans (tab_weighted W χm hq)

/-- Target 1, both parts as one formula. -/
theorem tab_eval (W χp χm : PTm 2) {N q y t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] (evP (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t ≐
        ap2 (sumF (tabSerB W χp)) N (pairT q (pairT y t))) ⋏
      (evM (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t ≐
        ap2 (sumF (tabSerB W χm)) N (pairT q (pairT y t))) :=
  .andI (tab_eval_pos W χp χm hq) (tab_eval_neg W χp χm hq)

/-- The column `n` of the mass: `Σ_{c<q} cell(c, n) = [gcd(n+1, q) = 1] W(n+1, y)`. -/
theorem et_mass_col (W : PTm 2) {n q y : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (pB (tabCellB W)) n (pairT q (pairT q y)) ≐ inst2 (tabMassB W) n (pairT q y) := by
  have h1 : Γ ⊢[PRAAx] inst2 (pB (tabCellB W)) n (pairT q (pairT q y)) ≐
      ap2 (sumF (colB (tabCellB W))) q (pairT n (pairT q y)) :=
    ga_colSum_at (tabCellB W) n q (pairT q y)
  have hr : Γ ⊢[PRAAx] lt (rem (succ n) q) q := rem_lt (succ n) q hq
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (Syn.shift (rem (succ n) q) ≐ var 0) ⟶
      (inst2 (colB (tabCellB W)) (var 0) (Syn.shift (pairT n (pairT q y))) ≐ zero))) := by
    simp only [shift_pairT, ga_sh_rem, shift_succ'']
    refine .allI (.impI (.impI ?_))
    exact (et_cell_col W (var 0) (Syn.shift n) (Syn.shift q) (Syn.shift y)).eqTrans
      (mul_eq_zero_of_right (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (tabCellB W))) q (pairT n (pairT q y)) ≐
      inst2 (colB (tabCellB W)) (rem (succ n) q) (pairT n (pairT q y)) :=
    ga_sum_single (colB (tabCellB W)) hr hz
  have hE : Γ ⊢[PRAAx] eqb (rem (succ n) q) (rem (succ n) q) * inst2 W (succ n) y ≐ inst2 W (succ n) y :=
    (congrMul (eqb_of_eq (.eqRefl (rem (succ n) q))) (.eqRefl _)).eqTrans (one_mul _)
  have h3 : Γ ⊢[PRAAx] inst2 (colB (tabCellB W)) (rem (succ n) q) (pairT n (pairT q y)) ≐
      eqb (gcd (succ n) q) (succ zero) * inst2 W (succ n) y :=
    (et_cell_col W (rem (succ n) q) n q y).eqTrans (congrMul (.eqRefl _) hE)
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (et_mass_at W n q y).eqSymm))

/-- Target 1, the mass: `Σ_{c<q} A(c) = Σ_{n<N} [gcd(n+1, q) = 1] W(n+1, y)` for `q ≥ 1`. -/
theorem tab_mass (W : PTm 2) {N q y : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] ap2 (sumF (tabB W)) q (tabPar N q y) ≐ ap2 (sumF (tabMassB W)) N (pairT q y) := by
  have h1 : Γ ⊢[PRAAx] ap2 (sumF (oB (tabCellB W))) q (pairT N (pairT q y)) ≐
      ap2 (sumF (pB (tabCellB W))) N (pairT q (pairT q y)) :=
    fubini (tabCellB W) q N (pairT q y)
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (pB (tabCellB W))) N (pairT q (pairT q y)) ≐
      ap2 (sumF (tabMassB W)) N (pairT q y) := by
    refine sum_congr_bounded (pB (tabCellB W)) (tabMassB W) (pairT q (pairT q y)) (pairT q y) N
      (.allI (.impI ?_))
    simp only [shift_pairT]
    exact et_mass_col W (Order.shift_one_le hq).wk
  exact h1.eqTrans h2

/-! ## Target 2: the table vanishes off the units -/

/-- One table term: `[gcd(n+1, q) = 1] [(n+1) mod q = c] W = S(c) · [gcd(n+1, q) = 1] [(n+1) mod q = c] W`,
because `(n+1) mod q = c` gives `gcd(c, q) = gcd(n+1, q)`. -/
theorem et_unit_mul (W : PTm 2) {c n q y : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] eqb (gcd (succ n) q) (succ zero) * (eqb (rem (succ n) q) c * inst2 W (succ n) y) ≐
      inst2 gaUnitB c q * (eqb (gcd (succ n) q) (succ zero) * (eqb (rem (succ n) q) c * inst2 W (succ n) y)) := by
  refine .orE (eq_or_ne (rem (succ n) q) c) ?_ ?_
  · let Δ : List (Fm PTm k) := (rem (succ n) q ≐ c) :: Γ
    have h0 : Δ ⊢[PRAAx] rem (succ n) q ≐ c := Prf.hyp0
    have hg : Δ ⊢[PRAAx] gcd c q ≐ gcd (succ n) q :=
      (DiophantineNumberTheory.QuarticStep.congrGcd h0.eqSymm (.eqRefl q)).eqTrans
        (Multiplicative.gcd_rem (Common.pos_of_one_le hq).wk (succ n))
    have hS : Δ ⊢[PRAAx] inst2 gaUnitB c q ≐ eqb (gcd (succ n) q) (succ zero) :=
      (et_unit_at c q).eqTrans (Common.congrEqb hg (.eqRefl _))
    exact (et_bit_idem (gcd (succ n) q) (succ zero) (eqb (rem (succ n) q) c * inst2 W (succ n) y)).eqTrans
      (congrMul hS.eqSymm (.eqRefl _))
  · let Δ : List (Fm PTm k) := neg (rem (succ n) q ≐ c) :: Γ
    have hE : Δ ⊢[PRAAx] eqb (rem (succ n) q) c ≐ zero := eqb_of_ne Prf.hyp0
    have h0 : Δ ⊢[PRAAx] eqb (gcd (succ n) q) (succ zero) * (eqb (rem (succ n) q) c * inst2 W (succ n) y) ≐
        zero :=
      mul_eq_zero_of_right (mul_eq_zero_of_left hE)
    exact h0.eqTrans (mul_eq_zero_of_right (a := inst2 gaUnitB c q) h0).eqSymm

/-- A row term of the table is `S(c)` times itself. -/
theorem et_row_unit (W : PTm 2) {c n q y : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (rowB (tabCellB W)) n (pairT c (pairT q y)) ≐
      inst2 gaUnitB c q * inst2 (rowB (tabCellB W)) n (pairT c (pairT q y)) := by
  have r := et_cell_row (Γ := Γ) W n c q y
  exact r.eqTrans ((et_unit_mul W (c := c) (n := n) (y := y) hq).eqTrans (congrMul (.eqRefl _) r.eqSymm))

/-- `A(c) = S(c) · A(c)` for `q ≥ 1`. -/
theorem et_tab_unit_factor (W : PTm 2) {c N q y : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (tabB W) c (pairT N (pairT q y)) ≐ inst2 gaUnitB c q * inst2 (tabB W) c (pairT N (pairT q y)) := by
  have e := et_tab_at (Γ := Γ) W c N q y
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 (rowB (tabCellB W)) (var 0) (Syn.shift (pairT c (pairT q y))) ≐
        Syn.shift (inst2 gaUnitB c q) * inst2 (rowB (tabCellB W)) (var 0) (Syn.shift (pairT c (pairT q y))))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, ga_sh_inst2]
    exact et_row_unit W (c := Syn.shift c) (n := var 0) (q := Syn.shift q) (y := Syn.shift y)
      (Order.shift_one_le hq).wk
  have s : Γ ⊢[PRAAx] ap2 (sumF (rowB (tabCellB W))) N (pairT c (pairT q y)) ≐
      inst2 gaUnitB c q * ap2 (sumF (rowB (tabCellB W))) N (pairT c (pairT q y)) :=
    gev_sum_scale (rowB (tabCellB W)) (rowB (tabCellB W)) (N := N) (K := inst2 gaUnitB c q)
      (x := pairT c (pairT q y)) (y := pairT c (pairT q y)) hp
  exact e.eqTrans (s.eqTrans (congrMul (.eqRefl _) e.eqSymm))

/-- `A(c) = 0` when `gcd(c, q) ≠ 1`. -/
theorem et_tab_zero (W : PTm 2) {c N q y : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hc : Γ ⊢[PRAAx] neg (gcd c q ≐ succ zero)) :
    Γ ⊢[PRAAx] inst2 (tabB W) c (pairT N (pairT q y)) ≐ zero := by
  have h0 : Γ ⊢[PRAAx] inst2 gaUnitB c q ≐ zero := (et_unit_at c q).eqTrans (eqb_of_ne hc)
  exact (et_tab_unit_factor W (c := c) (N := N) (y := y) hq).eqTrans (mul_eq_zero_of_left h0)

/-- Target 2: the table vanishes off the units (`q ≥ 1`), in the shape of `ga_avg`'s hypothesis. -/
theorem tab_off_units (W : PTm 2) {N q y : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (gcd (var 0) (Syn.shift q) ≐ succ zero) ⟶
      (inst2 (tabB W) (var 0) (Syn.shift (tabPar N q y)) ≐ zero))) := by
  rw [et_sh_tabPar]
  refine .allI (.impI (.impI ?_))
  let Δ : List (Fm PTm (k + 1)) :=
    neg (gcd (var 0) (Syn.shift q) ≐ succ zero) :: lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le (succ zero) (Syn.shift q) := (Order.shift_one_le hq).wk.wk
  have hc : Δ ⊢[PRAAx] neg (gcd (var 0) (Syn.shift q) ≐ succ zero) := Prf.hyp0
  exact et_tab_zero W (c := var 0) (N := Syn.shift N) (y := Syn.shift y) hq' hc

/-! ## The regularized vector: reading and linearity -/

theorem et_par_T (N q y a b : PTm k) : Γ ⊢[PRAAx] fstT (regPar N q y a b) ≐ pairT N (pairT q y) :=
  fst_pair _ _

theorem et_par_N (N q y a b : PTm k) : Γ ⊢[PRAAx] fstT (fstT (regPar N q y a b)) ≐ N :=
  (congrFstT (et_par_T N q y a b)).eqTrans (fst_pair N (pairT q y))

theorem et_par_Q (N q y a b : PTm k) : Γ ⊢[PRAAx] sndT (fstT (regPar N q y a b)) ≐ pairT q y :=
  (congrSndT (et_par_T N q y a b)).eqTrans (snd_pair N (pairT q y))

theorem et_par_q (N q y a b : PTm k) : Γ ⊢[PRAAx] fstT (sndT (fstT (regPar N q y a b))) ≐ q :=
  (congrFstT (et_par_Q N q y a b)).eqTrans (fst_pair q y)

theorem et_par_y (N q y a b : PTm k) : Γ ⊢[PRAAx] sndT (sndT (fstT (regPar N q y a b))) ≐ y :=
  (congrSndT (et_par_Q N q y a b)).eqTrans (snd_pair q y)

theorem et_par_a (N q y a b : PTm k) : Γ ⊢[PRAAx] fstT (sndT (regPar N q y a b)) ≐ a :=
  (congrFstT (snd_pair (tabPar N q y) (pairT a b))).eqTrans (fst_pair a b)

theorem et_par_b (N q y a b : PTm k) : Γ ⊢[PRAAx] sndT (sndT (regPar N q y a b)) ≐ b :=
  (congrSndT (snd_pair (tabPar N q y) (pairT a b))).eqTrans (snd_pair a b)

/-- `Ũ⁺(c) = b q φ(q) · A(c) + b φ(q) N W(N, y) · S(c)`. -/
theorem et_pos_at (W : PTm 2) (c N q y a b : PTm k) :
    Γ ⊢[PRAAx] inst2 (regPB W) c (regPar N q y a b) ≐
      regKt q b * inst2 (tabB W) c (tabPar N q y) + regKp W N q y b * inst2 gaUnitB c q := by
  rw [inst2_regPB]
  have pv : Γ ⊢[PRAAx] Totient.phi (fstT (sndT (fstT (regPar N q y a b)))) ≐ Totient.phi q :=
    congrAp2 (sumF Totient.totBody) (et_par_q N q y a b) (et_par_q N q y a b)
  exact congrAdd
    (congrMul (congrMul (congrMul (et_par_b N q y a b) (et_par_q N q y a b)) pv)
      (congrInst2 (tabB W) (.eqRefl c) (et_par_T N q y a b)))
    (congrMul (congrMul (congrMul (congrMul (et_par_b N q y a b) pv) (et_par_N N q y a b))
        (congrInst2 W (et_par_N N q y a b) (et_par_y N q y a b)))
      (congrInst2 gaUnitB (.eqRefl c) (et_par_q N q y a b)))

/-- `Ũ⁻(c) = q (2b ∸ a) ΣA · S(c)`. -/
theorem et_neg_at (W : PTm 2) (c N q y a b : PTm k) :
    Γ ⊢[PRAAx] inst2 (regMB W) c (regPar N q y a b) ≐ regKm W N q y a b * inst2 gaUnitB c q := by
  rw [inst2_regMB]
  exact congrMul
    (congrMul
      (congrMul (et_par_q N q y a b) (congrMonus (congrMul (.eqRefl _) (et_par_b N q y a b)) (et_par_a N q y a b)))
      (congrAp2 (sumF (tabB W)) (et_par_q N q y a b) (et_par_T N q y a b)))
    (congrInst2 gaUnitB (.eqRefl c) (et_par_q N q y a b))

/-- The weighted term of `Ũ⁺`. -/
theorem et_pos_pt (W χ : PTm 2) (c N q y a b t : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaEvB (regPB W) χ) c (pairT (regPar N q y a b) t) ≐
      regKt q b * inst2 (gaEvB (tabB W) χ) c (pairT (tabPar N q y) t) +
        regKp W N q y b * inst2 (gaEvB gaUnitB χ) c (pairT q t) := by
  have e1 : Γ ⊢[PRAAx] inst2 (gaEvB (regPB W) χ) c (pairT (regPar N q y a b) t) ≐
      (regKt q b * inst2 (tabB W) c (tabPar N q y) + regKp W N q y b * inst2 gaUnitB c q) * inst2 χ c t :=
    (gev_ev_at (regPB W) χ c (regPar N q y a b) t).eqTrans (congrMul (et_pos_at W c N q y a b) (.eqRefl _))
  have e2 := et_ring_lin (Γ := Γ) (regKt q b) (inst2 (tabB W) c (tabPar N q y)) (regKp W N q y b)
    (inst2 gaUnitB c q) (inst2 χ c t)
  have e3 : Γ ⊢[PRAAx] regKt q b * inst2 (gaEvB (tabB W) χ) c (pairT (tabPar N q y) t) +
        regKp W N q y b * inst2 (gaEvB gaUnitB χ) c (pairT q t) ≐
      regKt q b * (inst2 (tabB W) c (tabPar N q y) * inst2 χ c t) +
        regKp W N q y b * (inst2 gaUnitB c q * inst2 χ c t) :=
    congrAdd (congrMul (.eqRefl _) (gev_ev_at (tabB W) χ c (tabPar N q y) t))
      (congrMul (.eqRefl _) (gev_ev_at gaUnitB χ c q t))
  exact e1.eqTrans (e2.eqTrans e3.eqSymm)

/-- The weighted term of `Ũ⁻`. -/
theorem et_neg_pt (W χ : PTm 2) (c N q y a b t : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaEvB (regMB W) χ) c (pairT (regPar N q y a b) t) ≐
      regKm W N q y a b * inst2 (gaEvB gaUnitB χ) c (pairT q t) :=
  (gev_ev_at (regMB W) χ c (regPar N q y a b) t).eqTrans
    ((congrMul (et_neg_at W c N q y a b) (.eqRefl _)).eqTrans
      ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (gev_ev_at gaUnitB χ c q t).eqSymm)))

/-- Linearity, positive part: `Σ_c Ũ⁺(c) χ(c) = b q φ(q) Σ_c A(c) χ(c) + b φ(q) N W(N) Σ_c S(c) χ(c)`. -/
theorem reg_lin_pos (W χ : PTm 2) (N q y a b t : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB (regPB W) χ)) q (pairT (regPar N q y a b) t) ≐
      regKt q b * ap2 (sumF (gaEvB (tabB W) χ)) q (pairT (tabPar N q y) t) +
        regKp W N q y b * ap2 (sumF (gaEvB gaUnitB χ)) q (pairT q t) := by
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (gaEvB (regPB W) χ) (var 0) (Syn.shift (pairT (regPar N q y a b) t)) ≐
        Syn.shift (regKt q b) * inst2 (gaEvB (tabB W) χ) (var 0) (Syn.shift (pairT (tabPar N q y) t)) +
        Syn.shift (regKp W N q y b) * inst2 (gaEvB gaUnitB χ) (var 0) (Syn.shift (pairT q t)))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, et_sh_regPar, et_sh_tabPar, et_sh_Kt, et_sh_Kp]
    exact et_pos_pt W χ (var 0) (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift a) (Syn.shift b)
      (Syn.shift t)
  exact gev_sum_scale2 (gaEvB (regPB W) χ) (gaEvB (tabB W) χ) (gaEvB gaUnitB χ) (N := q)
    (z := pairT (regPar N q y a b) t) (K1 := regKt q b) (x1 := pairT (tabPar N q y) t)
    (K2 := regKp W N q y b) (x2 := pairT q t) hp

/-- Linearity, negative part: `Σ_c Ũ⁻(c) χ(c) = q (2b ∸ a) ΣA · Σ_c S(c) χ(c)`. -/
theorem reg_lin_neg (W χ : PTm 2) (N q y a b t : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB (regMB W) χ)) q (pairT (regPar N q y a b) t) ≐
      regKm W N q y a b * ap2 (sumF (gaEvB gaUnitB χ)) q (pairT q t) := by
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (gaEvB (regMB W) χ) (var 0) (Syn.shift (pairT (regPar N q y a b) t)) ≐
        Syn.shift (regKm W N q y a b) * inst2 (gaEvB gaUnitB χ) (var 0) (Syn.shift (pairT q t)))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, et_sh_regPar, et_sh_Km]
    exact et_neg_pt W χ (var 0) (Syn.shift N) (Syn.shift q) (Syn.shift y) (Syn.shift a) (Syn.shift b)
      (Syn.shift t)
  exact gev_sum_scale (gaEvB (regMB W) χ) (gaEvB gaUnitB χ) (N := q) (K := regKm W N q y a b)
    (x := pairT q t) (y := pairT (regPar N q y a b) t) hp

/-! ## Target 4: the principal character -/

/-- `Σ_{c<q} A(c) S(c) = Σ_{c<q} A(c)` for `q ≥ 1`. -/
theorem et_tab_unit_mass (W : PTm 2) {N q y : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB (tabB W) gaUnitB)) q (pairT (pairT N (pairT q y)) q) ≐
      ap2 (sumF (tabB W)) q (pairT N (pairT q y)) := by
  refine sum_congr_bounded (gaEvB (tabB W) gaUnitB) (tabB W) (pairT (pairT N (pairT q y)) q)
    (pairT N (pairT q y)) q (.allI (.impI ?_))
  simp only [shift_pairT]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le (succ zero) (Syn.shift q) := (Order.shift_one_le hq).wk
  have hf : Δ ⊢[PRAAx] inst2 (tabB W) (var 0) (pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y))) ≐
      inst2 gaUnitB (var 0) (Syn.shift q) *
        inst2 (tabB W) (var 0) (pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y))) :=
    et_tab_unit_factor W (c := var 0) (N := Syn.shift N) (y := Syn.shift y) hq'
  exact (gev_ev_at (tabB W) gaUnitB (var 0) (pairT (Syn.shift N) (pairT (Syn.shift q) (Syn.shift y)))
    (Syn.shift q)).eqTrans ((mul_comm _ _).eqTrans hf.eqSymm)

/-- `Σ_{c<q} S(c)² = φ(q)`. -/
theorem et_unit_sq_mass (q : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB gaUnitB)) q (pairT q q) ≐ Totient.phi q := by
  refine (sum_congr_bounded (gaEvB gaUnitB gaUnitB) gaUnitB (pairT q q) q q (.allI (.impI ?_))).eqTrans
    (ga_unit_mass q)
  rw [shift_pairT]
  exact (gev_ev_at gaUnitB gaUnitB (var 0) (Syn.shift q) (Syn.shift q)).eqTrans (et_unit_sq (var 0) (Syn.shift q))

/-- Target 4, positive part: at the principal character (`χ⁺ = S`, `χ⁻ = 0`, `t = q`),
`evP (Ũ⁺, Ũ⁻) = b q φ(q) · ΣA + (b φ(q) N W(N, y)) · φ(q)`. -/
theorem reg_eval_principal_pos (W : PTm 2) {N q y a b : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] evP (regPB W) (regMB W) gaUnitB (zero : PTm 2) q (regPar N q y a b) q ≐
      regKt q b * ap2 (sumF (tabB W)) q (tabPar N q y) + regKp W N q y b * Totient.phi q := by
  have h1 := (sum_add (Γ := Γ) (gaEvB (regPB W) gaUnitB) (gaEvB (regMB W) (zero : PTm 2)) q
    (pairT (regPar N q y a b) q)).eqTrans
      (congrAdd (reg_lin_pos W gaUnitB N q y a b q) (reg_lin_neg W (zero : PTm 2) N q y a b q))
  have hT : Γ ⊢[PRAAx] ap2 (sumF (gaEvB (tabB W) gaUnitB)) q (pairT (tabPar N q y) q) ≐
      ap2 (sumF (tabB W)) q (tabPar N q y) :=
    et_tab_unit_mass W (N := N) (y := y) hq
  have hS : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB gaUnitB)) q (pairT q q) ≐ Totient.phi q := et_unit_sq_mass q
  have h0 : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB (zero : PTm 2))) q (pairT q q) ≐ zero :=
    et_zero_weight gaUnitB q q q
  have h2 : Γ ⊢[PRAAx]
      (regKt q b * ap2 (sumF (gaEvB (tabB W) gaUnitB)) q (pairT (tabPar N q y) q) +
          regKp W N q y b * ap2 (sumF (gaEvB gaUnitB gaUnitB)) q (pairT q q)) +
        regKm W N q y a b * ap2 (sumF (gaEvB gaUnitB (zero : PTm 2))) q (pairT q q) ≐
      regKt q b * ap2 (sumF (tabB W)) q (tabPar N q y) + regKp W N q y b * Totient.phi q :=
    (congrAdd (congrAdd (congrMul (.eqRefl _) hT) (congrMul (.eqRefl _) hS))
      (mul_eq_zero_of_right (a := regKm W N q y a b) h0)).eqTrans (add_zero _)
  exact h1.eqTrans h2

/-- Target 4, negative part: at the principal character,
`evM (Ũ⁺, Ũ⁻) = (q (2b ∸ a) ΣA) · φ(q)`. -/
theorem reg_eval_principal_neg (W : PTm 2) {N q y a b : PTm k} :
    Γ ⊢[PRAAx] evM (regPB W) (regMB W) gaUnitB (zero : PTm 2) q (regPar N q y a b) q ≐
      regKm W N q y a b * Totient.phi q := by
  have h1 := (sum_add (Γ := Γ) (gaEvB (regPB W) (zero : PTm 2)) (gaEvB (regMB W) gaUnitB) q
    (pairT (regPar N q y a b) q)).eqTrans
      (congrAdd (reg_lin_pos W (zero : PTm 2) N q y a b q) (reg_lin_neg W gaUnitB N q y a b q))
  have hT0 : Γ ⊢[PRAAx] ap2 (sumF (gaEvB (tabB W) (zero : PTm 2))) q (pairT (tabPar N q y) q) ≐ zero :=
    et_zero_weight (tabB W) q (tabPar N q y) q
  have h0 : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB (zero : PTm 2))) q (pairT q q) ≐ zero :=
    et_zero_weight gaUnitB q q q
  have hS : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB gaUnitB)) q (pairT q q) ≐ Totient.phi q := et_unit_sq_mass q
  have hz : Γ ⊢[PRAAx]
      regKt q b * ap2 (sumF (gaEvB (tabB W) (zero : PTm 2))) q (pairT (tabPar N q y) q) +
          regKp W N q y b * ap2 (sumF (gaEvB gaUnitB (zero : PTm 2))) q (pairT q q) ≐ zero :=
    (congrAdd (mul_eq_zero_of_right (a := regKt q b) hT0)
      (mul_eq_zero_of_right (a := regKp W N q y b) h0)).eqTrans (add_zero _)
  have h2 : Γ ⊢[PRAAx]
      (regKt q b * ap2 (sumF (gaEvB (tabB W) (zero : PTm 2))) q (pairT (tabPar N q y) q) +
          regKp W N q y b * ap2 (sumF (gaEvB gaUnitB (zero : PTm 2))) q (pairT q q)) +
        regKm W N q y a b * ap2 (sumF (gaEvB gaUnitB gaUnitB)) q (pairT q q) ≐
      regKm W N q y a b * Totient.phi q :=
    (congrAdd hz (congrMul (.eqRefl _) hS)).eqTrans (zero_add _)
  exact h1.eqTrans h2

/-! ## Target 3: a mean-zero character sees `b q v` times the truncated series -/

/-- Target 3, positive part: with `Σ_c S(c) χ⁺(c) = Σ_c S(c) χ⁻(c)`,
`evP (Ũ⁺, Ũ⁻) = b q φ(q) · evP (A, 0) + K`. -/
theorem reg_eval_mean_zero_pos (W χp χm : PTm 2) {N q y a b t : PTm k}
    (hz : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB χp)) q (pairT q t) ≐ ap2 (sumF (gaEvB gaUnitB χm)) q (pairT q t)) :
    Γ ⊢[PRAAx] evP (regPB W) (regMB W) χp χm q (regPar N q y a b) t ≐
      regKt q b * evP (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t + regK W χp N q y a b t := by
  have h1 := (sum_add (Γ := Γ) (gaEvB (regPB W) χp) (gaEvB (regMB W) χm) q (pairT (regPar N q y a b) t)).eqTrans
    (congrAdd (reg_lin_pos W χp N q y a b t) (reg_lin_neg W χm N q y a b t))
  have h2 : Γ ⊢[PRAAx]
      (regKt q b * ap2 (sumF (gaEvB (tabB W) χp)) q (pairT (tabPar N q y) t) +
          regKp W N q y b * ap2 (sumF (gaEvB gaUnitB χp)) q (pairT q t)) +
        regKm W N q y a b * ap2 (sumF (gaEvB gaUnitB χm)) q (pairT q t) ≐
      regKt q b * ap2 (sumF (gaEvB (tabB W) χp)) q (pairT (tabPar N q y) t) + regK W χp N q y a b t :=
    (congrAdd (.eqRefl _) (congrMul (.eqRefl _) hz.eqSymm)).eqTrans
      (et_ring_mz (regKt q b) (ap2 (sumF (gaEvB (tabB W) χp)) q (pairT (tabPar N q y) t)) (regKp W N q y b)
        (regKm W N q y a b) (ap2 (sumF (gaEvB gaUnitB χp)) q (pairT q t)))
  have h3 : Γ ⊢[PRAAx] regKt q b * evP (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t + regK W χp N q y a b t ≐
      regKt q b * ap2 (sumF (gaEvB (tabB W) χp)) q (pairT (tabPar N q y) t) + regK W χp N q y a b t :=
    congrAdd (congrMul (.eqRefl _) (et_tab_evP W χp χm N q y t)) (.eqRefl _)
  exact h1.eqTrans (h2.eqTrans h3.eqSymm)

/-- Target 3, negative part: with the same hypothesis and the same `K`,
`evM (Ũ⁺, Ũ⁻) = b q φ(q) · evM (A, 0) + K`. -/
theorem reg_eval_mean_zero_neg (W χp χm : PTm 2) {N q y a b t : PTm k}
    (hz : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB χp)) q (pairT q t) ≐ ap2 (sumF (gaEvB gaUnitB χm)) q (pairT q t)) :
    Γ ⊢[PRAAx] evM (regPB W) (regMB W) χp χm q (regPar N q y a b) t ≐
      regKt q b * evM (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t + regK W χp N q y a b t := by
  have h1 := (sum_add (Γ := Γ) (gaEvB (regPB W) χm) (gaEvB (regMB W) χp) q (pairT (regPar N q y a b) t)).eqTrans
    (congrAdd (reg_lin_pos W χm N q y a b t) (reg_lin_neg W χp N q y a b t))
  have h2 : Γ ⊢[PRAAx]
      (regKt q b * ap2 (sumF (gaEvB (tabB W) χm)) q (pairT (tabPar N q y) t) +
          regKp W N q y b * ap2 (sumF (gaEvB gaUnitB χm)) q (pairT q t)) +
        regKm W N q y a b * ap2 (sumF (gaEvB gaUnitB χp)) q (pairT q t) ≐
      regKt q b * ap2 (sumF (gaEvB (tabB W) χm)) q (pairT (tabPar N q y) t) + regK W χp N q y a b t :=
    (congrAdd (congrAdd (.eqRefl _) (congrMul (.eqRefl _) hz.eqSymm)) (.eqRefl _)).eqTrans
      (et_ring_mz (regKt q b) (ap2 (sumF (gaEvB (tabB W) χm)) q (pairT (tabPar N q y) t)) (regKp W N q y b)
        (regKm W N q y a b) (ap2 (sumF (gaEvB gaUnitB χp)) q (pairT q t)))
  have h3 : Γ ⊢[PRAAx] regKt q b * evM (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t + regK W χp N q y a b t ≐
      regKt q b * ap2 (sumF (gaEvB (tabB W) χm)) q (pairT (tabPar N q y) t) + regK W χp N q y a b t :=
    congrAdd (congrMul (.eqRefl _) (et_tab_evM W χp χm N q y t)) (.eqRefl _)
  exact h1.eqTrans (h2.eqTrans h3.eqSymm)

/-- Target 3: both parts, with the single constant `K = regK W χ⁺ N q y a b t`. -/
theorem reg_eval_mean_zero (W χp χm : PTm 2) {N q y a b t : PTm k}
    (hz : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB χp)) q (pairT q t) ≐ ap2 (sumF (gaEvB gaUnitB χm)) q (pairT q t)) :
    Γ ⊢[PRAAx] (evP (regPB W) (regMB W) χp χm q (regPar N q y a b) t ≐
        regKt q b * evP (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t + regK W χp N q y a b t) ⋏
      (evM (regPB W) (regMB W) χp χm q (regPar N q y a b) t ≐
        regKt q b * evM (tabB W) (zero : PTm 2) χp χm q (tabPar N q y) t + regK W χp N q y a b t) :=
  .andI (reg_eval_mean_zero_pos W χp χm hz) (reg_eval_mean_zero_neg W χp χm hz)

/-! ## Target 5: the averaging element applied to the table -/

/-- Target 5: `(S ∗ A)(c) = (Σ_{h<q} A(h)) · S(c)` for `q ≥ 2`, `c < q`, i.e. `E ∗ A = (ΣA / v) S`. -/
theorem tab_avg (W : PTm 2) {N q y c : PTm k} (hq : Γ ⊢[PRAAx] le two q) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] gaMul gaUnitB (tabB W) q c q (tabPar N q y) ≐
      ap2 (sumF (tabB W)) q (tabPar N q y) * inst2 gaUnitB c q :=
  ga_avg (tabB W) (v := tabPar N q y) hq hc
    (tab_off_units W (N := N) (y := y) (le_trans (le_succ_self (succ zero)) hq))

/-- Target 5 with the mass written out: `(S ∗ A)(c) = (Σ_{n<N} [gcd(n+1, q) = 1] W(n+1, y)) · S(c)`. -/
theorem tab_avg_mass (W : PTm 2) {N q y c : PTm k} (hq : Γ ⊢[PRAAx] le two q) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] gaMul gaUnitB (tabB W) q c q (tabPar N q y) ≐
      ap2 (sumF (tabMassB W)) N (pairT q y) * inst2 gaUnitB c q :=
  (tab_avg W (N := N) (y := y) hq hc).eqTrans
    (congrMul (tab_mass W (N := N) (y := y) (le_trans (le_succ_self (succ zero)) hq)) (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
