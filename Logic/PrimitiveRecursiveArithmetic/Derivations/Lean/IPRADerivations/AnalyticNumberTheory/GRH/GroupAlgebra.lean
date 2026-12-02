import IPRADerivations.AnalyticNumberTheory.GRH.ModArith
import IPRADerivations.Foundations.EigenvalueBound
import IPRADerivations.AnalyticNumberTheory.PowerResidue

/-!
# GRH in iPRA, step 53: the group algebra of `(ℤ/qℤ)^×`, without roots of unity

The disk certificates of the translation report (formal chapter `dsk:group-algebra`) work in the
group algebra of `G = (ℤ/q)^×`: basis elements `[g]`, the unit `e = [1]`, the averaging element
`E = v⁻¹ Σ_g [g]` (`v = |G| = φ(q)`), convolution and the `ℓ¹` norm; characters enter only through
evaluations. This module builds the exact, character-free core over natural-number coefficients.

**Representation.** An element is a body `f : PTm 2` read at residues `c < q`: variable `0` is the
residue and variable `1` a parameter `u`, so `f(c) = f(c, u)`. The product of `f` (parameter `u`)
and `g` (parameter `v`) is the body `gaMulB f g` at the parameter `gaPar q u v = ⟨q, ⟨q, ⟨u, v⟩⟩⟩`:

    (f ∗ g)(c) = Σ_{x<q} Σ_{y<q} [x·y mod q = c] · f(x, u) · g(y, v)          (`gaMul f g q c u v`).

`gaMulB f g` is `Core/Fubini.oB` of the row body `gaRowB` (the inner sum over `y`), whose terms
are the cells `gaCellB`, so sums over `c` of products are in the form of `Core/Fubini.fubini`.
Being a body again, a product can be multiplied further. The elements used here:

* `gaIdB`: the unit `e(c) = [c = 1 mod q]` (parameter `q`; for `q = 1` the single residue `0`);
* `gaPtB`: the basis element `[a](c) = [c = a]` (parameter `a`);
* `gaUnitB`: the norm element `s(c) = [gcd(c, q) = 1]` (parameter `q`), the body of `Totient.phi`.

Results, for arbitrary bodies and terms:

1. `ga_id_left`, `ga_id_right`: `(e ∗ f)(c) = f(c)` and `(f ∗ e)(c) = f(c)` for `c < q`, `q ≥ 1`;
2. `ga_mul_comm`: `(f ∗ g)(c) = (g ∗ f)(c)` (exchange of the two sums, `fubini`);
3. `ga_mul_mass`: `Σ_{c<q} (f ∗ g)(c) = (Σ_{x<q} f(x)) · (Σ_{y<q} g(y))` for `q ≥ 1`: two exchanges
   bring the sum over `c` inside, where `Σ_{c<q} [x·y mod q = c] = 1` (`ga_sum_delta_const`);
5. `ga_norm_translate`: `(s ∗ [a])(c) = s(c)` for a unit `a < q`, `c < q` and `q ≥ 2`: the sum over
   `y` collapses at `y = a`, the only `x < q` with `x·a ≡ c` is `x₀ = a⁻¹ c mod q`
   (`PowerResidue.res`, `res_unique`), and `x₀` is a unit exactly when `c` is (`ga_unit_transport`);
6. `ga_unit_mass`: `Σ_{c<q} s(c) = φ(q)`.

The two sum tools `ga_sum_single` (a sum whose terms vanish off one index is that term) and
`ga_sum_delta_const` (`Σ_{j<N} [c = j]·X = X` for `c < N`) are read off `Core/Fubini.sum_delta`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Shifts -/

theorem ga_sh_rem (z q : PTm k) : Syn.shift (rem z q) = rem (Syn.shift z) (Syn.shift q) := by
  simp only [Syn.shift, rem, subst_ap2]

theorem ga_sh_mul (a b : PTm k) : Syn.shift (a * b) = Syn.shift a * Syn.shift b := by
  simp only [Syn.shift, PTm.subst_mul]

theorem ga_sh_ap2 (F : PR 2) (a b : PTm k) :
    Syn.shift (ap2 F a b) = ap2 F (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, subst_ap2]

theorem ga_sh_inst2 (f : PTm 2) (x u : PTm k) :
    Syn.shift (inst2 f x u) = inst2 f (Syn.shift x) (Syn.shift u) := by
  simp only [Syn.shift, subst_inst2]

theorem ga_sh_one : Syn.shift (succ zero : PTm k) = succ zero := by
  simp only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-! ## Two sum tools -/

theorem ga_inst2_var1 (i x : PTm k) : inst2 (var 1 : PTm 2) i x = x := by
  simp [inst2]

/-- A sum whose terms below `N` vanish away from one index `c < N` is its term at `c`. -/
theorem ga_sum_single (h : PTm 2) {N c z : PTm k} (hc : Γ ⊢[PRAAx] lt c N)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (neg (Syn.shift c ≐ var 0) ⟶ (inst2 h (var 0) (Syn.shift z) ≐ zero)))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N z ≐ inst2 h c z := by
  refine (sum_congr_bounded h (dB h) z (pairT c z) N (.allI (.impI ?_))).eqTrans (sum_delta h hc)
  rw [shift_pairT, inst2_dB]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hf : Δ ⊢[PRAAx] eqb (Syn.shift c) (var 0) ≐ eqb (fstT (pairT (Syn.shift c) (Syn.shift z))) (var 0) :=
    Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl _)
  have hs : Δ ⊢[PRAAx] inst2 h (var 0) (Syn.shift z) ≐
      inst2 h (var 0) (sndT (pairT (Syn.shift c) (Syn.shift z))) :=
    congrInst2 h (.eqRefl _) (snd_pair _ _).eqSymm
  have key : Δ ⊢[PRAAx] inst2 h (var 0) (Syn.shift z) ≐
      eqb (Syn.shift c) (var 0) * inst2 h (var 0) (Syn.shift z) := by
    refine .orE (eq_or_ne (Syn.shift c) (var 0)) ?_ ?_
    · have e1 : ((Syn.shift c ≐ var 0) :: Δ) ⊢[PRAAx] eqb (Syn.shift c) (var 0) ≐ succ zero :=
        eqb_of_eq Prf.hyp0
      exact (one_mul _).eqSymm.eqTrans (congrMul e1.eqSymm (.eqRefl _))
    · have h0 : (neg (Syn.shift c ≐ var 0) :: Δ) ⊢[PRAAx] inst2 h (var 0) (Syn.shift z) ≐ zero :=
        .impE (.impE hz.allOpen.wk.wk Prf.hyp1) Prf.hyp0
      have e0 : (neg (Syn.shift c ≐ var 0) :: Δ) ⊢[PRAAx] eqb (Syn.shift c) (var 0) ≐ zero :=
        eqb_of_ne Prf.hyp0
      exact h0.eqTrans (mul_eq_zero_of_left e0).eqSymm
  exact key.eqTrans (congrMul hf hs)

/-- `Σ_{j<N} [c = j] · X = X` for `c < N`, for a body equal to `[c = j] · X` below `N`. -/
theorem ga_sum_delta_const (h : PTm 2) {N c X z : PTm k} (hc : Γ ⊢[PRAAx] lt c N)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 h (var 0) (Syn.shift z) ≐ eqb (Syn.shift c) (var 0) * Syn.shift X))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N z ≐ X := by
  have e : Γ ⊢[PRAAx] inst2 (var 1 : PTm 2) c X ≐ X := by
    rw [ga_inst2_var1]; exact .eqRefl _
  have hd : Γ ⊢[PRAAx] ap2 (sumF (dB (var 1))) N (pairT c X) ≐ X := (sum_delta (var 1) hc).eqTrans e
  refine (sum_congr_bounded h (dB (var 1)) z (pairT c X) N (.allI (.impI ?_))).eqTrans hd
  rw [shift_pairT, inst2_dB, ga_inst2_var1]
  exact (Prf.impE hz.allOpen.wk Prf.hyp0).eqTrans
    (congrMul (Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl _)) (snd_pair _ _).eqSymm)

/-! ## The bodies -/

/-- The cell `[x·y mod q = c] · f(x, u) · g(y, v)`: variables `0 = x`, `1 = y`,
`2 = ⟨c, ⟨q, ⟨u, v⟩⟩⟩`. -/
def gaCellB (f g : PTm 2) : PTm 3 :=
  eqb (rem (var 0 * var 1) (fstT (sndT (var 2)))) (fstT (var 2)) *
    (inst2 f (var 0) (fstT (sndT (sndT (var 2)))) * inst2 g (var 1) (sndT (sndT (sndT (var 2)))))

/-- The row `Σ_{y < q} cell(x, y, ⟨c, P⟩)`: variables `0 = c`, `1 = x`, `2 = P = ⟨q, ⟨u, v⟩⟩`. -/
def gaRowB (f g : PTm 2) : PTm 3 :=
  ap2 (sumF (rowB (gaCellB f g))) (fstT (var 2)) (pairT (var 1) (pairT (var 0) (var 2)))

/-- The product `f ∗ g` as a body: variable `0 = c`, variable `1 = ⟨q, P⟩`, read as
`Σ_{x<q} gaRowB(c, x, P)`. -/
abbrev gaMulB (f g : PTm 2) : PTm 2 := oB (gaRowB f g)

/-- The parameter `⟨q, ⟨q, ⟨u, v⟩⟩⟩` of `f ∗ g`. -/
abbrev gaPar (q u v : PTm k) : PTm k := pairT q (pairT q (pairT u v))

/-- `(f ∗ g)(c) = Σ_{x<q} Σ_{y<q} [x·y mod q = c] f(x, u) g(y, v)`. -/
abbrev gaMul (f g : PTm 2) (q c u v : PTm k) : PTm k := inst2 (gaMulB f g) c (gaPar q u v)

/-- The cell with the residue `c` as summation variable: variables `0 = c`, `1 = y`,
`2 = ⟨x, ⟨q, ⟨u, v⟩⟩⟩`. -/
def gaDeltaB (f g : PTm 2) : PTm 3 :=
  eqb (rem (fstT (var 2) * var 1) (fstT (sndT (var 2)))) (var 0) *
    (inst2 f (fstT (var 2)) (fstT (sndT (sndT (var 2)))) * inst2 g (var 1) (sndT (sndT (sndT (var 2)))))

/-- The unit `e(c) = [c = 1 mod q]`; variable `1 = q`. -/
def gaIdB : PTm 2 := eqb (var 0) (rem (succ zero) (var 1))

/-- The basis element `[a](c) = [c = a]`; variable `1 = a`. -/
def gaPtB : PTm 2 := eqb (var 0) (var 1)

/-- The norm element `s(c) = [gcd(c, q) = 1]`; variable `1 = q`. -/
abbrev gaUnitB : PTm 2 := Totient.totBody

theorem inst3_gaCellB (f g : PTm 2) (x y w : PTm k) :
    inst3 (gaCellB f g) x y w = eqb (rem (x * y) (fstT (sndT w))) (fstT w) *
      (inst2 f x (fstT (sndT (sndT w))) * inst2 g y (sndT (sndT (sndT w)))) := by
  first
  | (simp only [inst3, gaCellB, PTm.subst_mul, subst_eqb, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; done)
  | (simp [inst3, gaCellB]; done)

theorem inst3_gaRowB (f g : PTm 2) (c x P : PTm k) :
    inst3 (gaRowB f g) c x P = ap2 (sumF (rowB (gaCellB f g))) (fstT P) (pairT x (pairT c P)) := by
  first
  | (simp only [inst3, gaRowB, subst_ap2, subst_fstT, subst_pairT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; done)
  | (simp [inst3, gaRowB]; done)

theorem inst3_gaDeltaB (f g : PTm 2) (c y z : PTm k) :
    inst3 (gaDeltaB f g) c y z = eqb (rem (fstT z * y) (fstT (sndT z))) c *
      (inst2 f (fstT z) (fstT (sndT (sndT z))) * inst2 g y (sndT (sndT (sndT z)))) := by
  first
  | (simp only [inst3, gaDeltaB, PTm.subst_mul, subst_eqb, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; done)
  | (simp [inst3, gaDeltaB]; done)

theorem inst2_gaIdB (x q : PTm k) : inst2 gaIdB x q = eqb x (rem (succ zero) q) := by
  first
  | (simp only [inst2, gaIdB, subst_eqb, rem, subst_ap2, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]; done)
  | (simp [inst2, gaIdB]; done)

theorem inst2_gaPtB (y a : PTm k) : inst2 gaPtB y a = eqb y a := by
  first
  | (simp only [inst2, gaPtB, subst_eqb, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]; done)
  | (simp [inst2, gaPtB]; done)

theorem inst2_gaUnitB (x q : PTm k) : inst2 gaUnitB x q = eqb (gcd x q) (succ zero) :=
  Totient.inst2_tot x q

/-! ## Reading the packed parameters -/

theorem ga_quad_1 (a q u v : PTm k) : Γ ⊢[PRAAx] fstT (pairT a (pairT q (pairT u v))) ≐ a :=
  fst_pair a (pairT q (pairT u v))

theorem ga_quad_2 (a q u v : PTm k) : Γ ⊢[PRAAx] fstT (sndT (pairT a (pairT q (pairT u v)))) ≐ q :=
  (congrFstT (snd_pair a (pairT q (pairT u v)))).eqTrans (fst_pair q (pairT u v))

theorem ga_quad_3 (a q u v : PTm k) :
    Γ ⊢[PRAAx] fstT (sndT (sndT (pairT a (pairT q (pairT u v))))) ≐ u :=
  (congrFstT ((congrSndT (snd_pair a (pairT q (pairT u v)))).eqTrans (snd_pair q (pairT u v)))).eqTrans
    (fst_pair u v)

theorem ga_quad_4 (a q u v : PTm k) :
    Γ ⊢[PRAAx] sndT (sndT (sndT (pairT a (pairT q (pairT u v))))) ≐ v :=
  (congrSndT ((congrSndT (snd_pair a (pairT q (pairT u v)))).eqTrans (snd_pair q (pairT u v)))).eqTrans
    (snd_pair u v)

/-- A row term of `Core/Fubini.rowB`, read at a pair. -/
theorem ga_row_at (a : PTm 3) (x y w : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB a) y (pairT x w) ≐ inst3 a x y w := by
  rw [inst2_rowB]
  exact congrInst3 a (fst_pair _ _) (.eqRefl _) (snd_pair _ _)

/-- A column term of `Core/Fubini.colB`, read at a pair. -/
theorem ga_col_at (a : PTm 3) (x y w : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB a) x (pairT y w) ≐ inst3 a x y w := by
  rw [inst2_colB]
  exact congrInst3 a (.eqRefl _) (fst_pair _ _) (snd_pair _ _)

/-- The column sum `Core/Fubini.pB`, read at a pair. -/
theorem ga_colSum_at (a : PTm 3) (M N x : PTm k) :
    Γ ⊢[PRAAx] inst2 (pB a) M (pairT N x) ≐ ap2 (sumF (colB a)) N (pairT M x) := by
  rw [inst2_pB]
  exact congrAp2 (sumF (colB a)) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem ga_cell_at (f g : PTm 2) (x y c q u v : PTm k) :
    Γ ⊢[PRAAx] inst3 (gaCellB f g) x y (pairT c (pairT q (pairT u v))) ≐
      eqb (rem (x * y) q) c * (inst2 f x u * inst2 g y v) := by
  rw [inst3_gaCellB]
  exact congrMul (Common.congrEqb (congrAp2 remF (.eqRefl _) (ga_quad_2 c q u v)) (ga_quad_1 c q u v))
    (congrMul (congrInst2 f (.eqRefl _) (ga_quad_3 c q u v)) (congrInst2 g (.eqRefl _) (ga_quad_4 c q u v)))

theorem ga_delta_at (f g : PTm 2) (c y x q u v : PTm k) :
    Γ ⊢[PRAAx] inst3 (gaDeltaB f g) c y (pairT x (pairT q (pairT u v))) ≐
      eqb (rem (x * y) q) c * (inst2 f x u * inst2 g y v) := by
  rw [inst3_gaDeltaB]
  exact congrMul
    (Common.congrEqb (congrAp2 remF (congrMul (ga_quad_1 x q u v) (.eqRefl _)) (ga_quad_2 x q u v)) (.eqRefl _))
    (congrMul (congrInst2 f (ga_quad_1 x q u v) (ga_quad_3 x q u v)) (congrInst2 g (.eqRefl _) (ga_quad_4 x q u v)))

/-- The term `x` of `(f ∗ g)(c)`: the row sum over `y`. -/
theorem ga_term_at (f g : PTm 2) (x c q u v : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaRowB f g)) x (pairT c (pairT q (pairT u v))) ≐
      ap2 (sumF (rowB (gaCellB f g))) q (pairT x (pairT c (pairT q (pairT u v)))) := by
  refine (ga_row_at (gaRowB f g) c x (pairT q (pairT u v))).eqTrans ?_
  rw [inst3_gaRowB]
  exact congrAp2 (sumF (rowB (gaCellB f g))) (fst_pair _ _) (.eqRefl _)

/-- `(f ∗ g)(c) = Σ_{x<q} row(x)`. -/
theorem ga_mul_at (f g : PTm 2) (q c u v : PTm k) :
    Γ ⊢[PRAAx] gaMul f g q c u v ≐ ap2 (sumF (rowB (gaRowB f g))) q (pairT c (pairT q (pairT u v))) :=
  oB_at (gaRowB f g) c q (pairT q (pairT u v))

/-- `(f ∗ g)(c)` as the double sum `Σ_{x<q} Σ_{y<q} cell(x, y)` in the form of `fubini`. -/
theorem ga_mul_double (f g : PTm 2) (q c u v : PTm k) :
    Γ ⊢[PRAAx] gaMul f g q c u v ≐
      ap2 (sumF (oB (gaCellB f g))) q (pairT q (pairT c (pairT q (pairT u v)))) := by
  refine (ga_mul_at f g q c u v).eqTrans (sum_congr_bounded (rowB (gaRowB f g)) (oB (gaCellB f g))
    (pairT c (pairT q (pairT u v))) (pairT q (pairT c (pairT q (pairT u v)))) q (.allI (.impI ?_)))
  simp only [shift_pairT]
  exact (ga_term_at f g (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift u) (Syn.shift v)).eqTrans
    (oB_at (gaCellB f g) (var 0) (Syn.shift q)
      (pairT (Syn.shift c) (pairT (Syn.shift q) (pairT (Syn.shift u) (Syn.shift v))))).eqSymm

/-- A row whose left factor vanishes is zero. -/
theorem ga_row_zero (f g : PTm 2) {x c q u v : PTm k} (hf : Γ ⊢[PRAAx] inst2 f x u ≐ zero) (N : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (gaCellB f g))) N (pairT x (pairT c (pairT q (pairT u v)))) ≐ zero := by
  refine sum_zero_of_all (rowB (gaCellB f g)) (pairT x (pairT c (pairT q (pairT u v)))) (.allI ?_) N
  simp only [shift_pairT]
  have hf' : Γ.map Fm.shift ⊢[PRAAx] inst2 f (Syn.shift x) (Syn.shift u) ≐ zero := by
    simpa only [Syn.shift, subst_inst2, ConciseIPRA.PTm.subst_zero] using Order.shift_eq hf
  exact (ga_row_at (gaCellB f g) (Syn.shift x) (var 0)
      (pairT (Syn.shift c) (pairT (Syn.shift q) (pairT (Syn.shift u) (Syn.shift v))))).eqTrans
    ((ga_cell_at f g (Syn.shift x) (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift u) (Syn.shift v)).eqTrans
      (mul_eq_zero_of_right (mul_eq_zero_of_left hf')))

/-! ## Target 1: the unit -/

/-- `(1 mod q) · y ≡ y` for `y < q`. -/
theorem ga_rem_one_mul {q y : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) (hy : Γ ⊢[PRAAx] lt y q) :
    Γ ⊢[PRAAx] rem (rem (succ zero) q * y) q ≐ y := by
  have hM : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_of_one_le hq
  have h1 : Γ ⊢[PRAAx] rem (rem (succ zero) q * y) q ≐ rem (succ zero * y) q :=
    rem_mul_congr hM (rem_rem' (succ zero) hM) (.eqRefl _)
  have h2 : Γ ⊢[PRAAx] rem (succ zero * y) q ≐ rem y q := congrAp2 remF (one_mul y) (.eqRefl q)
  exact h1.eqTrans (h2.eqTrans (Prf.andE₂ (Division.div_mod_of_lt hM hy)))

/-- Off the unit residue the rows of `e ∗ f` vanish. -/
theorem ga_id_off (f : PTm 2) {x c q v : PTm k} (hne : Γ ⊢[PRAAx] neg (rem (succ zero) q ≐ x)) :
    Γ ⊢[PRAAx] inst2 (rowB (gaRowB gaIdB f)) x (pairT c (pairT q (pairT q v))) ≐ zero := by
  have hf : Γ ⊢[PRAAx] inst2 gaIdB x q ≐ zero := by
    rw [inst2_gaIdB]; exact eqb_of_ne (Order.ne_symm hne)
  exact (ga_term_at gaIdB f x c q q v).eqTrans (ga_row_zero gaIdB f hf q)

/-- In the row of the unit residue, the cells off `y = c` vanish. -/
theorem ga_id_cell_off (f : PTm 2) {y c q v : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hy : Γ ⊢[PRAAx] lt y q) (hne : Γ ⊢[PRAAx] neg (c ≐ y)) :
    Γ ⊢[PRAAx] inst2 (rowB (gaCellB gaIdB f)) y (pairT (rem (succ zero) q) (pairT c (pairT q (pairT q v)))) ≐
      zero := by
  have hry : Γ ⊢[PRAAx] rem (rem (succ zero) q * y) q ≐ y := ga_rem_one_mul hq hy
  have hn : Γ ⊢[PRAAx] neg (rem (rem (succ zero) q * y) q ≐ c) :=
    .impI (.impE hne.wk (Prf.hyp0.eqSymm.eqTrans hry.wk))
  exact (ga_row_at (gaCellB gaIdB f) (rem (succ zero) q) y (pairT c (pairT q (pairT q v)))).eqTrans
    ((ga_cell_at gaIdB f (rem (succ zero) q) y c q q v).eqTrans (mul_eq_zero_of_left (eqb_of_ne hn)))

/-- The row of the unit residue is `f(c)`. -/
theorem ga_id_on (f : PTm 2) {c q v : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] inst2 (rowB (gaRowB gaIdB f)) (rem (succ zero) q) (pairT c (pairT q (pairT q v))) ≐
      inst2 f c v := by
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (Syn.shift c ≐ var 0) ⟶
      (inst2 (rowB (gaCellB gaIdB f)) (var 0)
        (Syn.shift (pairT (rem (succ zero) q) (pairT c (pairT q (pairT q v))))) ≐ zero))) := by
    simp only [shift_pairT, ga_sh_rem, ga_sh_one]
    exact .allI (.impI (.impI (ga_id_cell_off f (Order.shift_one_le hq).wk.wk Prf.hyp1 Prf.hyp0)))
  have h1 : Γ ⊢[PRAAx] eqb (rem (rem (succ zero) q * c) q) c ≐ succ zero := eqb_of_eq (ga_rem_one_mul hq hc)
  have h2 : Γ ⊢[PRAAx] inst2 gaIdB (rem (succ zero) q) q ≐ succ zero := by
    rw [inst2_gaIdB]; exact eqb_of_eq (.eqRefl _)
  have hd : Γ ⊢[PRAAx] inst2 (rowB (gaCellB gaIdB f)) c
      (pairT (rem (succ zero) q) (pairT c (pairT q (pairT q v)))) ≐ inst2 f c v := by
    refine (ga_row_at (gaCellB gaIdB f) (rem (succ zero) q) c (pairT c (pairT q (pairT q v)))).eqTrans
      ((ga_cell_at gaIdB f (rem (succ zero) q) c c q q v).eqTrans ?_)
    exact (congrMul h1 (congrMul h2 (.eqRefl _))).eqTrans ((one_mul _).eqTrans (one_mul _))
  exact (ga_term_at gaIdB f (rem (succ zero) q) c q q v).eqTrans
    ((ga_sum_single (rowB (gaCellB gaIdB f)) hc hz).eqTrans hd)

/-- Target 1: `(e ∗ f)(c) = f(c)` for `c < q`. -/
theorem ga_id_left (f : PTm 2) {q c v : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] gaMul gaIdB f q c q v ≐ inst2 f c v := by
  have hr : Γ ⊢[PRAAx] lt (rem (succ zero) q) q := rem_lt (succ zero) q hq
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (Syn.shift (rem (succ zero) q) ≐ var 0) ⟶
      (inst2 (rowB (gaRowB gaIdB f)) (var 0) (Syn.shift (pairT c (pairT q (pairT q v)))) ≐ zero))) := by
    simp only [shift_pairT, ga_sh_rem, ga_sh_one]
    exact .allI (.impI (.impI (ga_id_off f Prf.hyp0)))
  exact (ga_mul_at gaIdB f q c q v).eqTrans
    ((ga_sum_single (rowB (gaRowB gaIdB f)) hr hz).eqTrans (ga_id_on f hq hc))

/-! ## Target 2: commutativity -/

theorem ga_comm_cell (f g : PTm 2) (x y c q u v : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB (gaCellB f g)) x (pairT y (pairT c (pairT q (pairT u v)))) ≐
      inst2 (rowB (gaCellB g f)) x (pairT y (pairT c (pairT q (pairT v u)))) := by
  have hL : Γ ⊢[PRAAx] inst2 (colB (gaCellB f g)) x (pairT y (pairT c (pairT q (pairT u v)))) ≐
      eqb (rem (x * y) q) c * (inst2 f x u * inst2 g y v) :=
    (ga_col_at (gaCellB f g) x y (pairT c (pairT q (pairT u v)))).eqTrans (ga_cell_at f g x y c q u v)
  have hR : Γ ⊢[PRAAx] inst2 (rowB (gaCellB g f)) x (pairT y (pairT c (pairT q (pairT v u)))) ≐
      eqb (rem (y * x) q) c * (inst2 g y v * inst2 f x u) :=
    (ga_row_at (gaCellB g f) y x (pairT c (pairT q (pairT v u)))).eqTrans (ga_cell_at g f y x c q v u)
  have hM : Γ ⊢[PRAAx] eqb (rem (x * y) q) c * (inst2 f x u * inst2 g y v) ≐
      eqb (rem (y * x) q) c * (inst2 g y v * inst2 f x u) :=
    congrMul (Common.congrEqb (congrAp2 remF (mul_comm x y) (.eqRefl q)) (.eqRefl c)) (mul_comm _ _)
  exact hL.eqTrans (hM.eqTrans hR.eqSymm)

theorem ga_comm_col (f g : PTm 2) (y q c u v : PTm k) :
    Γ ⊢[PRAAx] inst2 (pB (gaCellB f g)) y (pairT q (pairT c (pairT q (pairT u v)))) ≐
      inst2 (oB (gaCellB g f)) y (pairT q (pairT c (pairT q (pairT v u)))) := by
  have h1 : Γ ⊢[PRAAx] inst2 (pB (gaCellB f g)) y (pairT q (pairT c (pairT q (pairT u v)))) ≐
      ap2 (sumF (colB (gaCellB f g))) q (pairT y (pairT c (pairT q (pairT u v)))) :=
    ga_colSum_at (gaCellB f g) y q (pairT c (pairT q (pairT u v)))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (gaCellB f g))) q (pairT y (pairT c (pairT q (pairT u v)))) ≐
      ap2 (sumF (rowB (gaCellB g f))) q (pairT y (pairT c (pairT q (pairT v u)))) := by
    refine sum_congr_bounded (colB (gaCellB f g)) (rowB (gaCellB g f))
      (pairT y (pairT c (pairT q (pairT u v)))) (pairT y (pairT c (pairT q (pairT v u)))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact ga_comm_cell f g (var 0) (Syn.shift y) (Syn.shift c) (Syn.shift q) (Syn.shift u) (Syn.shift v)
  exact h1.eqTrans (h2.eqTrans (oB_at (gaCellB g f) y q (pairT c (pairT q (pairT v u)))).eqSymm)

/-- Target 2: `(f ∗ g)(c) = (g ∗ f)(c)`. -/
theorem ga_mul_comm (f g : PTm 2) (q c u v : PTm k) :
    Γ ⊢[PRAAx] gaMul f g q c u v ≐ gaMul g f q c v u := by
  have h1 := ga_mul_double (Γ := Γ) f g q c u v
  have h2 := fubini (Γ := Γ) (gaCellB f g) q q (pairT c (pairT q (pairT u v)))
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (pB (gaCellB f g))) q (pairT q (pairT c (pairT q (pairT u v)))) ≐
      ap2 (sumF (oB (gaCellB g f))) q (pairT q (pairT c (pairT q (pairT v u)))) := by
    refine sum_congr_bounded (pB (gaCellB f g)) (oB (gaCellB g f)) (pairT q (pairT c (pairT q (pairT u v))))
      (pairT q (pairT c (pairT q (pairT v u)))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact ga_comm_col f g (var 0) (Syn.shift q) (Syn.shift c) (Syn.shift u) (Syn.shift v)
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (ga_mul_double g f q c v u).eqSymm))

/-- Target 1, right unit: `(f ∗ e)(c) = f(c)` for `c < q`. -/
theorem ga_id_right (f : PTm 2) {q c u : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] gaMul f gaIdB q c u q ≐ inst2 f c u :=
  (ga_mul_comm f gaIdB q c u q).eqTrans (ga_id_left f hq hc)

/-! ## Target 3: the mass of a product -/

theorem ga_mass_pt (f g : PTm 2) (y x c q u v : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaCellB f g)) y (pairT x (pairT c (pairT q (pairT u v)))) ≐
      inst2 (rowB (gaDeltaB f g)) y (pairT c (pairT x (pairT q (pairT u v)))) := by
  have hL : Γ ⊢[PRAAx] inst2 (rowB (gaCellB f g)) y (pairT x (pairT c (pairT q (pairT u v)))) ≐
      eqb (rem (x * y) q) c * (inst2 f x u * inst2 g y v) :=
    (ga_row_at (gaCellB f g) x y (pairT c (pairT q (pairT u v)))).eqTrans (ga_cell_at f g x y c q u v)
  have hR : Γ ⊢[PRAAx] inst2 (rowB (gaDeltaB f g)) y (pairT c (pairT x (pairT q (pairT u v)))) ≐
      eqb (rem (x * y) q) c * (inst2 f x u * inst2 g y v) :=
    (ga_row_at (gaDeltaB f g) c y (pairT x (pairT q (pairT u v)))).eqTrans (ga_delta_at f g c y x q u v)
  exact hL.eqTrans hR.eqSymm

/-- The column `c` of the sum over `(c, x)`, rewritten with `c` as an outer index. -/
theorem ga_mass_cell (f g : PTm 2) (c x q u v : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB (gaRowB f g)) c (pairT x (pairT q (pairT u v))) ≐
      inst2 (oB (gaDeltaB f g)) c (pairT q (pairT x (pairT q (pairT u v)))) := by
  have hL : Γ ⊢[PRAAx] inst2 (colB (gaRowB f g)) c (pairT x (pairT q (pairT u v))) ≐
      ap2 (sumF (rowB (gaCellB f g))) q (pairT x (pairT c (pairT q (pairT u v)))) := by
    refine (ga_col_at (gaRowB f g) c x (pairT q (pairT u v))).eqTrans ?_
    rw [inst3_gaRowB]
    exact congrAp2 (sumF (rowB (gaCellB f g))) (fst_pair _ _) (.eqRefl _)
  have hM : Γ ⊢[PRAAx] ap2 (sumF (rowB (gaCellB f g))) q (pairT x (pairT c (pairT q (pairT u v)))) ≐
      ap2 (sumF (rowB (gaDeltaB f g))) q (pairT c (pairT x (pairT q (pairT u v)))) := by
    refine sum_congr_bounded (rowB (gaCellB f g)) (rowB (gaDeltaB f g))
      (pairT x (pairT c (pairT q (pairT u v)))) (pairT c (pairT x (pairT q (pairT u v)))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact ga_mass_pt f g (var 0) (Syn.shift x) (Syn.shift c) (Syn.shift q) (Syn.shift u) (Syn.shift v)
  exact hL.eqTrans (hM.eqTrans (oB_at (gaDeltaB f g) c q (pairT x (pairT q (pairT u v)))).eqSymm)

theorem ga_delta_col (f g : PTm 2) (c y x q u v : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB (gaDeltaB f g)) c (pairT y (pairT x (pairT q (pairT u v)))) ≐
      eqb (rem (x * y) q) c * (inst2 f x u * inst2 g y v) :=
  (ga_col_at (gaDeltaB f g) c y (pairT x (pairT q (pairT u v)))).eqTrans (ga_delta_at f g c y x q u v)

/-- `Σ_{c<q} [x·y mod q = c] f(x, u) g(y, v) = f(x, u) g(y, v)`, as a scaled term of `g`. -/
theorem ga_mass_delta (f g : PTm 2) {y x q u v : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (pB (gaDeltaB f g)) y (pairT q (pairT x (pairT q (pairT u v)))) ≐
      inst2 (Foundations.EigenvalueBound.mB g) y (pairT (inst2 f x u) v) := by
  have hc : Γ ⊢[PRAAx] lt (rem (x * y) q) q := rem_lt (x * y) q hq
  have h1 : Γ ⊢[PRAAx] inst2 (pB (gaDeltaB f g)) y (pairT q (pairT x (pairT q (pairT u v)))) ≐
      ap2 (sumF (colB (gaDeltaB f g))) q (pairT y (pairT x (pairT q (pairT u v)))) :=
    ga_colSum_at (gaDeltaB f g) y q (pairT x (pairT q (pairT u v)))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (gaDeltaB f g))) q (pairT y (pairT x (pairT q (pairT u v)))) ≐
      inst2 f x u * inst2 g y v := by
    refine ga_sum_delta_const (colB (gaDeltaB f g)) hc ?_
    simp only [shift_pairT, ga_sh_rem, ga_sh_mul, ga_sh_inst2]
    exact .allI (.impI
      (ga_delta_col f g (var 0) (Syn.shift y) (Syn.shift x) (Syn.shift q) (Syn.shift u) (Syn.shift v)))
  exact h1.eqTrans (h2.eqTrans (Foundations.EigenvalueBound.mB_at g y (inst2 f x u) v).eqSymm)

/-- The column `x` of the sum over `(c, x)`: `Σ_{c<q} Σ_{y<q} cell = f(x, u) · Σ_{y<q} g(y, v)`. -/
theorem ga_mass_col (f g : PTm 2) {x q u v : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (pB (gaRowB f g)) x (pairT q (pairT q (pairT u v))) ≐
      inst2 (Foundations.EigenvalueBound.mB f) x (pairT (ap2 (sumF g) q v) u) := by
  have h1 : Γ ⊢[PRAAx] inst2 (pB (gaRowB f g)) x (pairT q (pairT q (pairT u v))) ≐
      ap2 (sumF (colB (gaRowB f g))) q (pairT x (pairT q (pairT u v))) :=
    ga_colSum_at (gaRowB f g) x q (pairT q (pairT u v))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (gaRowB f g))) q (pairT x (pairT q (pairT u v))) ≐
      ap2 (sumF (oB (gaDeltaB f g))) q (pairT q (pairT x (pairT q (pairT u v)))) := by
    refine sum_congr_bounded (colB (gaRowB f g)) (oB (gaDeltaB f g)) (pairT x (pairT q (pairT u v)))
      (pairT q (pairT x (pairT q (pairT u v)))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact ga_mass_cell f g (var 0) (Syn.shift x) (Syn.shift q) (Syn.shift u) (Syn.shift v)
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (oB (gaDeltaB f g))) q (pairT q (pairT x (pairT q (pairT u v)))) ≐
      ap2 (sumF (pB (gaDeltaB f g))) q (pairT q (pairT x (pairT q (pairT u v)))) :=
    fubini (gaDeltaB f g) q q (pairT x (pairT q (pairT u v)))
  have h4 : Γ ⊢[PRAAx] ap2 (sumF (pB (gaDeltaB f g))) q (pairT q (pairT x (pairT q (pairT u v)))) ≐
      ap2 (sumF (Foundations.EigenvalueBound.mB g)) q (pairT (inst2 f x u) v) := by
    refine sum_congr_bounded (pB (gaDeltaB f g)) (Foundations.EigenvalueBound.mB g)
      (pairT q (pairT x (pairT q (pairT u v)))) (pairT (inst2 f x u) v) q (.allI (.impI ?_))
    simp only [shift_pairT, ga_sh_inst2]
    exact ga_mass_delta f g (Order.shift_one_le hq).wk
  have h5 : Γ ⊢[PRAAx] ap2 (sumF (Foundations.EigenvalueBound.mB g)) q (pairT (inst2 f x u) v) ≐
      inst2 f x u * ap2 (sumF g) q v :=
    Foundations.EigenvalueBound.sum_scale g q (inst2 f x u) v
  have h6 : Γ ⊢[PRAAx] inst2 (Foundations.EigenvalueBound.mB f) x (pairT (ap2 (sumF g) q v) u) ≐
      ap2 (sumF g) q v * inst2 f x u :=
    Foundations.EigenvalueBound.mB_at f x (ap2 (sumF g) q v) u
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans (h5.eqTrans ((mul_comm _ _).eqTrans h6.eqSymm)))))

/-- Target 3: `Σ_{c<q} (f ∗ g)(c) = (Σ_{x<q} f(x, u)) · (Σ_{y<q} g(y, v))`. -/
theorem ga_mul_mass (f g : PTm 2) {q u v : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] ap2 (sumF (gaMulB f g)) q (gaPar q u v) ≐ ap2 (sumF f) q u * ap2 (sumF g) q v := by
  have h1 : Γ ⊢[PRAAx] ap2 (sumF (gaMulB f g)) q (gaPar q u v) ≐
      ap2 (sumF (pB (gaRowB f g))) q (pairT q (pairT q (pairT u v))) :=
    fubini (gaRowB f g) q q (pairT q (pairT u v))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (pB (gaRowB f g))) q (pairT q (pairT q (pairT u v))) ≐
      ap2 (sumF (Foundations.EigenvalueBound.mB f)) q (pairT (ap2 (sumF g) q v) u) := by
    refine sum_congr_bounded (pB (gaRowB f g)) (Foundations.EigenvalueBound.mB f)
      (pairT q (pairT q (pairT u v))) (pairT (ap2 (sumF g) q v) u) q (.allI (.impI ?_))
    simp only [shift_pairT, ga_sh_ap2]
    exact ga_mass_col f g (Order.shift_one_le hq).wk
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (Foundations.EigenvalueBound.mB f)) q (pairT (ap2 (sumF g) q v) u) ≐
      ap2 (sumF g) q v * ap2 (sumF f) q u :=
    Foundations.EigenvalueBound.sum_scale f q (ap2 (sumF g) q v) u
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (mul_comm _ _)))

/-! ## Target 6: the mass of the norm element -/

/-- Target 6: `Σ_{c<q} s(c) = φ(q)`. -/
theorem ga_unit_mass (q : PTm k) : Γ ⊢[PRAAx] ap2 (sumF gaUnitB) q q ≐ Totient.phi q :=
  .eqRefl _

/-! ## Target 5: translation by a unit permutes the units -/

/-- The cells of `f ∗ [a]` off `y = a` vanish. -/
theorem ga_pt_off (f : PTm 2) {x y c q u a : PTm k} (hne : Γ ⊢[PRAAx] neg (a ≐ y)) :
    Γ ⊢[PRAAx] inst2 (rowB (gaCellB f gaPtB)) y (pairT x (pairT c (pairT q (pairT u a)))) ≐ zero := by
  have hd : Γ ⊢[PRAAx] inst2 gaPtB y a ≐ zero := by
    rw [inst2_gaPtB]; exact eqb_of_ne (Order.ne_symm hne)
  exact (ga_row_at (gaCellB f gaPtB) x y (pairT c (pairT q (pairT u a)))).eqTrans
    ((ga_cell_at f gaPtB x y c q u a).eqTrans (mul_eq_zero_of_right (mul_eq_zero_of_right hd)))

/-- A row of `f ∗ [a]`: `Σ_{y<q} [x·y ≡ c] f(x) [y = a] = [x·a ≡ c] f(x)` for `a < q`. -/
theorem ga_pt_row (f : PTm 2) {x c q u a : PTm k} (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (gaCellB f gaPtB))) q (pairT x (pairT c (pairT q (pairT u a)))) ≐
      eqb (rem (x * a) q) c * inst2 f x u := by
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (Syn.shift a ≐ var 0) ⟶
      (inst2 (rowB (gaCellB f gaPtB)) (var 0) (Syn.shift (pairT x (pairT c (pairT q (pairT u a))))) ≐
        zero))) := by
    simp only [shift_pairT]
    exact .allI (.impI (.impI (ga_pt_off f Prf.hyp0)))
  have hd : Γ ⊢[PRAAx] inst2 gaPtB a a ≐ succ zero := by
    rw [inst2_gaPtB]; exact eqb_of_eq (.eqRefl _)
  have hc : Γ ⊢[PRAAx] inst2 (rowB (gaCellB f gaPtB)) a (pairT x (pairT c (pairT q (pairT u a)))) ≐
      eqb (rem (x * a) q) c * (inst2 f x u * inst2 gaPtB a a) :=
    (ga_row_at (gaCellB f gaPtB) x a (pairT c (pairT q (pairT u a)))).eqTrans (ga_cell_at f gaPtB x a c q u a)
  exact (ga_sum_single (rowB (gaCellB f gaPtB)) ha hz).eqTrans (hc.eqTrans
    (congrMul (.eqRefl _) ((congrMul (.eqRefl _) hd).eqTrans (Common.mul_one_right _))))

/-- `x₀` and `c` with `a·x₀ ≡ c`, `a` a unit, are units together. -/
theorem ga_unit_transport {x0 c q a : PTm k} (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] gcd a q ≐ succ zero) (hx0 : Γ ⊢[PRAAx] rem (a * x0) q ≐ rem c q) :
    Γ ⊢[PRAAx] inst2 gaUnitB x0 q ≐ inst2 gaUnitB c q := by
  rw [inst2_gaUnitB, inst2_gaUnitB]
  refine .orE (eq_or_ne (gcd c q) (succ zero)) ?_ ?_
  · let Δ : List (Fm PTm k) := (gcd c q ≐ succ zero) :: Γ
    have g1 : Δ ⊢[PRAAx] gcd (rem c q) q ≐ succ zero := Euler.cop_rem hq.wk Prf.hyp0
    have g2 : Δ ⊢[PRAAx] gcd (rem (a * x0) q) q ≐ succ zero :=
      (DiophantineNumberTheory.QuarticStep.congrGcd hx0.wk (.eqRefl q)).eqTrans g1
    have g3 : Δ ⊢[PRAAx] gcd x0 q ≐ succ zero := Euler.cop_of_mul hq.wk (Euler.cop_of_rem hq.wk g2)
    have g4 : Δ ⊢[PRAAx] gcd c q ≐ succ zero := Prf.hyp0
    exact (eqb_of_eq g3).eqTrans (eqb_of_eq g4).eqSymm
  · let Δ : List (Fm PTm k) := neg (gcd c q ≐ succ zero) :: Γ
    have hn : Δ ⊢[PRAAx] neg (gcd x0 q ≐ succ zero) := by
      refine .impI ?_
      let Δ' : List (Fm PTm k) := (gcd x0 q ≐ succ zero) :: Δ
      have g0 : Δ' ⊢[PRAAx] gcd x0 q ≐ succ zero := Prf.hyp0
      have g1 : Δ' ⊢[PRAAx] gcd (rem (a * x0) q) q ≐ succ zero :=
        Euler.cop_rem hq.wk.wk (Euler.cop_mul hq.wk.wk ha.wk.wk g0)
      have g2 : Δ' ⊢[PRAAx] gcd (rem c q) q ≐ succ zero :=
        (DiophantineNumberTheory.QuarticStep.congrGcd hx0.wk.wk.eqSymm (.eqRefl q)).eqTrans g1
      have g3 : Δ' ⊢[PRAAx] neg (gcd c q ≐ succ zero) := Prf.hyp1
      exact .impE g3 (Euler.cop_of_rem hq.wk.wk g2)
    have g4 : Δ ⊢[PRAAx] neg (gcd c q ≐ succ zero) := Prf.hyp0
    exact (eqb_of_ne hn).eqTrans (eqb_of_ne g4).eqSymm

/-- A row of `s ∗ [a]` off the solution `x₀` of `a·x ≡ c` vanishes. -/
theorem ga_tr_off {x x0 c q a : PTm k} (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] gcd a q ≐ succ zero)
    (haq : Γ ⊢[PRAAx] lt a q) (hc : Γ ⊢[PRAAx] lt c q) (hx : Γ ⊢[PRAAx] lt x q)
    (hx0lt : Γ ⊢[PRAAx] lt x0 q) (hx0 : Γ ⊢[PRAAx] rem (a * x0) q ≐ rem c q)
    (hne : Γ ⊢[PRAAx] neg (x0 ≐ x)) :
    Γ ⊢[PRAAx] inst2 (rowB (gaRowB gaUnitB gaPtB)) x (pairT c (pairT q (pairT q a))) ≐ zero := by
  have hn : Γ ⊢[PRAAx] neg (rem (x * a) q ≐ c) := by
    refine .impI ?_
    let Δ : List (Fm PTm k) := (rem (x * a) q ≐ c) :: Γ
    have h0 : Δ ⊢[PRAAx] rem (x * a) q ≐ c := Prf.hyp0
    have h1 : Δ ⊢[PRAAx] rem (a * x) q ≐ rem c q :=
      (congrAp2 remF (mul_comm a x) (.eqRefl q)).eqTrans (h0.eqTrans (Euler.rem_small hq.wk hc.wk).eqSymm)
    have u1 : Δ ⊢[PRAAx] x ≐ PowerResidue.res a q c := PowerResidue.res_unique hq.wk ha.wk hx.wk h1
    have u0 : Δ ⊢[PRAAx] x0 ≐ PowerResidue.res a q c := PowerResidue.res_unique hq.wk ha.wk hx0lt.wk hx0.wk
    exact .impE hne.wk (u0.eqTrans u1.eqSymm)
  exact (ga_term_at gaUnitB gaPtB x c q q a).eqTrans
    ((ga_pt_row gaUnitB (x := x) (c := c) (u := q) haq).eqTrans (mul_eq_zero_of_left (eqb_of_ne hn)))

/-- `(s ∗ [a])(c) = s(c)`, for any solution `x₀ < q` of `a·x₀ ≡ c`. -/
theorem ga_translate_at {q a c x0 : PTm k} (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] gcd a q ≐ succ zero)
    (haq : Γ ⊢[PRAAx] lt a q) (hc : Γ ⊢[PRAAx] lt c q) (hx0lt : Γ ⊢[PRAAx] lt x0 q)
    (hx0 : Γ ⊢[PRAAx] rem (a * x0) q ≐ rem c q) :
    Γ ⊢[PRAAx] gaMul gaUnitB gaPtB q c q a ≐ inst2 gaUnitB c q := by
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (Syn.shift x0 ≐ var 0) ⟶
      (inst2 (rowB (gaRowB gaUnitB gaPtB)) (var 0) (Syn.shift (pairT c (pairT q (pairT q a)))) ≐ zero))) := by
    simp only [shift_pairT]
    refine .allI (.impI (.impI ?_))
    let Δ : List (Fm PTm (k + 1)) :=
      neg (Syn.shift x0 ≐ var 0) :: lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
    have hq' : Δ ⊢[PRAAx] le two (Syn.shift q) := (Euler.shift_le_two hq).wk.wk
    have ha' : Δ ⊢[PRAAx] gcd (Syn.shift a) (Syn.shift q) ≐ succ zero := (Euler.shift_cop ha).wk.wk
    have haq' : Δ ⊢[PRAAx] lt (Syn.shift a) (Syn.shift q) := (Order.shift_lt haq).wk.wk
    have hc' : Δ ⊢[PRAAx] lt (Syn.shift c) (Syn.shift q) := (Order.shift_lt hc).wk.wk
    have hx0lt' : Δ ⊢[PRAAx] lt (Syn.shift x0) (Syn.shift q) := (Order.shift_lt hx0lt).wk.wk
    have hx0s : Γ.map Fm.shift ⊢[PRAAx] rem (Syn.shift a * Syn.shift x0) (Syn.shift q) ≐
        rem (Syn.shift c) (Syn.shift q) := by
      simpa only [Syn.shift, rem, subst_ap2, PTm.subst_mul] using Order.shift_eq hx0
    have hx : Δ ⊢[PRAAx] lt (var 0) (Syn.shift q) := Prf.hyp1
    have hne : Δ ⊢[PRAAx] neg (Syn.shift x0 ≐ var 0) := Prf.hyp0
    exact ga_tr_off hq' ha' haq' hc' hx hx0lt' hx0s.wk.wk hne
  have r0 : Γ ⊢[PRAAx] rem (x0 * a) q ≐ c :=
    (congrAp2 remF (mul_comm x0 a) (.eqRefl q)).eqTrans (hx0.eqTrans (Euler.rem_small hq hc))
  have hd : Γ ⊢[PRAAx] eqb (rem (x0 * a) q) c * inst2 gaUnitB x0 q ≐ inst2 gaUnitB c q :=
    (congrMul (eqb_of_eq r0) (.eqRefl _)).eqTrans ((one_mul _).eqTrans (ga_unit_transport hq ha hx0))
  exact (ga_mul_at gaUnitB gaPtB q c q a).eqTrans
    ((ga_sum_single (rowB (gaRowB gaUnitB gaPtB)) hx0lt hz).eqTrans
      ((ga_term_at gaUnitB gaPtB x0 c q q a).eqTrans
        ((ga_pt_row gaUnitB (x := x0) (c := c) (u := q) haq).eqTrans hd)))

/-- Target 5: `(s ∗ [a])(c) = s(c)` for a unit `a < q`, `c < q`, `q ≥ 2`. -/
theorem ga_norm_translate {q a c : PTm k} (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] gcd a q ≐ succ zero)
    (haq : Γ ⊢[PRAAx] lt a q) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] gaMul gaUnitB gaPtB q c q a ≐ inst2 gaUnitB c q :=
  ga_translate_at hq ha haq hc (PowerResidue.res_lt (D := a) (b := c) hq) (PowerResidue.res_spec (b := c) hq ha)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
