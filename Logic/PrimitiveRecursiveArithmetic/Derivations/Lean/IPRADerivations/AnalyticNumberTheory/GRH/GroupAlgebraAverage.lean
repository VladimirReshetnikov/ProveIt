import IPRADerivations.AnalyticNumberTheory.GRH.GroupAlgebra

/-!
# GRH in iPRA, step 59: the averaging element `S = Σ_g [g]`

The formal chapter `dsk:group-algebra` of the translation report uses the averaging element
`E = v⁻¹ Σ_g [g]` of the group algebra of `G = (ℤ/q)^×` (`v = |G| = φ(q)`), with

    E ∗ E = E        and        E ∗ a = (Σ_g a_g) · E   for `a` supported on `G`.

Over natural-number coefficients the element is `S = v E`, the norm element `gaUnitB` of
`GRH/GroupAlgebra` (coefficient `1` on every unit residue). This module proves, for `q ≥ 2` and
`c < q`:

1. `ga_mul_linear_right`: linearity of the product in its second factor, for arbitrary bodies,

       (g ∗ f)(c) = Σ_{y<q} f(y, v) · (g ∗ [y])(c),

   with the summand body `gaLinB g f` read at `⟨c, ⟨q, ⟨u, v⟩⟩⟩`. The double sum of `(g ∗ f)(c)`
   (`ga_mul_double`) is exchanged (`Core/Fubini.fubini`); the column `y` is
   `Σ_x [x·y ≡ c] g(x, u) f(y, v)`, whose terms are `f(y, v)` times the rows of `g ∗ [y]`
   (`ga_term_at`, `ga_pt_row`), and `f(y, v)` is pulled out (`EigenvalueBound.sum_scale`);
2. `ga_avg`: if `f` vanishes off the units, `(S ∗ f)(c) = (Σ_{y<q} f(y, v)) · S(c)`: per `y`, for a
   unit `y` the summand is `f(y) · S(c)` (`ga_norm_translate`), otherwise `f(y) = 0`;
3. `ga_avg_sq`: `(S ∗ S)(c) = φ(q) · S(c)` (`ga_unit_mass`), i.e. `E ∗ E = E`;
4. `ga_avg_right`: `(f ∗ S)(c) = (Σ_y f(y, v)) · S(c)` (`ga_mul_comm`), and `ga_avg_mass_zero`:
   `S ∗ f = 0` when moreover `Σ_y f(y, v) = 0`.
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

/-! ## A ring fact -/

/-- `e · (G · F) = F · (e · G)`. -/
theorem gav_ring (e G F : PTm k) : Γ ⊢[PRAAx] e * (G * F) ≐ F * (e * G) := by
  have h1 : Γ ⊢[PRAAx] e * (G * F) ≐ e * (F * G) := congrMul (.eqRefl e) (mul_comm G F)
  have h2 : Γ ⊢[PRAAx] e * (F * G) ≐ e * F * G := (mul_assoc e F G).eqSymm
  have h3 : Γ ⊢[PRAAx] e * F * G ≐ F * e * G := congrMul (mul_comm e F) (.eqRefl G)
  have h4 : Γ ⊢[PRAAx] F * e * G ≐ F * (e * G) := mul_assoc F e G
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4))

/-! ## The summand body -/

/-- The summand `f(y, v) · (g ∗ [y])(c)`: variable `0 = y`, variable `1 = ⟨c, ⟨q, ⟨u, v⟩⟩⟩`;
the product is read at `gaPar q u y = ⟨q, ⟨q, ⟨u, y⟩⟩⟩`. -/
def gaLinB (g f : PTm 2) : PTm 2 :=
  inst2 f (var 0 : PTm 2) (sndT (sndT (sndT (var 1)))) *
    inst2 (gaMulB g gaPtB) (fstT (var 1))
      (pairT (fstT (sndT (var 1))) (pairT (fstT (sndT (var 1))) (pairT (fstT (sndT (sndT (var 1)))) (var 0))))

theorem inst2_gaLinB (g f : PTm 2) (y w : PTm k) :
    inst2 (gaLinB g f) y w = inst2 f y (sndT (sndT (sndT w))) *
      inst2 (gaMulB g gaPtB) (fstT w)
        (pairT (fstT (sndT w)) (pairT (fstT (sndT w)) (pairT (fstT (sndT (sndT w))) y))) := by
  show Syn.subst ![y, w] (gaLinB g f) = _
  first
  | (simp only [gaLinB, PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, subst_pairT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp [gaLinB]; done)

/-- The summand at `⟨c, ⟨q, ⟨u, v⟩⟩⟩`. -/
theorem gav_lin_at (g f : PTm 2) (y c q u v : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaLinB g f) y (pairT c (pairT q (pairT u v))) ≐
      inst2 f y v * gaMul g gaPtB q c u y := by
  rw [inst2_gaLinB]
  exact congrMul (congrInst2 f (.eqRefl y) (ga_quad_4 c q u v))
    (congrInst2 (gaMulB g gaPtB) (ga_quad_1 c q u v)
      (congrPairT (ga_quad_2 c q u v) (congrPairT (ga_quad_2 c q u v)
        (congrPairT (ga_quad_3 c q u v) (.eqRefl y)))))

/-! ## Target 1: linearity in the second factor -/

/-- A cell of `g ∗ f`, read as a column term, is `f(y, v)` times the row `x` of `g ∗ [y]`. -/
theorem gav_cell (g f : PTm 2) {x y c q u v : PTm k} (hy : Γ ⊢[PRAAx] lt y q) :
    Γ ⊢[PRAAx] inst2 (colB (gaCellB g f)) x (pairT y (pairT c (pairT q (pairT u v)))) ≐
      inst2 (Foundations.EigenvalueBound.mB (rowB (gaRowB g gaPtB))) x
        (pairT (inst2 f y v) (pairT c (pairT q (pairT u y)))) := by
  have hL : Γ ⊢[PRAAx] inst2 (colB (gaCellB g f)) x (pairT y (pairT c (pairT q (pairT u v)))) ≐
      eqb (rem (x * y) q) c * (inst2 g x u * inst2 f y v) :=
    (ga_col_at (gaCellB g f) x y (pairT c (pairT q (pairT u v)))).eqTrans (ga_cell_at g f x y c q u v)
  have hT : Γ ⊢[PRAAx] inst2 (rowB (gaRowB g gaPtB)) x (pairT c (pairT q (pairT u y))) ≐
      eqb (rem (x * y) q) c * inst2 g x u :=
    (ga_term_at g gaPtB x c q u y).eqTrans (ga_pt_row g (x := x) (c := c) (u := u) hy)
  have hR : Γ ⊢[PRAAx] inst2 (Foundations.EigenvalueBound.mB (rowB (gaRowB g gaPtB))) x
        (pairT (inst2 f y v) (pairT c (pairT q (pairT u y)))) ≐
      inst2 f y v * (eqb (rem (x * y) q) c * inst2 g x u) :=
    (Foundations.EigenvalueBound.mB_at (rowB (gaRowB g gaPtB)) x (inst2 f y v)
      (pairT c (pairT q (pairT u y)))).eqTrans (congrMul (.eqRefl _) hT)
  have hM : Γ ⊢[PRAAx] eqb (rem (x * y) q) c * (inst2 g x u * inst2 f y v) ≐
      inst2 f y v * (eqb (rem (x * y) q) c * inst2 g x u) :=
    gav_ring (eqb (rem (x * y) q) c) (inst2 g x u) (inst2 f y v)
  exact hL.eqTrans (hM.eqTrans hR.eqSymm)

/-- The column `y` of `g ∗ f` is the summand `f(y, v) · (g ∗ [y])(c)`, for `y < q`. -/
theorem gav_col (g f : PTm 2) {y q c u v : PTm k} (hy : Γ ⊢[PRAAx] lt y q) :
    Γ ⊢[PRAAx] inst2 (pB (gaCellB g f)) y (pairT q (pairT c (pairT q (pairT u v)))) ≐
      inst2 (gaLinB g f) y (pairT c (pairT q (pairT u v))) := by
  have h1 : Γ ⊢[PRAAx] inst2 (pB (gaCellB g f)) y (pairT q (pairT c (pairT q (pairT u v)))) ≐
      ap2 (sumF (colB (gaCellB g f))) q (pairT y (pairT c (pairT q (pairT u v)))) :=
    ga_colSum_at (gaCellB g f) y q (pairT c (pairT q (pairT u v)))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (gaCellB g f))) q (pairT y (pairT c (pairT q (pairT u v)))) ≐
      ap2 (sumF (Foundations.EigenvalueBound.mB (rowB (gaRowB g gaPtB)))) q
        (pairT (inst2 f y v) (pairT c (pairT q (pairT u y)))) := by
    refine sum_congr_bounded (colB (gaCellB g f)) (Foundations.EigenvalueBound.mB (rowB (gaRowB g gaPtB)))
      (pairT y (pairT c (pairT q (pairT u v)))) (pairT (inst2 f y v) (pairT c (pairT q (pairT u y)))) q
      (.allI (.impI ?_))
    simp only [shift_pairT, ga_sh_inst2]
    exact gav_cell g f (x := var 0) (y := Syn.shift y) (c := Syn.shift c) (q := Syn.shift q)
      (u := Syn.shift u) (v := Syn.shift v) (Order.shift_lt hy).wk
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (Foundations.EigenvalueBound.mB (rowB (gaRowB g gaPtB)))) q
        (pairT (inst2 f y v) (pairT c (pairT q (pairT u y)))) ≐
      inst2 f y v * ap2 (sumF (rowB (gaRowB g gaPtB))) q (pairT c (pairT q (pairT u y))) :=
    Foundations.EigenvalueBound.sum_scale (rowB (gaRowB g gaPtB)) q (inst2 f y v) (pairT c (pairT q (pairT u y)))
  have h4 : Γ ⊢[PRAAx] inst2 f y v * ap2 (sumF (rowB (gaRowB g gaPtB))) q (pairT c (pairT q (pairT u y))) ≐
      inst2 f y v * gaMul g gaPtB q c u y :=
    congrMul (.eqRefl _) (ga_mul_at g gaPtB q c u y).eqSymm
  have h5 : Γ ⊢[PRAAx] inst2 f y v * gaMul g gaPtB q c u y ≐
      inst2 (gaLinB g f) y (pairT c (pairT q (pairT u v))) :=
    (gav_lin_at g f y c q u v).eqSymm
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans h5)))

/-- Target 1: `(g ∗ f)(c) = Σ_{y<q} f(y, v) · (g ∗ [y])(c)`. -/
theorem ga_mul_linear_right (g f : PTm 2) (q c u v : PTm k) :
    Γ ⊢[PRAAx] gaMul g f q c u v ≐ ap2 (sumF (gaLinB g f)) q (pairT c (pairT q (pairT u v))) := by
  have h1 : Γ ⊢[PRAAx] gaMul g f q c u v ≐
      ap2 (sumF (oB (gaCellB g f))) q (pairT q (pairT c (pairT q (pairT u v)))) :=
    ga_mul_double g f q c u v
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (oB (gaCellB g f))) q (pairT q (pairT c (pairT q (pairT u v)))) ≐
      ap2 (sumF (pB (gaCellB g f))) q (pairT q (pairT c (pairT q (pairT u v)))) :=
    fubini (gaCellB g f) q q (pairT c (pairT q (pairT u v)))
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (pB (gaCellB g f))) q (pairT q (pairT c (pairT q (pairT u v)))) ≐
      ap2 (sumF (gaLinB g f)) q (pairT c (pairT q (pairT u v))) := by
    refine sum_congr_bounded (pB (gaCellB g f)) (gaLinB g f) (pairT q (pairT c (pairT q (pairT u v))))
      (pairT c (pairT q (pairT u v))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gav_col g f (y := var 0) (q := Syn.shift q) (c := Syn.shift c) (u := Syn.shift u)
      (v := Syn.shift v) Prf.hyp0
  exact h1.eqTrans (h2.eqTrans h3)

/-! ## Target 2: `S ∗ f = (Σ f) · S` for `f` supported on the units -/

/-- The summand of `S ∗ f` at `y < q` is `S(c) · f(y, v)`: by translation for a unit `y`, and
because `f(y, v) = 0` otherwise. -/
theorem gav_term (f : PTm 2) {y q c v : PTm k} (hq : Γ ⊢[PRAAx] le two q) (hc : Γ ⊢[PRAAx] lt c q)
    (hy : Γ ⊢[PRAAx] lt y q) (hfy : Γ ⊢[PRAAx] neg (gcd y q ≐ succ zero) ⟶ (inst2 f y v ≐ zero)) :
    Γ ⊢[PRAAx] inst2 (gaLinB gaUnitB f) y (pairT c (pairT q (pairT q v))) ≐
      inst2 (Foundations.EigenvalueBound.mB f) y (pairT (inst2 gaUnitB c q) v) := by
  have hL : Γ ⊢[PRAAx] inst2 (gaLinB gaUnitB f) y (pairT c (pairT q (pairT q v))) ≐
      inst2 f y v * gaMul gaUnitB gaPtB q c q y :=
    gav_lin_at gaUnitB f y c q q v
  have hR : Γ ⊢[PRAAx] inst2 (Foundations.EigenvalueBound.mB f) y (pairT (inst2 gaUnitB c q) v) ≐
      inst2 gaUnitB c q * inst2 f y v :=
    Foundations.EigenvalueBound.mB_at f y (inst2 gaUnitB c q) v
  refine .orE (eq_or_ne (gcd y q) (succ zero)) ?_ ?_
  · let Δ : List (Fm PTm k) := (gcd y q ≐ succ zero) :: Γ
    have ht : Δ ⊢[PRAAx] gaMul gaUnitB gaPtB q c q y ≐ inst2 gaUnitB c q :=
      ga_norm_translate hq.wk Prf.hyp0 hy.wk hc.wk
    have e1 : Δ ⊢[PRAAx] inst2 f y v * gaMul gaUnitB gaPtB q c q y ≐ inst2 f y v * inst2 gaUnitB c q :=
      congrMul (.eqRefl _) ht
    have e2 : Δ ⊢[PRAAx] inst2 f y v * inst2 gaUnitB c q ≐ inst2 gaUnitB c q * inst2 f y v :=
      mul_comm (inst2 f y v) (inst2 gaUnitB c q)
    exact hL.wk.eqTrans (e1.eqTrans (e2.eqTrans hR.wk.eqSymm))
  · let Δ : List (Fm PTm k) := neg (gcd y q ≐ succ zero) :: Γ
    have hz : Δ ⊢[PRAAx] inst2 f y v ≐ zero := Prf.impE hfy.wk Prf.hyp0
    have e1 : Δ ⊢[PRAAx] inst2 f y v * gaMul gaUnitB gaPtB q c q y ≐ zero :=
      mul_eq_zero_of_left (b := gaMul gaUnitB gaPtB q c q y) hz
    have e2 : Δ ⊢[PRAAx] inst2 gaUnitB c q * inst2 f y v ≐ zero :=
      mul_eq_zero_of_right (a := inst2 gaUnitB c q) hz
    exact hL.wk.eqTrans (e1.eqTrans (hR.wk.eqTrans e2).eqSymm)

/-- Target 2: for `q ≥ 2`, `c < q` and `f(·, v)` vanishing off the units,
`(S ∗ f)(c) = (Σ_{y<q} f(y, v)) · S(c)`. -/
theorem ga_avg (f : PTm 2) {q c v : PTm k} (hq : Γ ⊢[PRAAx] le two q) (hc : Γ ⊢[PRAAx] lt c q)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (gcd (var 0) (Syn.shift q) ≐ succ zero) ⟶
      (inst2 f (var 0) (Syn.shift v) ≐ zero)))) :
    Γ ⊢[PRAAx] gaMul gaUnitB f q c q v ≐ ap2 (sumF f) q v * inst2 gaUnitB c q := by
  have h1 : Γ ⊢[PRAAx] gaMul gaUnitB f q c q v ≐
      ap2 (sumF (gaLinB gaUnitB f)) q (pairT c (pairT q (pairT q v))) :=
    ga_mul_linear_right gaUnitB f q c q v
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (gaLinB gaUnitB f)) q (pairT c (pairT q (pairT q v))) ≐
      ap2 (sumF (Foundations.EigenvalueBound.mB f)) q (pairT (inst2 gaUnitB c q) v) := by
    refine sum_congr_bounded (gaLinB gaUnitB f) (Foundations.EigenvalueBound.mB f)
      (pairT c (pairT q (pairT q v))) (pairT (inst2 gaUnitB c q) v) q (.allI (.impI ?_))
    simp only [shift_pairT, ga_sh_inst2]
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
    have hq' : Δ ⊢[PRAAx] le two (Syn.shift q) := (Euler.shift_le_two hq).wk
    have hc' : Δ ⊢[PRAAx] lt (Syn.shift c) (Syn.shift q) := (Order.shift_lt hc).wk
    have hy : Δ ⊢[PRAAx] lt (var 0) (Syn.shift q) := Prf.hyp0
    have hfy : Δ ⊢[PRAAx] neg (gcd (var 0) (Syn.shift q) ≐ succ zero) ⟶
        (inst2 f (var 0) (Syn.shift v) ≐ zero) :=
      Prf.impE hf.allOpen.wk Prf.hyp0
    exact gav_term f hq' hc' hy hfy
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (Foundations.EigenvalueBound.mB f)) q (pairT (inst2 gaUnitB c q) v) ≐
      inst2 gaUnitB c q * ap2 (sumF f) q v :=
    Foundations.EigenvalueBound.sum_scale f q (inst2 gaUnitB c q) v
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (mul_comm (inst2 gaUnitB c q) (ap2 (sumF f) q v))))

/-! ## Target 3: `S ∗ S = φ(q) · S` -/

/-- Target 3: `(S ∗ S)(c) = φ(q) · S(c)` for `q ≥ 2`, `c < q`. -/
theorem ga_avg_sq {q c : PTm k} (hq : Γ ⊢[PRAAx] le two q) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] gaMul gaUnitB gaUnitB q c q q ≐ Totient.phi q * inst2 gaUnitB c q := by
  have hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (gcd (var 0) (Syn.shift q) ≐ succ zero) ⟶
      (inst2 gaUnitB (var 0) (Syn.shift q) ≐ zero))) := by
    refine .allI (.impI (.impI ?_))
    rw [inst2_gaUnitB]
    exact eqb_of_ne Prf.hyp0
  have h1 : Γ ⊢[PRAAx] gaMul gaUnitB gaUnitB q c q q ≐ ap2 (sumF gaUnitB) q q * inst2 gaUnitB c q :=
    ga_avg gaUnitB (v := q) hq hc hf
  exact h1.eqTrans (congrMul (ga_unit_mass q) (.eqRefl _))

/-! ## Target 4: the right-hand version, and mass zero -/

/-- Target 4: `(f ∗ S)(c) = (Σ_{y<q} f(y, v)) · S(c)` for `f(·, v)` vanishing off the units. -/
theorem ga_avg_right (f : PTm 2) {q c v : PTm k} (hq : Γ ⊢[PRAAx] le two q) (hc : Γ ⊢[PRAAx] lt c q)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (gcd (var 0) (Syn.shift q) ≐ succ zero) ⟶
      (inst2 f (var 0) (Syn.shift v) ≐ zero)))) :
    Γ ⊢[PRAAx] gaMul f gaUnitB q c v q ≐ ap2 (sumF f) q v * inst2 gaUnitB c q :=
  (ga_mul_comm f gaUnitB q c v q).eqTrans (ga_avg f hq hc hf)

/-- `(S ∗ f)(c) = 0` when `f(·, v)` vanishes off the units and has mass `0`. -/
theorem ga_avg_mass_zero (f : PTm 2) {q c v : PTm k} (hq : Γ ⊢[PRAAx] le two q) (hc : Γ ⊢[PRAAx] lt c q)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (gcd (var 0) (Syn.shift q) ≐ succ zero) ⟶
      (inst2 f (var 0) (Syn.shift v) ≐ zero))))
    (hs : Γ ⊢[PRAAx] ap2 (sumF f) q v ≐ zero) :
    Γ ⊢[PRAAx] gaMul gaUnitB f q c q v ≐ zero :=
  (ga_avg f hq hc hf).eqTrans (mul_eq_zero_of_left hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
