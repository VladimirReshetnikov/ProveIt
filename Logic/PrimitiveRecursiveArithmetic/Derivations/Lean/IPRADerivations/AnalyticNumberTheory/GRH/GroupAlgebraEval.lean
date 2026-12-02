import IPRADerivations.AnalyticNumberTheory.GRH.GroupAlgebraSigned

/-!
# GRH in iPRA, step 56: evaluation at a real character and the group certificate inequality

The formal chapter `dsk:group-algebra` of the translation report proves the group inequality
`|Û(χ)| ≥ (1 − ‖e − U ∗ V‖₁) / ‖V‖₁` from `|1 − Û V̂| ≤ ‖e − U ∗ V‖₁` and `|V̂| ≤ ‖V‖₁`. This module
proves it, multiplied out (no division), for every **real** character and signed integer coefficients:

    1 ≤ |Û(χ)| · ‖V‖₁ + ‖e − U ∗ V‖₁                                              (`ga_certificate`).

Complex characters are not covered: a character here takes the values `−1, 0, 1` only.

**Characters.** A real character modulo `q` is a pair of bodies `χ⁺, χ⁻ : PTm 2` read at `(c, t)`,
with value `χ(c) = χ⁺(c, t) − χ⁻(c, t)`. It enters through the shared hypotheses (verbatim in every
statement below): `hmP`/`hmM` (multiplicativity of the two parts, `χ(x y mod q) = χ(x) χ(y)` for
`x, y < q`), `hb` (`χ⁺(c) + χ⁻(c) ≤ 1` for `c < q`), `h1P`/`h1M` (`χ(1 mod q) = 1`).

**Evaluation.** A signed element `F = (f⁺, f⁻)` of `GRH/GroupAlgebraSigned` (parameter `u`) is
evaluated at `χ` as the signed value `evP − evM` of two natural sums, read at `⟨u, t⟩`:

    evP F = Σ_{c<q} (f⁺(c, u) χ⁺(c, t) + f⁻(c, u) χ⁻(c, t))       (body `gaEvPB`),
    evM F = Σ_{c<q} (f⁺(c, u) χ⁻(c, t) + f⁻(c, u) χ⁺(c, t))       (body `gaEvMB`),

both sums of the products `gaEvB f w = f(c, fst z) · w(c, snd z)`.

**Results.**

1. `ga_weighted_mass`: `Σ_{c<q} (f ∗ g)(c) w(c, t) = Σ_{x<q} Σ_{y<q} f(x, u) g(y, v) w(x y mod q, t)`
   (`q ≥ 1`), the weighted form of `GroupAlgebra.ga_mul_mass`: the weight is pushed into the cells
   (`gaWCellB`), two exchanges (`Core/Fubini.fubini`) bring the sum over `c` inside, where only
   `c = x y mod q` survives (`ga_sum_single`). With a multiplicative weight the double sum factors
   (`ga_eval_sep`): `Σ_c (f ∗ g)(c) χ^±(c)` is a sum of two products of single evaluations;
2. `ga_eval_mul_pos`, `ga_eval_mul_neg`: the evaluation of a signed product is the signed product of the
   evaluations, `evP(F ∗ G) = evP F evP G + evM F evM G`, `evM(F ∗ G) = evP F evM G + evM F evP G`;
3. `ga_eval_unit_pos`, `ga_eval_unit_neg`: `evP(e, 0) = 1`, `evM(e, 0) = 0`;
4. `ga_eval_le_norm`: `|evP F − evM F| ≤ ‖F‖₁`, termwise `GroupAlgebraSigned.absd_mul_le` and
   `|χ⁺(c) − χ⁻(c)| ≤ χ⁺(c) + χ⁻(c) ≤ 1`;
5. `ga_eval_sub_pos`, `ga_eval_sub_neg`: `evP(e − X) = 1 + evM X`, `evM(e − X) = evP X`;
6. `ga_certificate`: with `X = U ∗ V`, `1 ≤ |evP U − evM U| · ‖V‖₁ + ‖e − X‖₁`. From 5 and 4,
   `|(1 + evM X) − evP X| ≤ ‖e − X‖₁`; from 2, 4 and `absd_mul_le`, `|evP X − evM X| ≤ |Û| ‖V‖₁`; and
   `1 ≤ |P − M| + |(1 + M) − P|` for all naturals (`gev_one_le`).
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

/-- The evaluation body `f(c, fst z) · w(c, snd z)`: an element `f` (parameter `u`) weighted by a
character part `w` (parameter `t`), read at `z = ⟨u, t⟩`. -/
def gaEvB (f w : PTm 2) : PTm 2 := FactorialLambda.fB f * FactorialLambda.sB w

/-- The positive part `f⁺ χ⁺ + f⁻ χ⁻` of the evaluation of `(f⁺, f⁻)` at `χ = χ⁺ − χ⁻`, at `⟨u, t⟩`. -/
abbrev gaEvPB (fp fm χp χm : PTm 2) : PTm 2 := addBody (gaEvB fp χp) (gaEvB fm χm)

/-- The negative part `f⁺ χ⁻ + f⁻ χ⁺` of the evaluation, at `⟨u, t⟩`. -/
abbrev gaEvMB (fp fm χp χm : PTm 2) : PTm 2 := addBody (gaEvB fp χm) (gaEvB fm χp)

/-- `evP F = Σ_{c<q} (f⁺(c, u) χ⁺(c, t) + f⁻(c, u) χ⁻(c, t))`. -/
abbrev evP (fp fm χp χm : PTm 2) (q u t : PTm k) : PTm k := ap2 (sumF (gaEvPB fp fm χp χm)) q (pairT u t)

/-- `evM F = Σ_{c<q} (f⁺(c, u) χ⁻(c, t) + f⁻(c, u) χ⁺(c, t))`. -/
abbrev evM (fp fm χp χm : PTm 2) (q u t : PTm k) : PTm k := ap2 (sumF (gaEvMB fp fm χp χm)) q (pairT u t)

/-- The weighted cell `[x·y mod q = c] · (f(x, u) g(y, v)) · w(c, t)`: variables `0 = c`, `1 = y`,
`2 = ⟨x, ⟨q, ⟨u, ⟨v, t⟩⟩⟩⟩`. -/
def gaWCellB (f g w : PTm 2) : PTm 3 :=
  eqb (rem (fstT (var 2) * var 1) (fstT (sndT (var 2)))) (var 0) *
    ((inst2 f (fstT (var 2)) (fstT (sndT (sndT (var 2)))) *
        inst2 g (var 1) (fstT (sndT (sndT (sndT (var 2)))))) *
      inst2 w (var 0) (sndT (sndT (sndT (sndT (var 2))))))

/-- The weighted row `Σ_{y < q} cell(c, y, ⟨x, Z⟩)`: variables `0 = c`, `1 = x`,
`2 = Z = ⟨q, ⟨u, ⟨v, t⟩⟩⟩`. -/
def gaWRowB (f g w : PTm 2) : PTm 3 :=
  ap2 (sumF (rowB (gaWCellB f g w))) (fstT (var 2)) (pairT (var 0) (pairT (var 1) (var 2)))

/-- The collapsed cell `f(x, u) g(y, v) · w(x·y mod q, t)`: variables `0 = x`, `1 = y`,
`2 = Z = ⟨q, ⟨u, ⟨v, t⟩⟩⟩`. -/
def gaWPairB (f g w : PTm 2) : PTm 3 :=
  (inst2 f (var 0) (fstT (sndT (var 2))) * inst2 g (var 1) (fstT (sndT (sndT (var 2))))) *
    inst2 w (rem (var 0 * var 1) (fstT (var 2))) (sndT (sndT (sndT (var 2))))

theorem inst2_gaEvB (f w : PTm 2) (c z : PTm k) :
    inst2 (gaEvB f w) c z = inst2 f c (fstT z) * inst2 w c (sndT z) := by
  have e : inst2 (gaEvB f w) c z =
      inst2 (FactorialLambda.fB f) c z * inst2 (FactorialLambda.sB w) c z := by
    first
    | (simp only [gaEvB, inst2, PTm.subst_mul]; done)
    | (simp [gaEvB, inst2]; done)
  rw [e, FactorialLambda.inst2_fB, FactorialLambda.inst2_sB]

theorem inst2_gaEvPB (fp fm χp χm : PTm 2) (c z : PTm k) :
    inst2 (gaEvPB fp fm χp χm) c z = inst2 (gaEvB fp χp) c z + inst2 (gaEvB fm χm) c z :=
  inst2_addBody (gaEvB fp χp) (gaEvB fm χm) c z

theorem inst2_gaEvMB (fp fm χp χm : PTm 2) (c z : PTm k) :
    inst2 (gaEvMB fp fm χp χm) c z = inst2 (gaEvB fp χm) c z + inst2 (gaEvB fm χp) c z :=
  inst2_addBody (gaEvB fp χm) (gaEvB fm χp) c z

theorem inst3_gaWCellB (f g w : PTm 2) (c y z : PTm k) :
    inst3 (gaWCellB f g w) c y z = eqb (rem (fstT z * y) (fstT (sndT z))) c *
      ((inst2 f (fstT z) (fstT (sndT (sndT z))) * inst2 g y (fstT (sndT (sndT (sndT z))))) *
        inst2 w c (sndT (sndT (sndT (sndT z))))) := by
  first
  | (simp only [inst3, gaWCellB, PTm.subst_mul, subst_eqb, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; done)
  | (simp [inst3, gaWCellB]; done)

theorem inst3_gaWRowB (f g w : PTm 2) (c x z : PTm k) :
    inst3 (gaWRowB f g w) c x z = ap2 (sumF (rowB (gaWCellB f g w))) (fstT z) (pairT c (pairT x z)) := by
  first
  | (simp only [inst3, gaWRowB, subst_ap2, subst_fstT, subst_pairT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; done)
  | (simp [inst3, gaWRowB]; done)

theorem inst3_gaWPairB (f g w : PTm 2) (x y z : PTm k) :
    inst3 (gaWPairB f g w) x y z = (inst2 f x (fstT (sndT z)) * inst2 g y (fstT (sndT (sndT z)))) *
      inst2 w (rem (x * y) (fstT z)) (sndT (sndT (sndT z))) := by
  first
  | (simp only [inst3, gaWPairB, PTm.subst_mul, rem, subst_ap2, subst_fstT, subst_sndT, subst_inst2,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; done)
  | (simp [inst3, gaWPairB]; done)

theorem gev_inst2_zero (c u : PTm k) : inst2 (zero : PTm 2) c u = zero := by simp [inst2]

/-! ## Reading the bodies -/

/-- `(f · w)(c)` read at `⟨u, t⟩`. -/
theorem gev_ev_at (f w : PTm 2) (c u t : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaEvB f w) c (pairT u t) ≐ inst2 f c u * inst2 w c t := by
  rw [inst2_gaEvB]
  exact congrMul (congrInst2 f (.eqRefl _) (fst_pair u t)) (congrInst2 w (.eqRefl _) (snd_pair u t))

theorem gev_ev_zero (w : PTm 2) (c u t : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaEvB (zero : PTm 2) w) c (pairT u t) ≐ zero := by
  refine (gev_ev_at (zero : PTm 2) w c u t).eqTrans ?_
  rw [gev_inst2_zero]
  exact mul_eq_zero_of_left (.eqRefl _)

theorem gev_id_ev (w : PTm 2) (c q t : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaEvB gaIdB w) c (pairT q t) ≐ eqb c (rem (succ zero) q) * inst2 w c t := by
  refine (gev_ev_at gaIdB w c q t).eqTrans ?_
  rw [inst2_gaIdB]
  exact .eqRefl _

theorem gev_cell_at (f g w : PTm 2) (c y x q u v t : PTm k) :
    Γ ⊢[PRAAx] inst3 (gaWCellB f g w) c y (pairT x (pairT q (pairT u (pairT v t)))) ≐
      eqb (rem (x * y) q) c * ((inst2 f x u * inst2 g y v) * inst2 w c t) := by
  rw [inst3_gaWCellB]
  have hx : Γ ⊢[PRAAx] fstT (pairT x (pairT q (pairT u (pairT v t)))) ≐ x := fst_pair _ _
  have hZ : Γ ⊢[PRAAx] sndT (pairT x (pairT q (pairT u (pairT v t)))) ≐ pairT q (pairT u (pairT v t)) :=
    snd_pair _ _
  have hq : Γ ⊢[PRAAx] fstT (sndT (pairT x (pairT q (pairT u (pairT v t))))) ≐ q :=
    (congrFstT hZ).eqTrans (ga_quad_1 q u v t)
  have hu : Γ ⊢[PRAAx] fstT (sndT (sndT (pairT x (pairT q (pairT u (pairT v t)))))) ≐ u :=
    (congrFstT (congrSndT hZ)).eqTrans (ga_quad_2 q u v t)
  have hv : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (pairT x (pairT q (pairT u (pairT v t))))))) ≐ v :=
    (congrFstT (congrSndT (congrSndT hZ))).eqTrans (ga_quad_3 q u v t)
  have ht : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (pairT x (pairT q (pairT u (pairT v t))))))) ≐ t :=
    (congrSndT (congrSndT (congrSndT hZ))).eqTrans (ga_quad_4 q u v t)
  exact congrMul (Common.congrEqb (congrAp2 remF (congrMul hx (.eqRefl y)) hq) (.eqRefl c))
    (congrMul (congrMul (congrInst2 f hx hu) (congrInst2 g (.eqRefl y) hv)) (congrInst2 w (.eqRefl c) ht))

theorem gev_wpair_at (f g w : PTm 2) (x y q u v t : PTm k) :
    Γ ⊢[PRAAx] inst3 (gaWPairB f g w) x y (pairT q (pairT u (pairT v t))) ≐
      (inst2 f x u * inst2 g y v) * inst2 w (rem (x * y) q) t := by
  rw [inst3_gaWPairB]
  exact congrMul
    (congrMul (congrInst2 f (.eqRefl x) (ga_quad_2 q u v t)) (congrInst2 g (.eqRefl y) (ga_quad_3 q u v t)))
    (congrInst2 w (congrAp2 remF (.eqRefl _) (ga_quad_1 q u v t)) (ga_quad_4 q u v t))

theorem gev_cell_col (f g w : PTm 2) (c y x q u v t : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB (gaWCellB f g w)) c (pairT y (pairT x (pairT q (pairT u (pairT v t))))) ≐
      eqb (rem (x * y) q) c * ((inst2 f x u * inst2 g y v) * inst2 w c t) :=
  (ga_col_at (gaWCellB f g w) c y (pairT x (pairT q (pairT u (pairT v t))))).eqTrans
    (gev_cell_at f g w c y x q u v t)

/-! ## Ring identities (atoms) -/

theorem gev_ring_w (e F W : PTm k) : Γ ⊢[PRAAx] e * (F * W) ≐ W * (e * F) := by ipra_ring

theorem gev_ring_sep (F G A B A' B' : PTm k) :
    Γ ⊢[PRAAx] (F * G) * (A * B + A' * B') ≐ (F * A) * (G * B) + (F * A') * (G * B') := by ipra_ring

theorem gev_ring_sub (E M P X Q : PTm k) :
    Γ ⊢[PRAAx] (E + M) * P + X * Q ≐ E * P + (X * Q + M * P) := by ipra_ring

theorem gev_ring_P (Pp Pm Mp Mm Gp Gm Hp Hm : PTm k) :
    Γ ⊢[PRAAx] ((Pp * Gp + Pm * Gm) + (Mp * Hp + Mm * Hm)) + ((Pp * Hm + Pm * Hp) + (Mp * Gm + Mm * Gp)) ≐
      (Pp + Mm) * (Gp + Hm) + (Pm + Mp) * (Gm + Hp) := by ipra_ring

theorem gev_ring_M (Pp Pm Mp Mm Gp Gm Hp Hm : PTm k) :
    Γ ⊢[PRAAx] ((Pp * Gm + Pm * Gp) + (Mp * Hm + Mm * Hp)) + ((Pp * Hp + Pm * Hm) + (Mp * Gp + Mm * Gm)) ≐
      (Pp + Mm) * (Gm + Hp) + (Pm + Mp) * (Gp + Hm) := by ipra_ring

/-! ## Two sum tools -/

/-- `Σ_{i<N} h(i, y) = K · Σ_{i<N} f(i, x)` when `h(i, y) = K f(i, x)` below `N`. -/
theorem gev_sum_scale (h f : PTm 2) {N K x y : PTm k}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 h (var 0) (Syn.shift y) ≐ Syn.shift K * inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N y ≐ K * ap2 (sumF f) N x := by
  refine (sum_congr_bounded h (Foundations.EigenvalueBound.mB f) y (pairT K x) N (.allI (.impI ?_))).eqTrans
    (Foundations.EigenvalueBound.sum_scale f N K x)
  rw [shift_pairT]
  exact (Prf.impE hp.allOpen.wk Prf.hyp0).eqTrans
    (Foundations.EigenvalueBound.mB_at f (var 0) (Syn.shift K) (Syn.shift x)).eqSymm

/-- `Σ h = K₁ Σ f₁ + K₂ Σ f₂` when `h = K₁ f₁ + K₂ f₂` below `N`. -/
theorem gev_sum_scale2 (h f1 f2 : PTm 2) {N z K1 x1 K2 x2 : PTm k}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 h (var 0) (Syn.shift z) ≐
      Syn.shift K1 * inst2 f1 (var 0) (Syn.shift x1) + Syn.shift K2 * inst2 f2 (var 0) (Syn.shift x2)))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N z ≐ K1 * ap2 (sumF f1) N x1 + K2 * ap2 (sumF f2) N x2 := by
  have hp' : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 h (var 0) (Syn.shift z) ≐
      inst2 (Foundations.EigenvalueBound.mB f1) (var 0) (Syn.shift (pairT K1 x1)) +
        inst2 (Foundations.EigenvalueBound.mB f2) (var 0) (Syn.shift (pairT K2 x2)))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT]
    exact (Prf.impE hp.allOpen.wk Prf.hyp0).eqTrans (congrAdd
      (Foundations.EigenvalueBound.mB_at f1 (var 0) (Syn.shift K1) (Syn.shift x1)).eqSymm
      (Foundations.EigenvalueBound.mB_at f2 (var 0) (Syn.shift K2) (Syn.shift x2)).eqSymm)
  exact (FactorialLambda.sum_add2 (Foundations.EigenvalueBound.mB f1) (Foundations.EigenvalueBound.mB f2) h
    hp').eqTrans (congrAdd (Foundations.EigenvalueBound.sum_scale f1 N K1 x1)
      (Foundations.EigenvalueBound.sum_scale f2 N K2 x2))

/-! ## Target 1: the weighted mass of a product -/

/-- A weighted cell is the weight times the cell of `GroupAlgebra`. -/
theorem gev_wcell_pt (f g w : PTm 2) (y c x q u v t : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaWCellB f g w)) y (pairT c (pairT x (pairT q (pairT u (pairT v t))))) ≐
      inst2 w c t * inst2 (rowB (gaCellB f g)) y (pairT x (pairT c (pairT q (pairT u v)))) :=
  (ga_row_at (gaWCellB f g w) c y (pairT x (pairT q (pairT u (pairT v t))))).eqTrans
    ((gev_cell_at f g w c y x q u v t).eqTrans
      ((gev_ring_w (eqb (rem (x * y) q) c) (inst2 f x u * inst2 g y v) (inst2 w c t)).eqTrans
        (congrMul (.eqRefl _) (gas_cell f g x y c q u v).eqSymm)))

/-- A weighted row is the weight times the row of `GroupAlgebra`. -/
theorem gev_wcol (f g w : PTm 2) (x c q u v t : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaWRowB f g w)) x (pairT c (pairT q (pairT u (pairT v t)))) ≐
      inst2 w c t * inst2 (rowB (gaRowB f g)) x (pairT c (pairT q (pairT u v))) := by
  have hL : Γ ⊢[PRAAx] inst2 (rowB (gaWRowB f g w)) x (pairT c (pairT q (pairT u (pairT v t)))) ≐
      ap2 (sumF (rowB (gaWCellB f g w))) q (pairT c (pairT x (pairT q (pairT u (pairT v t))))) := by
    refine (ga_row_at (gaWRowB f g w) c x (pairT q (pairT u (pairT v t)))).eqTrans ?_
    rw [inst3_gaWRowB]
    exact congrAp2 (sumF (rowB (gaWCellB f g w))) (ga_quad_1 q u v t) (.eqRefl _)
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (rowB (gaWCellB f g w)) (var 0) (Syn.shift (pairT c (pairT x (pairT q (pairT u (pairT v t)))))) ≐
        Syn.shift (inst2 w c t) *
          inst2 (rowB (gaCellB f g)) (var 0) (Syn.shift (pairT x (pairT c (pairT q (pairT u v))))))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, ga_sh_inst2]
    exact gev_wcell_pt f g w (var 0) (Syn.shift c) (Syn.shift x) (Syn.shift q) (Syn.shift u) (Syn.shift v)
      (Syn.shift t)
  have hS : Γ ⊢[PRAAx] ap2 (sumF (rowB (gaWCellB f g w))) q
        (pairT c (pairT x (pairT q (pairT u (pairT v t))))) ≐
      inst2 w c t * ap2 (sumF (rowB (gaCellB f g))) q (pairT x (pairT c (pairT q (pairT u v)))) :=
    gev_sum_scale (rowB (gaWCellB f g w)) (rowB (gaCellB f g)) (N := q) (K := inst2 w c t)
      (x := pairT x (pairT c (pairT q (pairT u v)))) (y := pairT c (pairT x (pairT q (pairT u (pairT v t))))) hp
  exact hL.eqTrans (hS.eqTrans (congrMul (.eqRefl _) (ga_term_at f g x c q u v).eqSymm))

/-- The coefficient `c`: `(f ∗ g)(c) · w(c, t)` is the weighted double sum at `c`. -/
theorem gev_wcoef (f g w : PTm 2) (c q u v t : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaEvB (gaMulB f g) w) c (pairT (pairT q (pairT q (pairT u v))) t) ≐
      inst2 (oB (gaWRowB f g w)) c (pairT q (pairT q (pairT u (pairT v t)))) := by
  have e1 : Γ ⊢[PRAAx] inst2 (gaEvB (gaMulB f g) w) c (pairT (pairT q (pairT q (pairT u v))) t) ≐
      ap2 (sumF (rowB (gaRowB f g))) q (pairT c (pairT q (pairT u v))) * inst2 w c t :=
    (gev_ev_at (gaMulB f g) w c (pairT q (pairT q (pairT u v))) t).eqTrans
      (congrMul (ga_mul_at f g q c u v) (.eqRefl _))
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (rowB (gaWRowB f g w)) (var 0) (Syn.shift (pairT c (pairT q (pairT u (pairT v t))))) ≐
        Syn.shift (inst2 w c t) *
          inst2 (rowB (gaRowB f g)) (var 0) (Syn.shift (pairT c (pairT q (pairT u v)))))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, ga_sh_inst2]
    exact gev_wcol f g w (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift u) (Syn.shift v) (Syn.shift t)
  have e2 : Γ ⊢[PRAAx] inst2 (oB (gaWRowB f g w)) c (pairT q (pairT q (pairT u (pairT v t)))) ≐
      inst2 w c t * ap2 (sumF (rowB (gaRowB f g))) q (pairT c (pairT q (pairT u v))) :=
    (oB_at (gaWRowB f g w) c q (pairT q (pairT u (pairT v t)))).eqTrans
      (gev_sum_scale (rowB (gaWRowB f g w)) (rowB (gaRowB f g)) (N := q) (K := inst2 w c t)
        (x := pairT c (pairT q (pairT u v))) (y := pairT c (pairT q (pairT u (pairT v t)))) hp)
  exact e1.eqTrans ((mul_comm _ _).eqTrans e2.eqSymm)

/-- The row `x` of the weighted mass, as a row over `y` with `c` as an outer index. -/
theorem gev_wrow_col (f g w : PTm 2) (c x q u v t : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB (gaWRowB f g w)) c (pairT x (pairT q (pairT u (pairT v t)))) ≐
      inst2 (oB (gaWCellB f g w)) c (pairT q (pairT x (pairT q (pairT u (pairT v t))))) := by
  refine (ga_col_at (gaWRowB f g w) c x (pairT q (pairT u (pairT v t)))).eqTrans ?_
  rw [inst3_gaWRowB]
  exact (congrAp2 (sumF (rowB (gaWCellB f g w))) (ga_quad_1 q u v t) (.eqRefl _)).eqTrans
    (oB_at (gaWCellB f g w) c q (pairT x (pairT q (pairT u (pairT v t))))).eqSymm

/-- `Σ_{c<q} [x y ≡ c] f(x) g(y) w(c) = f(x) g(y) w(x y mod q)`. -/
theorem gev_wdelta (f g w : PTm 2) {y x q u v t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (pB (gaWCellB f g w)) y (pairT q (pairT x (pairT q (pairT u (pairT v t))))) ≐
      inst2 (rowB (gaWPairB f g w)) y (pairT x (pairT q (pairT u (pairT v t)))) := by
  have hc : Γ ⊢[PRAAx] lt (rem (x * y) q) q := rem_lt (x * y) q hq
  have h1 : Γ ⊢[PRAAx] inst2 (pB (gaWCellB f g w)) y (pairT q (pairT x (pairT q (pairT u (pairT v t))))) ≐
      ap2 (sumF (colB (gaWCellB f g w))) q (pairT y (pairT x (pairT q (pairT u (pairT v t))))) :=
    ga_colSum_at (gaWCellB f g w) y q (pairT x (pairT q (pairT u (pairT v t))))
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (Syn.shift (rem (x * y) q) ≐ var 0) ⟶
      (inst2 (colB (gaWCellB f g w)) (var 0) (Syn.shift (pairT y (pairT x (pairT q (pairT u (pairT v t)))))) ≐
        zero))) := by
    simp only [shift_pairT, ga_sh_rem, ga_sh_mul]
    refine .allI (.impI (.impI ?_))
    exact (gev_cell_col f g w (var 0) (Syn.shift y) (Syn.shift x) (Syn.shift q) (Syn.shift u) (Syn.shift v)
      (Syn.shift t)).eqTrans (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (gaWCellB f g w))) q (pairT y (pairT x (pairT q (pairT u (pairT v t))))) ≐
      inst2 (colB (gaWCellB f g w)) (rem (x * y) q) (pairT y (pairT x (pairT q (pairT u (pairT v t))))) :=
    ga_sum_single (colB (gaWCellB f g w)) hc hz
  have h3 : Γ ⊢[PRAAx]
      inst2 (colB (gaWCellB f g w)) (rem (x * y) q) (pairT y (pairT x (pairT q (pairT u (pairT v t))))) ≐
        (inst2 f x u * inst2 g y v) * inst2 w (rem (x * y) q) t :=
    (gev_cell_col f g w (rem (x * y) q) y x q u v t).eqTrans
      ((congrMul (eqb_of_eq (.eqRefl _)) (.eqRefl _)).eqTrans (one_mul _))
  have h4 : Γ ⊢[PRAAx] inst2 (rowB (gaWPairB f g w)) y (pairT x (pairT q (pairT u (pairT v t)))) ≐
      (inst2 f x u * inst2 g y v) * inst2 w (rem (x * y) q) t :=
    (ga_row_at (gaWPairB f g w) x y (pairT q (pairT u (pairT v t)))).eqTrans (gev_wpair_at f g w x y q u v t)
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4.eqSymm))

/-- The column `x` of the weighted mass: `Σ_{c<q} Σ_{y<q} wcell = Σ_{y<q} f(x) g(y) w(x y mod q)`. -/
theorem gev_wcolumn (f g w : PTm 2) {x q u v t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (pB (gaWRowB f g w)) x (pairT q (pairT q (pairT u (pairT v t)))) ≐
      inst2 (oB (gaWPairB f g w)) x (pairT q (pairT q (pairT u (pairT v t)))) := by
  have h1 : Γ ⊢[PRAAx] inst2 (pB (gaWRowB f g w)) x (pairT q (pairT q (pairT u (pairT v t)))) ≐
      ap2 (sumF (colB (gaWRowB f g w))) q (pairT x (pairT q (pairT u (pairT v t)))) :=
    ga_colSum_at (gaWRowB f g w) x q (pairT q (pairT u (pairT v t)))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (gaWRowB f g w))) q (pairT x (pairT q (pairT u (pairT v t)))) ≐
      ap2 (sumF (oB (gaWCellB f g w))) q (pairT q (pairT x (pairT q (pairT u (pairT v t))))) := by
    refine sum_congr_bounded (colB (gaWRowB f g w)) (oB (gaWCellB f g w))
      (pairT x (pairT q (pairT u (pairT v t)))) (pairT q (pairT x (pairT q (pairT u (pairT v t))))) q
      (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gev_wrow_col f g w (var 0) (Syn.shift x) (Syn.shift q) (Syn.shift u) (Syn.shift v) (Syn.shift t)
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (oB (gaWCellB f g w))) q (pairT q (pairT x (pairT q (pairT u (pairT v t))))) ≐
      ap2 (sumF (pB (gaWCellB f g w))) q (pairT q (pairT x (pairT q (pairT u (pairT v t))))) :=
    fubini (gaWCellB f g w) q q (pairT x (pairT q (pairT u (pairT v t))))
  have h4 : Γ ⊢[PRAAx] ap2 (sumF (pB (gaWCellB f g w))) q (pairT q (pairT x (pairT q (pairT u (pairT v t))))) ≐
      ap2 (sumF (rowB (gaWPairB f g w))) q (pairT x (pairT q (pairT u (pairT v t)))) := by
    refine sum_congr_bounded (pB (gaWCellB f g w)) (rowB (gaWPairB f g w))
      (pairT q (pairT x (pairT q (pairT u (pairT v t))))) (pairT x (pairT q (pairT u (pairT v t)))) q
      (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gev_wdelta f g w (Order.shift_one_le hq).wk
  have h5 : Γ ⊢[PRAAx] ap2 (sumF (rowB (gaWPairB f g w))) q (pairT x (pairT q (pairT u (pairT v t)))) ≐
      inst2 (oB (gaWPairB f g w)) x (pairT q (pairT q (pairT u (pairT v t)))) :=
    (oB_at (gaWPairB f g w) x q (pairT q (pairT u (pairT v t)))).eqSymm
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans h5)))

/-- Target 1: `Σ_{c<q} (f ∗ g)(c) · w(c, t) = Σ_{x<q} Σ_{y<q} f(x, u) g(y, v) w(x y mod q, t)` for `q ≥ 1`. -/
theorem ga_weighted_mass (f g w : PTm 2) {q u v t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB (gaMulB f g) w)) q (pairT (gaPar q u v) t) ≐
      ap2 (sumF (oB (gaWPairB f g w))) q (pairT q (pairT q (pairT u (pairT v t)))) := by
  have h1 : Γ ⊢[PRAAx] ap2 (sumF (gaEvB (gaMulB f g) w)) q (pairT (pairT q (pairT q (pairT u v))) t) ≐
      ap2 (sumF (oB (gaWRowB f g w))) q (pairT q (pairT q (pairT u (pairT v t)))) := by
    refine sum_congr_bounded (gaEvB (gaMulB f g) w) (oB (gaWRowB f g w))
      (pairT (pairT q (pairT q (pairT u v))) t) (pairT q (pairT q (pairT u (pairT v t)))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gev_wcoef f g w (var 0) (Syn.shift q) (Syn.shift u) (Syn.shift v) (Syn.shift t)
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (oB (gaWRowB f g w))) q (pairT q (pairT q (pairT u (pairT v t)))) ≐
      ap2 (sumF (pB (gaWRowB f g w))) q (pairT q (pairT q (pairT u (pairT v t)))) :=
    fubini (gaWRowB f g w) q q (pairT q (pairT u (pairT v t)))
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (pB (gaWRowB f g w))) q (pairT q (pairT q (pairT u (pairT v t)))) ≐
      ap2 (sumF (oB (gaWPairB f g w))) q (pairT q (pairT q (pairT u (pairT v t)))) := by
    refine sum_congr_bounded (pB (gaWRowB f g w)) (oB (gaWPairB f g w)) (pairT q (pairT q (pairT u (pairT v t))))
      (pairT q (pairT q (pairT u (pairT v t)))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gev_wcolumn f g w (Order.shift_one_le hq).wk
  exact h1.eqTrans (h2.eqTrans h3)

/-! ## Target 1, specialized: a multiplicative weight factors the double sum -/

/-- `Syn.shift (var 0) = var 1`. -/
theorem gev_sh_var0 : (Syn.shift (var 0 : PTm (k + 1)) : PTm (k + 1 + 1)) = var 1 := by
  first
  | rfl
  | (simp only [Syn.shift_var, Fin.succ_zero_eq_one]; done)
  | (simp [Syn.shift]; done)

/-- The separation hypothesis `w(x y mod q) = a(x) b(y) + a'(x) b'(y)` (`x, y < q`), read with `x` the
variable of the outer binder. -/
theorem gev_row_hyp (w a b a' b' : PTm 2) {q t : PTm k}
    (hW : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 w (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 a (var 1) (Syn.shift (Syn.shift t)) * inst2 b (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a' (var 1) (Syn.shift (Syn.shift t)) * inst2 b' (var 0) (Syn.shift (Syn.shift t))))))) :
    (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 w (rem (Syn.shift (var 0) * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
        inst2 a (Syn.shift (var 0)) (Syn.shift (Syn.shift t)) * inst2 b (var 0) (Syn.shift (Syn.shift t)) +
        inst2 a' (Syn.shift (var 0)) (Syn.shift (Syn.shift t)) * inst2 b' (var 0) (Syn.shift (Syn.shift t)))) := by
  refine .allI (.impI ?_)
  have hψ : (lt (var 0) (Syn.shift (Syn.shift q)) :: (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift).map Fm.shift)
      ⊢[PRAAx] (lt (var 1) (Syn.shift (Syn.shift q)) ⟶ (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 w (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 a (var 1) (Syn.shift (Syn.shift t)) * inst2 b (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a' (var 1) (Syn.shift (Syn.shift t)) * inst2 b' (var 0) (Syn.shift (Syn.shift t))))) :=
    hW.allOpen.wk.allOpen.wk
  have h0 : (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift q) := Prf.hyp0
  have h1 : (lt (var 0) (Syn.shift (Syn.shift q)) :: (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift).map Fm.shift)
      ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift (Syn.shift q)) := (Order.shift_lt h0).wk
  have hx : (lt (var 0) (Syn.shift (Syn.shift q)) :: (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift).map Fm.shift)
      ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift q)) := by
    rw [← gev_sh_var0]
    exact h1
  have hy : (lt (var 0) (Syn.shift (Syn.shift q)) :: (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift).map Fm.shift)
      ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift q)) := Prf.hyp0
  have hc := Prf.impE (Prf.impE hψ hx) hy
  rw [gev_sh_var0]
  exact hc

/-- A cell of the collapsed row splits under the separation hypothesis. -/
theorem gev_pt_sep (f g w a b a' b' : PTm 2) {x y q u v t : PTm k}
    (hw : Γ ⊢[PRAAx] inst2 w (rem (x * y) q) t ≐ inst2 a x t * inst2 b y t + inst2 a' x t * inst2 b' y t) :
    Γ ⊢[PRAAx] inst2 (rowB (gaWPairB f g w)) y (pairT x (pairT q (pairT u (pairT v t)))) ≐
      (inst2 f x u * inst2 a x t) * inst2 (gaEvB g b) y (pairT v t) +
        (inst2 f x u * inst2 a' x t) * inst2 (gaEvB g b') y (pairT v t) := by
  have h1 : Γ ⊢[PRAAx] inst2 (rowB (gaWPairB f g w)) y (pairT x (pairT q (pairT u (pairT v t)))) ≐
      (inst2 f x u * inst2 g y v) * (inst2 a x t * inst2 b y t + inst2 a' x t * inst2 b' y t) :=
    (ga_row_at (gaWPairB f g w) x y (pairT q (pairT u (pairT v t)))).eqTrans
      ((gev_wpair_at f g w x y q u v t).eqTrans (congrMul (.eqRefl _) hw))
  have h2 := gev_ring_sep (Γ := Γ) (inst2 f x u) (inst2 g y v) (inst2 a x t) (inst2 b y t) (inst2 a' x t)
    (inst2 b' y t)
  exact h1.eqTrans (h2.eqTrans (congrAdd (congrMul (.eqRefl _) (gev_ev_at g b y v t).eqSymm)
    (congrMul (.eqRefl _) (gev_ev_at g b' y v t).eqSymm)))

/-- The row `x` of the collapsed double sum: `Σ_{y<q} f(x) g(y) w(x y) = f(x) a(x) Σ g b + f(x) a'(x) Σ g b'`. -/
theorem gev_col_sep (f g w a b a' b' : PTm 2) {x q u v t : PTm k}
    (hX : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 w (rem (Syn.shift x * var 0) (Syn.shift q)) (Syn.shift t) ≐
        inst2 a (Syn.shift x) (Syn.shift t) * inst2 b (var 0) (Syn.shift t) +
        inst2 a' (Syn.shift x) (Syn.shift t) * inst2 b' (var 0) (Syn.shift t)))) :
    Γ ⊢[PRAAx] inst2 (oB (gaWPairB f g w)) x (pairT q (pairT q (pairT u (pairT v t)))) ≐
      ap2 (sumF (gaEvB g b)) q (pairT v t) * inst2 (gaEvB f a) x (pairT u t) +
        ap2 (sumF (gaEvB g b')) q (pairT v t) * inst2 (gaEvB f a') x (pairT u t) := by
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (rowB (gaWPairB f g w)) (var 0) (Syn.shift (pairT x (pairT q (pairT u (pairT v t))))) ≐
        Syn.shift (inst2 f x u * inst2 a x t) * inst2 (gaEvB g b) (var 0) (Syn.shift (pairT v t)) +
        Syn.shift (inst2 f x u * inst2 a' x t) * inst2 (gaEvB g b') (var 0) (Syn.shift (pairT v t)))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, ga_sh_mul, ga_sh_inst2]
    exact gev_pt_sep f g w a b a' b' (Prf.impE hX.allOpen.wk Prf.hyp0)
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (rowB (gaWPairB f g w))) q (pairT x (pairT q (pairT u (pairT v t)))) ≐
      (inst2 f x u * inst2 a x t) * ap2 (sumF (gaEvB g b)) q (pairT v t) +
        (inst2 f x u * inst2 a' x t) * ap2 (sumF (gaEvB g b')) q (pairT v t) :=
    gev_sum_scale2 (rowB (gaWPairB f g w)) (gaEvB g b) (gaEvB g b') (N := q)
      (z := pairT x (pairT q (pairT u (pairT v t)))) (K1 := inst2 f x u * inst2 a x t) (x1 := pairT v t)
      (K2 := inst2 f x u * inst2 a' x t) (x2 := pairT v t) hp
  have h3 : Γ ⊢[PRAAx] (inst2 f x u * inst2 a x t) * ap2 (sumF (gaEvB g b)) q (pairT v t) +
        (inst2 f x u * inst2 a' x t) * ap2 (sumF (gaEvB g b')) q (pairT v t) ≐
      ap2 (sumF (gaEvB g b)) q (pairT v t) * inst2 (gaEvB f a) x (pairT u t) +
        ap2 (sumF (gaEvB g b')) q (pairT v t) * inst2 (gaEvB f a') x (pairT u t) :=
    congrAdd ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (gev_ev_at f a x u t).eqSymm))
      ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (gev_ev_at f a' x u t).eqSymm))
  exact (oB_at (gaWPairB f g w) x q (pairT q (pairT u (pairT v t)))).eqTrans (h2.eqTrans h3)

/-- Target 1 under a separable weight: if `w(x y mod q) = a(x) b(y) + a'(x) b'(y)` for `x, y < q`, then
`Σ_c (f ∗ g)(c) w(c) = (Σ f a)(Σ g b) + (Σ f a')(Σ g b')`. With `hmP` (`w = a = b = χ⁺`, `a' = b' = χ⁻`)
and `hmM` (`w = χ⁻`, `a = χ⁺`, `b = χ⁻`, `a' = χ⁻`, `b' = χ⁺`) this is the evaluation of an unsigned
product at the two parts of a real character. -/
theorem ga_eval_sep (f g w a b a' b' : PTm 2) {q u v t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hW : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 w (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 a (var 1) (Syn.shift (Syn.shift t)) * inst2 b (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a' (var 1) (Syn.shift (Syn.shift t)) * inst2 b' (var 0) (Syn.shift (Syn.shift t))))))) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB (gaMulB f g) w)) q (pairT (gaPar q u v) t) ≐
      ap2 (sumF (gaEvB f a)) q (pairT u t) * ap2 (sumF (gaEvB g b)) q (pairT v t) +
        ap2 (sumF (gaEvB f a')) q (pairT u t) * ap2 (sumF (gaEvB g b')) q (pairT v t) := by
  refine (ga_weighted_mass f g w (u := u) (v := v) (t := t) hq).eqTrans ?_
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (oB (gaWPairB f g w)) (var 0) (Syn.shift (pairT q (pairT q (pairT u (pairT v t))))) ≐
        Syn.shift (ap2 (sumF (gaEvB g b)) q (pairT v t)) * inst2 (gaEvB f a) (var 0) (Syn.shift (pairT u t)) +
        Syn.shift (ap2 (sumF (gaEvB g b')) q (pairT v t)) * inst2 (gaEvB f a') (var 0) (Syn.shift (pairT u t)))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, ga_sh_ap2]
    exact gev_col_sep f g w a b a' b' (gev_row_hyp w a b a' b' hW)
  have hs : Γ ⊢[PRAAx] ap2 (sumF (oB (gaWPairB f g w))) q (pairT q (pairT q (pairT u (pairT v t)))) ≐
      ap2 (sumF (gaEvB g b)) q (pairT v t) * ap2 (sumF (gaEvB f a)) q (pairT u t) +
        ap2 (sumF (gaEvB g b')) q (pairT v t) * ap2 (sumF (gaEvB f a')) q (pairT u t) :=
    gev_sum_scale2 (oB (gaWPairB f g w)) (gaEvB f a) (gaEvB f a') (N := q)
      (z := pairT q (pairT q (pairT u (pairT v t)))) (K1 := ap2 (sumF (gaEvB g b)) q (pairT v t))
      (x1 := pairT u t) (K2 := ap2 (sumF (gaEvB g b')) q (pairT v t)) (x2 := pairT u t) hp
  exact hs.eqTrans (congrAdd (mul_comm _ _) (mul_comm _ _))

/-! ## Target 3: the unit -/

/-- `Σ_{c<q} e(c) w(c, t) = w(1 mod q, t)` for `q ≥ 1`. -/
theorem gev_unit_mass (w : PTm 2) {q t V : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hw : Γ ⊢[PRAAx] inst2 w (rem (succ zero) q) t ≐ V) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaIdB w)) q (pairT q t) ≐ V := by
  have hr : Γ ⊢[PRAAx] lt (rem (succ zero) q) q := rem_lt (succ zero) q hq
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (Syn.shift (rem (succ zero) q) ≐ var 0) ⟶
      (inst2 (gaEvB gaIdB w) (var 0) (Syn.shift (pairT q t)) ≐ zero))) := by
    simp only [shift_pairT, ga_sh_rem, ga_sh_one]
    refine .allI (.impI (.impI ?_))
    have hne : (neg (rem (succ zero) (Syn.shift q) ≐ var 0) :: lt (var 0) (Syn.shift q) :: Γ.map Fm.shift)
        ⊢[PRAAx] neg (rem (succ zero) (Syn.shift q) ≐ var 0) := Prf.hyp0
    exact (gev_id_ev w (var 0) (Syn.shift q) (Syn.shift t)).eqTrans
      (mul_eq_zero_of_left (eqb_of_ne (Order.ne_symm hne)))
  have hc : Γ ⊢[PRAAx] inst2 (gaEvB gaIdB w) (rem (succ zero) q) (pairT q t) ≐ V :=
    (gev_id_ev w (rem (succ zero) q) q t).eqTrans
      ((congrMul (eqb_of_eq (.eqRefl _)) hw).eqTrans (one_mul _))
  exact (ga_sum_single (gaEvB gaIdB w) hr hz).eqTrans hc

/-- `Σ_{c<q} 0 · w(c, t) = 0`. -/
theorem gev_zero_mass (w : PTm 2) (q u t : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB (zero : PTm 2) w)) q (pairT u t) ≐ zero := by
  refine sum_zero_of_all (gaEvB (zero : PTm 2) w) (pairT u t) (.allI ?_) q
  rw [shift_pairT]
  exact gev_ev_zero w (var 0) (Syn.shift u) (Syn.shift t)

/-- Target 3, positive part: `evP(e, 0) = Σ_c e(c) χ⁺(c) = χ⁺(1 mod q) = 1`. -/
theorem ga_eval_unit_pos (χp χm : PTm 2) {q t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t ≐ succ zero) :
    Γ ⊢[PRAAx] evP gaIdB (zero : PTm 2) χp χm q q t ≐ succ zero :=
  (sum_add (gaEvB gaIdB χp) (gaEvB (zero : PTm 2) χm) q (pairT q t)).eqTrans
    ((congrAdd (gev_unit_mass χp hq h1P) (gev_zero_mass χm q q t)).eqTrans (add_zero _))

/-- Target 3, negative part: `evM(e, 0) = χ⁻(1 mod q) = 0`. -/
theorem ga_eval_unit_neg (χp χm : PTm 2) {q t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q) t ≐ zero) :
    Γ ⊢[PRAAx] evM gaIdB (zero : PTm 2) χp χm q q t ≐ zero :=
  (sum_add (gaEvB gaIdB χm) (gaEvB (zero : PTm 2) χp) q (pairT q t)).eqTrans
    ((congrAdd (gev_unit_mass χm hq h1M) (gev_zero_mass χp q q t)).eqTrans (add_zero _))

/-! ## Target 5: the difference `e − X` -/

/-- One term of an evaluation of `e − X`: `(e + X⁻) P + X⁺ Q = e P + (X⁺ Q + X⁻ P)`. -/
theorem gev_sub_term (xp xm P Q : PTm 2) (c q w t : PTm k) :
    Γ ⊢[PRAAx] inst2 (addBody (gaEvB (gaSubPB xm) P) (gaEvB (gaSubNB xp) Q)) c (pairT (pairT q w) t) ≐
      inst2 (gaEvB gaIdB P) c (pairT q t) + inst2 (addBody (gaEvB xp Q) (gaEvB xm P)) c (pairT w t) := by
  rw [inst2_addBody, inst2_addBody]
  have hL : Γ ⊢[PRAAx] inst2 (gaEvB (gaSubPB xm) P) c (pairT (pairT q w) t) +
        inst2 (gaEvB (gaSubNB xp) Q) c (pairT (pairT q w) t) ≐
      (inst2 gaIdB c q + inst2 xm c w) * inst2 P c t + inst2 xp c w * inst2 Q c t :=
    congrAdd ((gev_ev_at (gaSubPB xm) P c (pairT q w) t).eqTrans (congrMul (ga_sub_pos_at xm c q w) (.eqRefl _)))
      ((gev_ev_at (gaSubNB xp) Q c (pairT q w) t).eqTrans (congrMul (ga_sub_neg_at xp c q w) (.eqRefl _)))
  have hR : Γ ⊢[PRAAx] inst2 (gaEvB gaIdB P) c (pairT q t) +
        (inst2 (gaEvB xp Q) c (pairT w t) + inst2 (gaEvB xm P) c (pairT w t)) ≐
      inst2 gaIdB c q * inst2 P c t + (inst2 xp c w * inst2 Q c t + inst2 xm c w * inst2 P c t) :=
    congrAdd (gev_ev_at gaIdB P c q t) (congrAdd (gev_ev_at xp Q c w t) (gev_ev_at xm P c w t))
  exact hL.eqTrans ((gev_ring_sub (inst2 gaIdB c q) (inst2 xm c w) (inst2 P c t) (inst2 xp c w)
    (inst2 Q c t)).eqTrans hR.eqSymm)

/-- Target 5, positive part: `evP(e − X) = 1 + evM X`, for `X = (X⁺, X⁻)` with parameter `w`. -/
theorem ga_eval_sub_pos (xp xm χp χm : PTm 2) {q w t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t ≐ succ zero) :
    Γ ⊢[PRAAx] evP (gaSubPB xm) (gaSubNB xp) χp χm q (pairT q w) t ≐ succ zero + evM xp xm χp χm q w t := by
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (gaEvPB (gaSubPB xm) (gaSubNB xp) χp χm) (var 0) (Syn.shift (pairT (pairT q w) t)) ≐
        inst2 (gaEvB gaIdB χp) (var 0) (Syn.shift (pairT q t)) +
          inst2 (gaEvMB xp xm χp χm) (var 0) (Syn.shift (pairT w t)))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT]
    exact gev_sub_term xp xm χp χm (var 0) (Syn.shift q) (Syn.shift w) (Syn.shift t)
  exact (FactorialLambda.sum_add2 (gaEvB gaIdB χp) (gaEvMB xp xm χp χm) (gaEvPB (gaSubPB xm) (gaSubNB xp) χp χm)
    hp).eqTrans (congrAdd (gev_unit_mass χp hq h1P) (.eqRefl _))

/-- Target 5, negative part: `evM(e − X) = evP X`. -/
theorem ga_eval_sub_neg (xp xm χp χm : PTm 2) {q w t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q) t ≐ zero) :
    Γ ⊢[PRAAx] evM (gaSubPB xm) (gaSubNB xp) χp χm q (pairT q w) t ≐ evP xp xm χp χm q w t := by
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (gaEvMB (gaSubPB xm) (gaSubNB xp) χp χm) (var 0) (Syn.shift (pairT (pairT q w) t)) ≐
        inst2 (gaEvB gaIdB χm) (var 0) (Syn.shift (pairT q t)) +
          inst2 (gaEvPB xp xm χp χm) (var 0) (Syn.shift (pairT w t)))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT]
    exact gev_sub_term xp xm χm χp (var 0) (Syn.shift q) (Syn.shift w) (Syn.shift t)
  exact (FactorialLambda.sum_add2 (gaEvB gaIdB χm) (gaEvPB xp xm χp χm) (gaEvMB (gaSubPB xm) (gaSubNB xp) χp χm)
    hp).eqTrans ((congrAdd (gev_unit_mass χm hq h1M) (.eqRefl _)).eqTrans (zero_add _))

/-! ## Target 4: the evaluation is bounded by the norm -/

/-- One term: `|(f⁺ χ⁺ + f⁻ χ⁻) − (f⁺ χ⁻ + f⁻ χ⁺)| ≤ |f⁺ − f⁻| |χ⁺ − χ⁻| ≤ |f⁺ − f⁻|`. -/
theorem gev_term_le (fp fm χp χm : PTm 2) {c u t : PTm k}
    (hχ : Γ ⊢[PRAAx] le (inst2 χp c t + inst2 χm c t) (succ zero)) :
    Γ ⊢[PRAAx] le (inst2 (adB (gaEvPB fp fm χp χm) (gaEvMB fp fm χp χm)) c (pairT u t))
      (inst2 (adB fp fm) c u) := by
  rw [inst2_adB, inst2_adB, inst2_gaEvPB, inst2_gaEvMB]
  have hP : Γ ⊢[PRAAx] inst2 (gaEvB fp χp) c (pairT u t) + inst2 (gaEvB fm χm) c (pairT u t) ≐
      inst2 fp c u * inst2 χp c t + inst2 fm c u * inst2 χm c t :=
    congrAdd (gev_ev_at fp χp c u t) (gev_ev_at fm χm c u t)
  have hM : Γ ⊢[PRAAx] inst2 (gaEvB fp χm) c (pairT u t) + inst2 (gaEvB fm χp) c (pairT u t) ≐
      inst2 fp c u * inst2 χm c t + inst2 fm c u * inst2 χp c t :=
    congrAdd (gev_ev_at fp χm c u t) (gev_ev_at fm χp c u t)
  have h1 := absd_mul_le (Γ := Γ) (inst2 fp c u) (inst2 fm c u) (inst2 χp c t) (inst2 χm c t)
  have h2 : Γ ⊢[PRAAx] le (absd (inst2 χp c t) (inst2 χm c t)) (succ zero) :=
    le_trans (Common.add_le_add (Common.monus_le_self (inst2 χp c t) (inst2 χm c t))
      (Common.monus_le_self (inst2 χm c t) (inst2 χp c t))) hχ
  have h3 : Γ ⊢[PRAAx] le (absd (inst2 fp c u) (inst2 fm c u) * absd (inst2 χp c t) (inst2 χm c t))
      (absd (inst2 fp c u) (inst2 fm c u)) :=
    le_congr (.eqRefl _) (Common.mul_one_right _) (mul_le_mul_left (absd (inst2 fp c u) (inst2 fm c u)) h2)
  exact le_congr (ga_absd_congr hP hM).eqSymm (.eqRefl _) (le_trans h1 h3)

/-- Target 4: `|evP F − evM F| ≤ ‖F‖₁` for a real character. -/
theorem ga_eval_le_norm (fp fm χp χm : PTm 2) {q u t : PTm k}
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero))) :
    Γ ⊢[PRAAx] le (absd (evP fp fm χp χm q u t) (evM fp fm χp χm q u t)) (gaNorm fp fm q u) := by
  have h1 := absd_sum (Γ := Γ) (gaEvPB fp fm χp χm) (gaEvMB fp fm χp χm) q (pairT u t)
  have h2 : Γ ⊢[PRAAx] le (ap2 (sumF (adB (gaEvPB fp fm χp χm) (gaEvMB fp fm χp χm))) q (pairT u t))
      (ap2 (sumF (adB fp fm)) q u) := by
    refine sum_le_params (adB (gaEvPB fp fm χp χm) (gaEvMB fp fm χp χm)) (adB fp fm) (pairT u t) u q
      (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gev_term_le fp fm χp χm (Prf.impE hb.allOpen.wk Prf.hyp0)
  exact le_trans h1 h2

/-! ## Target 2: evaluation is multiplicative -/

theorem gev_split_pos (fp fm gp gm w : PTm 2) (c z : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaEvB (gaSPosB fp fm gp gm) w) c z ≐
      inst2 (gaEvB (gaMulB fp gp) w) c z + inst2 (gaEvB (gaMulB fm gm) w) c z := by
  simp only [inst2_gaEvB, inst2_gaSPosB]
  exact add_mul _ _ _

theorem gev_split_neg (fp fm gp gm w : PTm 2) (c z : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaEvB (gaSNegB fp fm gp gm) w) c z ≐
      inst2 (gaEvB (gaMulB fp gm) w) c z + inst2 (gaEvB (gaMulB fm gp) w) c z := by
  simp only [inst2_gaEvB, inst2_gaSNegB]
  exact add_mul _ _ _

theorem gev_sum_pos (fp fm gp gm w : PTm 2) (q z : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB (gaSPosB fp fm gp gm) w)) q z ≐
      ap2 (sumF (gaEvB (gaMulB fp gp) w)) q z + ap2 (sumF (gaEvB (gaMulB fm gm) w)) q z :=
  FactorialLambda.sum_add2 (gaEvB (gaMulB fp gp) w) (gaEvB (gaMulB fm gm) w) (gaEvB (gaSPosB fp fm gp gm) w)
    (.allI (.impI (gev_split_pos fp fm gp gm w (var 0) (Syn.shift z))))

theorem gev_sum_neg (fp fm gp gm w : PTm 2) (q z : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB (gaSNegB fp fm gp gm) w)) q z ≐
      ap2 (sumF (gaEvB (gaMulB fp gm) w)) q z + ap2 (sumF (gaEvB (gaMulB fm gp) w)) q z :=
  FactorialLambda.sum_add2 (gaEvB (gaMulB fp gm) w) (gaEvB (gaMulB fm gp) w) (gaEvB (gaSNegB fp fm gp gm) w)
    (.allI (.impI (gev_split_neg fp fm gp gm w (var 0) (Syn.shift z))))

/-- Target 2, positive part: `evP(F ∗ G) = evP F · evP G + evM F · evM G`. -/
theorem ga_eval_mul_pos (fp fm gp gm χp χm : PTm 2) {q u v t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hmP : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 χp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) +
          inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)))))))
    (hmM : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 χm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) +
          inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t))))))) :
    Γ ⊢[PRAAx] evP (gaSPosB fp fm gp gm) (gaSNegB fp fm gp gm) χp χm q (gaPar q u v) t ≐
      evP fp fm χp χm q u t * evP gp gm χp χm q v t + evM fp fm χp χm q u t * evM gp gm χp χm q v t := by
  have hL : Γ ⊢[PRAAx] evP (gaSPosB fp fm gp gm) (gaSNegB fp fm gp gm) χp χm q (gaPar q u v) t ≐
      (ap2 (sumF (gaEvB (gaMulB fp gp) χp)) q (pairT (gaPar q u v) t) +
          ap2 (sumF (gaEvB (gaMulB fm gm) χp)) q (pairT (gaPar q u v) t)) +
        (ap2 (sumF (gaEvB (gaMulB fp gm) χm)) q (pairT (gaPar q u v) t) +
          ap2 (sumF (gaEvB (gaMulB fm gp) χm)) q (pairT (gaPar q u v) t)) :=
    (sum_add (gaEvB (gaSPosB fp fm gp gm) χp) (gaEvB (gaSNegB fp fm gp gm) χm) q (pairT (gaPar q u v) t)).eqTrans
      (congrAdd (gev_sum_pos fp fm gp gm χp q (pairT (gaPar q u v) t))
        (gev_sum_neg fp fm gp gm χm q (pairT (gaPar q u v) t)))
  have e1 := ga_eval_sep fp gp χp χp χp χm χm (u := u) (v := v) hq hmP
  have e2 := ga_eval_sep fm gm χp χp χp χm χm (u := u) (v := v) hq hmP
  have e3 := ga_eval_sep fp gm χm χp χm χm χp (u := u) (v := v) hq hmM
  have e4 := ga_eval_sep fm gp χm χp χm χm χp (u := u) (v := v) hq hmM
  have hR : Γ ⊢[PRAAx] evP fp fm χp χm q u t * evP gp gm χp χm q v t +
        evM fp fm χp χm q u t * evM gp gm χp χm q v t ≐
      (ap2 (sumF (gaEvB fp χp)) q (pairT u t) + ap2 (sumF (gaEvB fm χm)) q (pairT u t)) *
          (ap2 (sumF (gaEvB gp χp)) q (pairT v t) + ap2 (sumF (gaEvB gm χm)) q (pairT v t)) +
        (ap2 (sumF (gaEvB fp χm)) q (pairT u t) + ap2 (sumF (gaEvB fm χp)) q (pairT u t)) *
          (ap2 (sumF (gaEvB gp χm)) q (pairT v t) + ap2 (sumF (gaEvB gm χp)) q (pairT v t)) :=
    congrAdd
      (congrMul (sum_add (gaEvB fp χp) (gaEvB fm χm) q (pairT u t)) (sum_add (gaEvB gp χp) (gaEvB gm χm) q (pairT v t)))
      (congrMul (sum_add (gaEvB fp χm) (gaEvB fm χp) q (pairT u t)) (sum_add (gaEvB gp χm) (gaEvB gm χp) q (pairT v t)))
  have hr := gev_ring_P (Γ := Γ) (ap2 (sumF (gaEvB fp χp)) q (pairT u t)) (ap2 (sumF (gaEvB fp χm)) q (pairT u t))
    (ap2 (sumF (gaEvB fm χp)) q (pairT u t)) (ap2 (sumF (gaEvB fm χm)) q (pairT u t))
    (ap2 (sumF (gaEvB gp χp)) q (pairT v t)) (ap2 (sumF (gaEvB gp χm)) q (pairT v t))
    (ap2 (sumF (gaEvB gm χp)) q (pairT v t)) (ap2 (sumF (gaEvB gm χm)) q (pairT v t))
  exact hL.eqTrans ((congrAdd (congrAdd e1 e2) (congrAdd e3 e4)).eqTrans (hr.eqTrans hR.eqSymm))

/-- Target 2, negative part: `evM(F ∗ G) = evP F · evM G + evM F · evP G`. -/
theorem ga_eval_mul_neg (fp fm gp gm χp χm : PTm 2) {q u v t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hmP : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 χp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) +
          inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)))))))
    (hmM : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 χm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) +
          inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t))))))) :
    Γ ⊢[PRAAx] evM (gaSPosB fp fm gp gm) (gaSNegB fp fm gp gm) χp χm q (gaPar q u v) t ≐
      evP fp fm χp χm q u t * evM gp gm χp χm q v t + evM fp fm χp χm q u t * evP gp gm χp χm q v t := by
  have hL : Γ ⊢[PRAAx] evM (gaSPosB fp fm gp gm) (gaSNegB fp fm gp gm) χp χm q (gaPar q u v) t ≐
      (ap2 (sumF (gaEvB (gaMulB fp gp) χm)) q (pairT (gaPar q u v) t) +
          ap2 (sumF (gaEvB (gaMulB fm gm) χm)) q (pairT (gaPar q u v) t)) +
        (ap2 (sumF (gaEvB (gaMulB fp gm) χp)) q (pairT (gaPar q u v) t) +
          ap2 (sumF (gaEvB (gaMulB fm gp) χp)) q (pairT (gaPar q u v) t)) :=
    (sum_add (gaEvB (gaSPosB fp fm gp gm) χm) (gaEvB (gaSNegB fp fm gp gm) χp) q (pairT (gaPar q u v) t)).eqTrans
      (congrAdd (gev_sum_pos fp fm gp gm χm q (pairT (gaPar q u v) t))
        (gev_sum_neg fp fm gp gm χp q (pairT (gaPar q u v) t)))
  have e1 := ga_eval_sep fp gp χm χp χm χm χp (u := u) (v := v) hq hmM
  have e2 := ga_eval_sep fm gm χm χp χm χm χp (u := u) (v := v) hq hmM
  have e3 := ga_eval_sep fp gm χp χp χp χm χm (u := u) (v := v) hq hmP
  have e4 := ga_eval_sep fm gp χp χp χp χm χm (u := u) (v := v) hq hmP
  have hR : Γ ⊢[PRAAx] evP fp fm χp χm q u t * evM gp gm χp χm q v t +
        evM fp fm χp χm q u t * evP gp gm χp χm q v t ≐
      (ap2 (sumF (gaEvB fp χp)) q (pairT u t) + ap2 (sumF (gaEvB fm χm)) q (pairT u t)) *
          (ap2 (sumF (gaEvB gp χm)) q (pairT v t) + ap2 (sumF (gaEvB gm χp)) q (pairT v t)) +
        (ap2 (sumF (gaEvB fp χm)) q (pairT u t) + ap2 (sumF (gaEvB fm χp)) q (pairT u t)) *
          (ap2 (sumF (gaEvB gp χp)) q (pairT v t) + ap2 (sumF (gaEvB gm χm)) q (pairT v t)) :=
    congrAdd
      (congrMul (sum_add (gaEvB fp χp) (gaEvB fm χm) q (pairT u t)) (sum_add (gaEvB gp χm) (gaEvB gm χp) q (pairT v t)))
      (congrMul (sum_add (gaEvB fp χm) (gaEvB fm χp) q (pairT u t)) (sum_add (gaEvB gp χp) (gaEvB gm χm) q (pairT v t)))
  have hr := gev_ring_M (Γ := Γ) (ap2 (sumF (gaEvB fp χp)) q (pairT u t)) (ap2 (sumF (gaEvB fp χm)) q (pairT u t))
    (ap2 (sumF (gaEvB fm χp)) q (pairT u t)) (ap2 (sumF (gaEvB fm χm)) q (pairT u t))
    (ap2 (sumF (gaEvB gp χp)) q (pairT v t)) (ap2 (sumF (gaEvB gp χm)) q (pairT v t))
    (ap2 (sumF (gaEvB gm χp)) q (pairT v t)) (ap2 (sumF (gaEvB gm χm)) q (pairT v t))
  exact hL.eqTrans ((congrAdd (congrAdd e1 e2) (congrAdd e3 e4)).eqTrans (hr.eqTrans hR.eqSymm))

/-! ## Target 6: the group certificate inequality -/

/-- `1 ≤ |P − M| + |(1 + M) − P|` for all naturals `P, M`. -/
theorem gev_one_le (P M : PTm k) : Γ ⊢[PRAAx] le (succ zero) (absd P M + absd (succ zero + M) P) := by
  have h₁ := AbsDiff.le_absd_l (Γ := Γ) (succ zero + M) P
  have h₂ := AbsDiff.le_absd_l (Γ := Γ) P M
  ipra_le sl h₁ + sl h₂

/-- Target 6 (`dsk:group-algebra`, real characters): with `X = U ∗ V` the signed product,
`1 ≤ |evP U − evM U| · ‖V‖₁ + ‖e − X‖₁`, the multiplied-out form of
`|Û(χ)| ≥ (1 − ‖e − U ∗ V‖₁) / ‖V‖₁`. -/
theorem ga_certificate (up um vp vm χp χm : PTm 2) {q u v t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hmP : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 χp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) +
          inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)))))))
    (hmM : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 χm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) +
          inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)))))))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t ≐ succ zero)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q) t ≐ zero) :
    Γ ⊢[PRAAx] le (succ zero)
      (absd (evP up um χp χm q u t) (evM up um χp χm q u t) * gaNorm vp vm q v +
        gaNorm (gaSubPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) q (pairT q (gaPar q u v))) := by
  have hPm : Γ ⊢[PRAAx] evP (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm q (gaPar q u v) t ≐
      evP up um χp χm q u t * evP vp vm χp χm q v t + evM up um χp χm q u t * evM vp vm χp χm q v t :=
    ga_eval_mul_pos up um vp vm χp χm hq hmP hmM
  have hMm : Γ ⊢[PRAAx] evM (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm q (gaPar q u v) t ≐
      evP up um χp χm q u t * evM vp vm χp χm q v t + evM up um χp χm q u t * evP vp vm χp χm q v t :=
    ga_eval_mul_neg up um vp vm χp χm hq hmP hmM
  have hsP : Γ ⊢[PRAAx] evP (gaSubPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) χp χm q
        (pairT q (gaPar q u v)) t ≐
      succ zero + evM (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm q (gaPar q u v) t :=
    ga_eval_sub_pos (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm hq h1P
  have hsM : Γ ⊢[PRAAx] evM (gaSubPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) χp χm q
        (pairT q (gaPar q u v)) t ≐
      evP (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm q (gaPar q u v) t :=
    ga_eval_sub_neg (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm hq h1M
  have hnE : Γ ⊢[PRAAx] le
      (absd (evP (gaSubPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) χp χm q (pairT q (gaPar q u v)) t)
        (evM (gaSubPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) χp χm q (pairT q (gaPar q u v)) t))
      (gaNorm (gaSubPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) q (pairT q (gaPar q u v))) :=
    ga_eval_le_norm (gaSubPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) χp χm hb
  have hnV : Γ ⊢[PRAAx] le (absd (evP vp vm χp χm q v t) (evM vp vm χp χm q v t)) (gaNorm vp vm q v) :=
    ga_eval_le_norm vp vm χp χm hb
  have hE : Γ ⊢[PRAAx] le
      (absd (succ zero + evM (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm q (gaPar q u v) t)
        (evP (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm q (gaPar q u v) t))
      (gaNorm (gaSubPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) q (pairT q (gaPar q u v))) :=
    le_congr (ga_absd_congr hsP hsM) (.eqRefl _) hnE
  have hX : Γ ⊢[PRAAx] le
      (absd (evP (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm q (gaPar q u v) t)
        (evM (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm q (gaPar q u v) t))
      (absd (evP up um χp χm q u t) (evM up um χp χm q u t) * absd (evP vp vm χp χm q v t) (evM vp vm χp χm q v t)) :=
    le_congr (ga_absd_congr hPm hMm).eqSymm (.eqRefl _)
      (absd_mul_le (evP up um χp χm q u t) (evM up um χp χm q u t) (evP vp vm χp χm q v t) (evM vp vm χp χm q v t))
  have hUV : Γ ⊢[PRAAx] le
      (absd (evP up um χp χm q u t) (evM up um χp χm q u t) * absd (evP vp vm χp χm q v t) (evM vp vm χp χm q v t))
      (absd (evP up um χp χm q u t) (evM up um χp χm q u t) * gaNorm vp vm q v) :=
    mul_le_mul_left (absd (evP up um χp χm q u t) (evM up um χp χm q u t)) hnV
  have h1 := gev_one_le (Γ := Γ) (evP (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm q (gaPar q u v) t)
    (evM (gaSPosB up um vp vm) (gaSNegB up um vp vm) χp χm q (gaPar q u v) t)
  exact le_trans h1 (Common.add_le_add (le_trans hX hUV) hE)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
