import IPRADerivations.AnalyticNumberTheory.GRH.GroupAlgebra

/-!
# GRH in iPRA, step 54: associativity of the group-algebra product

`GRH/GroupAlgebra` represents an element of the group algebra of `(ℤ/q)^×` by a body `f : PTm 2`
read at residues `c < q` and a parameter `u`, and the product `f ∗ g` by the body `gaMulB f g` read
at the parameter `gaPar q u v`. Being a body again, a product can be multiplied further, and this
module proves (`ga_mul_assoc`), for arbitrary bodies `f, g, h`, terms `u, v, w, c` and `q ≥ 1`:

    ((f ∗ g) ∗ h)(c) = (f ∗ (g ∗ h))(c),

that is `gaMul (gaMulB f g) h q c (gaPar q u v) w = gaMul f (gaMulB g h) q c u (gaPar q v w)`.
The bound `c < q` is not needed.

**The push lemma** (`ga_push`). For a weight body `φ` (parameter `p`),

    Σ_{z<q} φ(z) · (F ∗ G)(z) = Σ_{b<q} Σ_{y<q} φ(b·y mod q) · F(b) · G(y)        (q ≥ 1).

The weight is moved inside the double sum of `(F ∗ G)(z)` (`Foundations/EigenvalueBound.sum_scale`,
twice), the sum over `z` is moved inward past the sums over `b` and `y` (`Core/Fubini.fubini`,
twice), and there it collapses at the residue `z = b·y mod q < q` (`GroupAlgebra.ga_sum_single`).
The bodies are `gaPushCellB` (the cell `φ(z) [b·y ≡ z] F(b) G(y)`), `gaPushRowB` (its sum over `y`)
and `gaPushOutB` (the result cell `φ(b·y mod q) F(b) G(y)`).

**The two sides.**

* `(f ∗ (g ∗ h))(c) = Σ_a Σ_z [a·z ≡ c] f(a) (g ∗ h)(z)`; for each `a` the push with the weight
  `gaAssocLeftB f`, `φ(z) = [a·z ≡ c] f(a)`, gives `Σ_b Σ_y [a·(b·y mod q) ≡ c] f(a) g(b) h(y)`;
* `((f ∗ g) ∗ h)(c) = Σ_x (f ∗ g)(x) · Σ_y [x·y ≡ c] h(y)`, the inner sum being the weight
  `gaAssocWeightB h` (a sum of the body `gaAssocRightB h`); the push gives
  `Σ_a Σ_b (Σ_y [(a·b mod q)·y ≡ c] h(y)) f(a) g(b)` (`ga_assoc_left_expand`).

For each `a` and `b` the inner sums agree termwise (`ga_assoc_cell`): `f(a) g(b)` is moved inside
the sum over `y` by `sum_scale`, and `((a·b mod q)·y) mod q = (a·(b·y mod q)) mod q`
(`ga_assoc_rem`, from `GRH/ModArith`). So the right side is the left side's double sum
(`ga_assoc_right_expand`).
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

/-! ## Ring and remainder facts -/

/-- `e · (d · h) = d · (e · h)`. -/
theorem ga_assoc_swap (e d h : PTm k) : Γ ⊢[PRAAx] e * (d * h) ≐ d * (e * h) :=
  (mul_assoc e d h).eqSymm.eqTrans ((congrMul (mul_comm e d) (.eqRefl h)).eqTrans (mul_assoc d e h))

/-- `(x · a) · (b · d) = (a · b) · (x · d)`. -/
theorem ga_assoc_ring4 (x a b d : PTm k) : Γ ⊢[PRAAx] x * a * (b * d) ≐ a * b * (x * d) :=
  (mul_assoc x a (b * d)).eqTrans ((congrMul (.eqRefl x) (mul_assoc a b d).eqSymm).eqTrans
    ((mul_assoc x (a * b) d).eqSymm.eqTrans ((congrMul (mul_comm x (a * b)) (.eqRefl d)).eqTrans
      (mul_assoc (a * b) x d))))

/-- `((a·b mod q)·y) mod q = (a·(b·y mod q)) mod q` for `q ≥ 1`. -/
theorem ga_assoc_rem (a b y q : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] rem (rem (a * b) q * y) q ≐ rem (a * rem (b * y) q) q := by
  have hM : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_of_one_le hq
  have h1 : Γ ⊢[PRAAx] rem (rem (a * b) q * y) q ≐ rem (a * b * y) q :=
    rem_mul_congr hM (rem_rem' (a * b) hM) (.eqRefl _)
  have h2 : Γ ⊢[PRAAx] rem (a * b * y) q ≐ rem (a * (b * y)) q :=
    congrAp2 remF (mul_assoc a b y) (.eqRefl q)
  have h3 : Γ ⊢[PRAAx] rem (a * (b * y)) q ≐ rem (a * rem (b * y) q) q :=
    rem_mul_congr hM (.eqRefl _) (rem_rem' (b * y) hM).eqSymm
  exact h1.eqTrans (h2.eqTrans h3)

/-! ## The bodies of the push -/

/-- The cell `φ(z, p) · [b·y mod q = z] · F(b, U) · G(y, V)`: variables `0 = z`, `1 = y`,
`2 = ⟨b, ⟨p, ⟨q, ⟨U, V⟩⟩⟩⟩`. -/
def gaPushCellB (φ F G : PTm 2) : PTm 3 :=
  inst2 φ (var 0) (fstT (sndT (var 2))) *
    (eqb (rem (fstT (var 2) * var 1) (fstT (sndT (sndT (var 2))))) (var 0) *
      (inst2 F (fstT (var 2)) (fstT (sndT (sndT (sndT (var 2))))) *
        inst2 G (var 1) (sndT (sndT (sndT (sndT (var 2)))))))

/-- The row `Σ_{y<q} cell(z, y, ⟨b, R⟩)`: variables `0 = z`, `1 = b`, `2 = R = ⟨p, ⟨q, ⟨U, V⟩⟩⟩`. -/
def gaPushRowB (φ F G : PTm 2) : PTm 3 :=
  ap2 (sumF (rowB (gaPushCellB φ F G))) (fstT (sndT (var 2))) (pairT (var 0) (pairT (var 1) (var 2)))

/-- The result cell `φ(b·y mod q, p) · F(b, U) · G(y, V)`: variables `0 = b`, `1 = y`,
`2 = ⟨p, ⟨q, ⟨U, V⟩⟩⟩`. -/
def gaPushOutB (φ F G : PTm 2) : PTm 3 :=
  inst2 φ (rem (var 0 * var 1) (fstT (sndT (var 2)))) (fstT (var 2)) *
    (inst2 F (var 0) (fstT (sndT (sndT (var 2)))) * inst2 G (var 1) (sndT (sndT (sndT (var 2)))))

theorem inst3_gaPushCellB (φ F G : PTm 2) (z y w : PTm k) :
    inst3 (gaPushCellB φ F G) z y w = inst2 φ z (fstT (sndT w)) *
      (eqb (rem (fstT w * y) (fstT (sndT (sndT w)))) z *
        (inst2 F (fstT w) (fstT (sndT (sndT (sndT w)))) * inst2 G y (sndT (sndT (sndT (sndT w)))))) := by
  first
  | (simp only [inst3, gaPushCellB, PTm.subst_mul, subst_eqb, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; done)
  | (simp [inst3, gaPushCellB]; done)

theorem inst3_gaPushRowB (φ F G : PTm 2) (z b w : PTm k) :
    inst3 (gaPushRowB φ F G) z b w =
      ap2 (sumF (rowB (gaPushCellB φ F G))) (fstT (sndT w)) (pairT z (pairT b w)) := by
  first
  | (simp only [inst3, gaPushRowB, subst_ap2, subst_fstT, subst_sndT, subst_pairT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; done)
  | (simp [inst3, gaPushRowB]; done)

theorem inst3_gaPushOutB (φ F G : PTm 2) (b y w : PTm k) :
    inst3 (gaPushOutB φ F G) b y w = inst2 φ (rem (b * y) (fstT (sndT w))) (fstT w) *
      (inst2 F b (fstT (sndT (sndT w))) * inst2 G y (sndT (sndT (sndT w)))) := by
  first
  | (simp only [inst3, gaPushOutB, PTm.subst_mul, rem, subst_ap2, subst_fstT, subst_sndT,
      subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; done)
  | (simp [inst3, gaPushOutB]; done)

theorem ga_push_cell_at (φ F G : PTm 2) (z y b p q U V : PTm k) :
    Γ ⊢[PRAAx] inst3 (gaPushCellB φ F G) z y (pairT b (pairT p (pairT q (pairT U V)))) ≐
      inst2 φ z p * (eqb (rem (b * y) q) z * (inst2 F b U * inst2 G y V)) := by
  rw [inst3_gaPushCellB]
  have s : Γ ⊢[PRAAx] sndT (pairT b (pairT p (pairT q (pairT U V)))) ≐ pairT p (pairT q (pairT U V)) :=
    snd_pair _ _
  have e1 : Γ ⊢[PRAAx] fstT (pairT b (pairT p (pairT q (pairT U V)))) ≐ b := fst_pair _ _
  have e2 : Γ ⊢[PRAAx] fstT (sndT (pairT b (pairT p (pairT q (pairT U V))))) ≐ p :=
    (congrFstT s).eqTrans (ga_quad_1 p q U V)
  have e3 : Γ ⊢[PRAAx] fstT (sndT (sndT (pairT b (pairT p (pairT q (pairT U V)))))) ≐ q :=
    (congrFstT (congrSndT s)).eqTrans (ga_quad_2 p q U V)
  have e4 : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (pairT b (pairT p (pairT q (pairT U V))))))) ≐ U :=
    (congrFstT (congrSndT (congrSndT s))).eqTrans (ga_quad_3 p q U V)
  have e5 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (pairT b (pairT p (pairT q (pairT U V))))))) ≐ V :=
    (congrSndT (congrSndT (congrSndT s))).eqTrans (ga_quad_4 p q U V)
  exact congrMul (congrInst2 φ (.eqRefl z) e2)
    (congrMul (Common.congrEqb (congrAp2 remF (congrMul e1 (.eqRefl y)) e3) (.eqRefl z))
      (congrMul (congrInst2 F e1 e4) (congrInst2 G (.eqRefl y) e5)))

theorem ga_push_rowA_at (φ F G : PTm 2) (z b p q U V : PTm k) :
    Γ ⊢[PRAAx] inst3 (gaPushRowB φ F G) z b (pairT p (pairT q (pairT U V))) ≐
      ap2 (sumF (rowB (gaPushCellB φ F G))) q (pairT z (pairT b (pairT p (pairT q (pairT U V))))) := by
  rw [inst3_gaPushRowB]
  exact congrAp2 (sumF (rowB (gaPushCellB φ F G))) (ga_quad_2 p q U V) (.eqRefl _)

theorem ga_push_out_at (φ F G : PTm 2) (b y p q U V : PTm k) :
    Γ ⊢[PRAAx] inst3 (gaPushOutB φ F G) b y (pairT p (pairT q (pairT U V))) ≐
      inst2 φ (rem (b * y) q) p * (inst2 F b U * inst2 G y V) := by
  rw [inst3_gaPushOutB]
  exact congrMul (congrInst2 φ (congrAp2 remF (.eqRefl _) (ga_quad_2 p q U V)) (ga_quad_1 p q U V))
    (congrMul (congrInst2 F (.eqRefl _) (ga_quad_3 p q U V)) (congrInst2 G (.eqRefl _) (ga_quad_4 p q U V)))

/-! ## The push: rows -/

/-- `φ(z) · cell_{F∗G}(b, y, z)` is the cell of the push. -/
theorem ga_push_cell (φ F G : PTm 2) (z b y p q U V : PTm k) :
    Γ ⊢[PRAAx] inst2 (Foundations.EigenvalueBound.mB (rowB (gaCellB F G))) y
        (pairT (inst2 φ z p) (pairT b (pairT z (pairT q (pairT U V))))) ≐
      inst2 (rowB (gaPushCellB φ F G)) y (pairT z (pairT b (pairT p (pairT q (pairT U V))))) := by
  have hL : Γ ⊢[PRAAx] inst2 (Foundations.EigenvalueBound.mB (rowB (gaCellB F G))) y
        (pairT (inst2 φ z p) (pairT b (pairT z (pairT q (pairT U V))))) ≐
      inst2 φ z p * (eqb (rem (b * y) q) z * (inst2 F b U * inst2 G y V)) :=
    (Foundations.EigenvalueBound.mB_at (rowB (gaCellB F G)) y (inst2 φ z p)
        (pairT b (pairT z (pairT q (pairT U V))))).eqTrans
      (congrMul (.eqRefl _) ((ga_row_at (gaCellB F G) b y (pairT z (pairT q (pairT U V)))).eqTrans
        (ga_cell_at F G b y z q U V)))
  have hR : Γ ⊢[PRAAx] inst2 (rowB (gaPushCellB φ F G)) y (pairT z (pairT b (pairT p (pairT q (pairT U V))))) ≐
      inst2 φ z p * (eqb (rem (b * y) q) z * (inst2 F b U * inst2 G y V)) :=
    (ga_row_at (gaPushCellB φ F G) z y (pairT b (pairT p (pairT q (pairT U V))))).eqTrans
      (ga_push_cell_at φ F G z y b p q U V)
  exact hL.eqTrans hR.eqSymm

/-- `φ(z) · row_{F∗G}(z, b) = A(z, b)`. -/
theorem ga_push_term (φ F G : PTm 2) (z b p q U V : PTm k) :
    Γ ⊢[PRAAx] inst2 (Foundations.EigenvalueBound.mB (rowB (gaRowB F G))) b
        (pairT (inst2 φ z p) (pairT z (pairT q (pairT U V)))) ≐
      inst2 (rowB (gaPushRowB φ F G)) b (pairT z (pairT p (pairT q (pairT U V)))) := by
  have h1 : Γ ⊢[PRAAx] inst2 (Foundations.EigenvalueBound.mB (rowB (gaRowB F G))) b
        (pairT (inst2 φ z p) (pairT z (pairT q (pairT U V)))) ≐
      inst2 φ z p * ap2 (sumF (rowB (gaCellB F G))) q (pairT b (pairT z (pairT q (pairT U V)))) :=
    (Foundations.EigenvalueBound.mB_at (rowB (gaRowB F G)) b (inst2 φ z p) (pairT z (pairT q (pairT U V)))).eqTrans
      (congrMul (.eqRefl _) (ga_term_at F G b z q U V))
  have h2 : Γ ⊢[PRAAx] inst2 φ z p * ap2 (sumF (rowB (gaCellB F G))) q (pairT b (pairT z (pairT q (pairT U V)))) ≐
      ap2 (sumF (Foundations.EigenvalueBound.mB (rowB (gaCellB F G)))) q
        (pairT (inst2 φ z p) (pairT b (pairT z (pairT q (pairT U V))))) :=
    (Foundations.EigenvalueBound.sum_scale (rowB (gaCellB F G)) q (inst2 φ z p)
      (pairT b (pairT z (pairT q (pairT U V))))).eqSymm
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (Foundations.EigenvalueBound.mB (rowB (gaCellB F G)))) q
        (pairT (inst2 φ z p) (pairT b (pairT z (pairT q (pairT U V))))) ≐
      ap2 (sumF (rowB (gaPushCellB φ F G))) q (pairT z (pairT b (pairT p (pairT q (pairT U V))))) := by
    refine sum_congr_bounded (Foundations.EigenvalueBound.mB (rowB (gaCellB F G))) (rowB (gaPushCellB φ F G))
      (pairT (inst2 φ z p) (pairT b (pairT z (pairT q (pairT U V)))))
      (pairT z (pairT b (pairT p (pairT q (pairT U V))))) q (.allI (.impI ?_))
    simp only [shift_pairT, ga_sh_inst2]
    exact ga_push_cell φ F G (Syn.shift z) (Syn.shift b) (var 0) (Syn.shift p) (Syn.shift q) (Syn.shift U)
      (Syn.shift V)
  have h4 : Γ ⊢[PRAAx] inst2 (rowB (gaPushRowB φ F G)) b (pairT z (pairT p (pairT q (pairT U V)))) ≐
      ap2 (sumF (rowB (gaPushCellB φ F G))) q (pairT z (pairT b (pairT p (pairT q (pairT U V))))) :=
    (ga_row_at (gaPushRowB φ F G) z b (pairT p (pairT q (pairT U V)))).eqTrans (ga_push_rowA_at φ F G z b p q U V)
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4.eqSymm))

/-- `φ(z) · (F ∗ G)(z)` is the row `z` of the double sum of `A = gaPushRowB`. -/
theorem ga_push_row (φ F G : PTm 2) (z p q U V : PTm k) :
    Γ ⊢[PRAAx] inst2 φ z p * inst2 (gaMulB F G) z (pairT q (pairT q (pairT U V))) ≐
      inst2 (oB (gaPushRowB φ F G)) z (pairT q (pairT p (pairT q (pairT U V)))) := by
  have h1 : Γ ⊢[PRAAx] inst2 φ z p * inst2 (gaMulB F G) z (pairT q (pairT q (pairT U V))) ≐
      inst2 φ z p * ap2 (sumF (rowB (gaRowB F G))) q (pairT z (pairT q (pairT U V))) :=
    congrMul (.eqRefl _) (ga_mul_at F G q z U V)
  have h2 : Γ ⊢[PRAAx] inst2 φ z p * ap2 (sumF (rowB (gaRowB F G))) q (pairT z (pairT q (pairT U V))) ≐
      ap2 (sumF (Foundations.EigenvalueBound.mB (rowB (gaRowB F G)))) q
        (pairT (inst2 φ z p) (pairT z (pairT q (pairT U V)))) :=
    (Foundations.EigenvalueBound.sum_scale (rowB (gaRowB F G)) q (inst2 φ z p)
      (pairT z (pairT q (pairT U V)))).eqSymm
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (Foundations.EigenvalueBound.mB (rowB (gaRowB F G)))) q
        (pairT (inst2 φ z p) (pairT z (pairT q (pairT U V)))) ≐
      ap2 (sumF (rowB (gaPushRowB φ F G))) q (pairT z (pairT p (pairT q (pairT U V)))) := by
    refine sum_congr_bounded (Foundations.EigenvalueBound.mB (rowB (gaRowB F G))) (rowB (gaPushRowB φ F G))
      (pairT (inst2 φ z p) (pairT z (pairT q (pairT U V)))) (pairT z (pairT p (pairT q (pairT U V)))) q
      (.allI (.impI ?_))
    simp only [shift_pairT, ga_sh_inst2]
    exact ga_push_term φ F G (Syn.shift z) (var 0) (Syn.shift p) (Syn.shift q) (Syn.shift U) (Syn.shift V)
  have h4 : Γ ⊢[PRAAx] inst2 (oB (gaPushRowB φ F G)) z (pairT q (pairT p (pairT q (pairT U V)))) ≐
      ap2 (sumF (rowB (gaPushRowB φ F G))) q (pairT z (pairT p (pairT q (pairT U V)))) :=
    oB_at (gaPushRowB φ F G) z q (pairT p (pairT q (pairT U V)))
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4.eqSymm))

/-! ## The push: columns -/

/-- The column `b` of `A`, as the double sum of the cell at `b`. -/
theorem ga_push_colA (φ F G : PTm 2) (z b p q U V : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB (gaPushRowB φ F G)) z (pairT b (pairT p (pairT q (pairT U V)))) ≐
      inst2 (oB (gaPushCellB φ F G)) z (pairT q (pairT b (pairT p (pairT q (pairT U V))))) := by
  have h1 : Γ ⊢[PRAAx] inst2 (colB (gaPushRowB φ F G)) z (pairT b (pairT p (pairT q (pairT U V)))) ≐
      ap2 (sumF (rowB (gaPushCellB φ F G))) q (pairT z (pairT b (pairT p (pairT q (pairT U V))))) :=
    (ga_col_at (gaPushRowB φ F G) z b (pairT p (pairT q (pairT U V)))).eqTrans (ga_push_rowA_at φ F G z b p q U V)
  have h2 : Γ ⊢[PRAAx] inst2 (oB (gaPushCellB φ F G)) z (pairT q (pairT b (pairT p (pairT q (pairT U V))))) ≐
      ap2 (sumF (rowB (gaPushCellB φ F G))) q (pairT z (pairT b (pairT p (pairT q (pairT U V))))) :=
    oB_at (gaPushCellB φ F G) z q (pairT b (pairT p (pairT q (pairT U V))))
  exact h1.eqTrans h2.eqSymm

/-- Off `z = b·y mod q` the cells of the push vanish. -/
theorem ga_push_off (φ F G : PTm 2) (z y b p q U V : PTm k) (hne : Γ ⊢[PRAAx] neg (rem (b * y) q ≐ z)) :
    Γ ⊢[PRAAx] inst2 (colB (gaPushCellB φ F G)) z (pairT y (pairT b (pairT p (pairT q (pairT U V))))) ≐ zero :=
  (ga_col_at (gaPushCellB φ F G) z y (pairT b (pairT p (pairT q (pairT U V))))).eqTrans
    ((ga_push_cell_at φ F G z y b p q U V).eqTrans (mul_eq_zero_of_right (mul_eq_zero_of_left (eqb_of_ne hne))))

/-- `Σ_{z<q} φ(z) [b·y ≡ z] F(b) G(y) = φ(b·y mod q) F(b) G(y)` for `q ≥ 1`. -/
theorem ga_push_delta (φ F G : PTm 2) (y b p q U V : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (pB (gaPushCellB φ F G)) y (pairT q (pairT b (pairT p (pairT q (pairT U V))))) ≐
      inst2 (rowB (gaPushOutB φ F G)) y (pairT b (pairT p (pairT q (pairT U V)))) := by
  have hc : Γ ⊢[PRAAx] lt (rem (b * y) q) q := rem_lt (b * y) q hq
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (Syn.shift (rem (b * y) q) ≐ var 0) ⟶
      (inst2 (colB (gaPushCellB φ F G)) (var 0)
        (Syn.shift (pairT y (pairT b (pairT p (pairT q (pairT U V)))))) ≐ zero))) := by
    simp only [shift_pairT, ga_sh_rem, ga_sh_mul]
    exact .allI (.impI (.impI (ga_push_off φ F G (var 0) (Syn.shift y) (Syn.shift b) (Syn.shift p) (Syn.shift q)
      (Syn.shift U) (Syn.shift V) Prf.hyp0)))
  have h1 : Γ ⊢[PRAAx] inst2 (pB (gaPushCellB φ F G)) y (pairT q (pairT b (pairT p (pairT q (pairT U V))))) ≐
      ap2 (sumF (colB (gaPushCellB φ F G))) q (pairT y (pairT b (pairT p (pairT q (pairT U V))))) :=
    ga_colSum_at (gaPushCellB φ F G) y q (pairT b (pairT p (pairT q (pairT U V))))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (gaPushCellB φ F G))) q
        (pairT y (pairT b (pairT p (pairT q (pairT U V))))) ≐
      inst2 (colB (gaPushCellB φ F G)) (rem (b * y) q) (pairT y (pairT b (pairT p (pairT q (pairT U V))))) :=
    ga_sum_single (colB (gaPushCellB φ F G)) hc hz
  have h3 : Γ ⊢[PRAAx] inst2 (colB (gaPushCellB φ F G)) (rem (b * y) q)
        (pairT y (pairT b (pairT p (pairT q (pairT U V))))) ≐
      inst2 φ (rem (b * y) q) p * (inst2 F b U * inst2 G y V) := by
    have e : Γ ⊢[PRAAx] eqb (rem (b * y) q) (rem (b * y) q) * (inst2 F b U * inst2 G y V) ≐
        inst2 F b U * inst2 G y V :=
      (congrMul (eqb_of_eq (.eqRefl (rem (b * y) q))) (.eqRefl _)).eqTrans (one_mul _)
    exact (ga_col_at (gaPushCellB φ F G) (rem (b * y) q) y (pairT b (pairT p (pairT q (pairT U V))))).eqTrans
      ((ga_push_cell_at φ F G (rem (b * y) q) y b p q U V).eqTrans (congrMul (.eqRefl _) e))
  have h4 : Γ ⊢[PRAAx] inst2 (rowB (gaPushOutB φ F G)) y (pairT b (pairT p (pairT q (pairT U V)))) ≐
      inst2 φ (rem (b * y) q) p * (inst2 F b U * inst2 G y V) :=
    (ga_row_at (gaPushOutB φ F G) b y (pairT p (pairT q (pairT U V)))).eqTrans (ga_push_out_at φ F G b y p q U V)
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4.eqSymm))

/-- The column sum of `A` at `b` is the row `b` of the result. -/
theorem ga_push_col (φ F G : PTm 2) (b p q U V : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (pB (gaPushRowB φ F G)) b (pairT q (pairT p (pairT q (pairT U V)))) ≐
      inst2 (oB (gaPushOutB φ F G)) b (pairT q (pairT p (pairT q (pairT U V)))) := by
  have h1 : Γ ⊢[PRAAx] inst2 (pB (gaPushRowB φ F G)) b (pairT q (pairT p (pairT q (pairT U V)))) ≐
      ap2 (sumF (colB (gaPushRowB φ F G))) q (pairT b (pairT p (pairT q (pairT U V)))) :=
    ga_colSum_at (gaPushRowB φ F G) b q (pairT p (pairT q (pairT U V)))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (gaPushRowB φ F G))) q (pairT b (pairT p (pairT q (pairT U V)))) ≐
      ap2 (sumF (oB (gaPushCellB φ F G))) q (pairT q (pairT b (pairT p (pairT q (pairT U V))))) := by
    refine sum_congr_bounded (colB (gaPushRowB φ F G)) (oB (gaPushCellB φ F G))
      (pairT b (pairT p (pairT q (pairT U V)))) (pairT q (pairT b (pairT p (pairT q (pairT U V))))) q
      (.allI (.impI ?_))
    simp only [shift_pairT]
    exact ga_push_colA φ F G (var 0) (Syn.shift b) (Syn.shift p) (Syn.shift q) (Syn.shift U) (Syn.shift V)
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (oB (gaPushCellB φ F G))) q (pairT q (pairT b (pairT p (pairT q (pairT U V))))) ≐
      ap2 (sumF (pB (gaPushCellB φ F G))) q (pairT q (pairT b (pairT p (pairT q (pairT U V))))) :=
    fubini (gaPushCellB φ F G) q q (pairT b (pairT p (pairT q (pairT U V))))
  have h4 : Γ ⊢[PRAAx] ap2 (sumF (pB (gaPushCellB φ F G))) q (pairT q (pairT b (pairT p (pairT q (pairT U V))))) ≐
      ap2 (sumF (rowB (gaPushOutB φ F G))) q (pairT b (pairT p (pairT q (pairT U V)))) := by
    refine sum_congr_bounded (pB (gaPushCellB φ F G)) (rowB (gaPushOutB φ F G))
      (pairT q (pairT b (pairT p (pairT q (pairT U V))))) (pairT b (pairT p (pairT q (pairT U V)))) q
      (.allI (.impI ?_))
    simp only [shift_pairT]
    exact ga_push_delta φ F G (var 0) (Syn.shift b) (Syn.shift p) (Syn.shift q) (Syn.shift U) (Syn.shift V)
      (Order.shift_one_le hq).wk
  have h5 : Γ ⊢[PRAAx] inst2 (oB (gaPushOutB φ F G)) b (pairT q (pairT p (pairT q (pairT U V)))) ≐
      ap2 (sumF (rowB (gaPushOutB φ F G))) q (pairT b (pairT p (pairT q (pairT U V)))) :=
    oB_at (gaPushOutB φ F G) b q (pairT p (pairT q (pairT U V)))
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans h5.eqSymm)))

/-- **The push.** If `W(z, R₀) = φ(z, p) · (F ∗ G)(z)` below `q ≥ 1`, then
`Σ_{z<q} W(z, R₀) = Σ_{b<q} Σ_{y<q} φ(b·y mod q, p) · F(b, U) · G(y, V)`. -/
theorem ga_push (φ F G W : PTm 2) {R0 p q U V : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hW : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 W (var 0) (Syn.shift R0) ≐ inst2 φ (var 0) (Syn.shift p) *
        inst2 (gaMulB F G) (var 0) (pairT (Syn.shift q) (pairT (Syn.shift q) (pairT (Syn.shift U) (Syn.shift V))))))) :
    Γ ⊢[PRAAx] ap2 (sumF W) q R0 ≐
      ap2 (sumF (oB (gaPushOutB φ F G))) q (pairT q (pairT p (pairT q (pairT U V)))) := by
  have h1 : Γ ⊢[PRAAx] ap2 (sumF W) q R0 ≐
      ap2 (sumF (oB (gaPushRowB φ F G))) q (pairT q (pairT p (pairT q (pairT U V)))) := by
    refine sum_congr_bounded W (oB (gaPushRowB φ F G)) R0 (pairT q (pairT p (pairT q (pairT U V)))) q
      (.allI (.impI ?_))
    simp only [shift_pairT]
    exact (Prf.impE hW.allOpen.wk Prf.hyp0).eqTrans
      (ga_push_row φ F G (var 0) (Syn.shift p) (Syn.shift q) (Syn.shift U) (Syn.shift V))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (oB (gaPushRowB φ F G))) q (pairT q (pairT p (pairT q (pairT U V)))) ≐
      ap2 (sumF (pB (gaPushRowB φ F G))) q (pairT q (pairT p (pairT q (pairT U V)))) :=
    fubini (gaPushRowB φ F G) q q (pairT p (pairT q (pairT U V)))
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (pB (gaPushRowB φ F G))) q (pairT q (pairT p (pairT q (pairT U V)))) ≐
      ap2 (sumF (oB (gaPushOutB φ F G))) q (pairT q (pairT p (pairT q (pairT U V)))) := by
    refine sum_congr_bounded (pB (gaPushRowB φ F G)) (oB (gaPushOutB φ F G))
      (pairT q (pairT p (pairT q (pairT U V)))) (pairT q (pairT p (pairT q (pairT U V)))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact ga_push_col φ F G (var 0) (Syn.shift p) (Syn.shift q) (Syn.shift U) (Syn.shift V)
      (Order.shift_one_le hq).wk
  exact h1.eqTrans (h2.eqTrans h3)

/-! ## The weights of the two sides -/

/-- The left weight `[a·z mod q = c] · f(a, u)`: variable `0 = z`, `1 = ⟨a, ⟨c, ⟨q, u⟩⟩⟩`. -/
def gaAssocLeftB (f : PTm 2) : PTm 2 :=
  eqb (rem (fstT (var 1) * var 0) (fstT (sndT (sndT (var 1))))) (fstT (sndT (var 1))) *
    inst2 f (fstT (var 1)) (sndT (sndT (sndT (var 1))))

/-- The right cell `[x·y mod q = c] · h(y, w)`: variable `0 = y`, `1 = ⟨x, ⟨c, ⟨q, w⟩⟩⟩`. -/
def gaAssocRightB (h : PTm 2) : PTm 2 :=
  eqb (rem (fstT (var 1) * var 0) (fstT (sndT (sndT (var 1))))) (fstT (sndT (var 1))) *
    inst2 h (var 0) (sndT (sndT (sndT (var 1))))

/-- The right weight `Σ_{y<q} [x·y mod q = c] · h(y, w)`: variable `0 = x`, `1 = ⟨c, ⟨q, w⟩⟩`. -/
def gaAssocWeightB (h : PTm 2) : PTm 2 :=
  ap2 (sumF (gaAssocRightB h)) (fstT (sndT (var 1))) (pairT (var 0) (var 1))

theorem inst2_gaAssocLeftB (f : PTm 2) (z s : PTm k) :
    inst2 (gaAssocLeftB f) z s = eqb (rem (fstT s * z) (fstT (sndT (sndT s)))) (fstT (sndT s)) *
      inst2 f (fstT s) (sndT (sndT (sndT s))) := by
  show Syn.subst ![z, s] (gaAssocLeftB f) = _
  first
  | (simp only [gaAssocLeftB, PTm.subst_mul, subst_eqb, rem, subst_ap2, subst_fstT, subst_sndT, subst_inst2,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp [gaAssocLeftB]; done)

theorem inst2_gaAssocRightB (h : PTm 2) (y s : PTm k) :
    inst2 (gaAssocRightB h) y s = eqb (rem (fstT s * y) (fstT (sndT (sndT s)))) (fstT (sndT s)) *
      inst2 h y (sndT (sndT (sndT s))) := by
  show Syn.subst ![y, s] (gaAssocRightB h) = _
  first
  | (simp only [gaAssocRightB, PTm.subst_mul, subst_eqb, rem, subst_ap2, subst_fstT, subst_sndT, subst_inst2,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp [gaAssocRightB]; done)

theorem inst2_gaAssocWeightB (h : PTm 2) (x s : PTm k) :
    inst2 (gaAssocWeightB h) x s = ap2 (sumF (gaAssocRightB h)) (fstT (sndT s)) (pairT x s) := by
  show Syn.subst ![x, s] (gaAssocWeightB h) = _
  first
  | (simp only [gaAssocWeightB, subst_ap2, subst_fstT, subst_sndT, subst_pairT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp [gaAssocWeightB]; done)

theorem ga_assoc_left_at (f : PTm 2) (z a c q u : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaAssocLeftB f) z (pairT a (pairT c (pairT q u))) ≐ eqb (rem (a * z) q) c * inst2 f a u := by
  rw [inst2_gaAssocLeftB]
  exact congrMul
    (Common.congrEqb (congrAp2 remF (congrMul (ga_quad_1 a c q u) (.eqRefl z)) (ga_quad_3 a c q u))
      (ga_quad_2 a c q u))
    (congrInst2 f (ga_quad_1 a c q u) (ga_quad_4 a c q u))

theorem ga_assoc_right_at (h : PTm 2) (y x c q w : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaAssocRightB h) y (pairT x (pairT c (pairT q w))) ≐
      eqb (rem (x * y) q) c * inst2 h y w := by
  rw [inst2_gaAssocRightB]
  exact congrMul
    (Common.congrEqb (congrAp2 remF (congrMul (ga_quad_1 x c q w) (.eqRefl y)) (ga_quad_3 x c q w))
      (ga_quad_2 x c q w))
    (congrInst2 h (.eqRefl y) (ga_quad_4 x c q w))

theorem ga_assoc_weight_at (h : PTm 2) (x c q w : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaAssocWeightB h) x (pairT c (pairT q w)) ≐
      ap2 (sumF (gaAssocRightB h)) q (pairT x (pairT c (pairT q w))) := by
  rw [inst2_gaAssocWeightB]
  exact congrAp2 (sumF (gaAssocRightB h)) ((congrFstT (snd_pair c (pairT q w))).eqTrans (fst_pair q w)) (.eqRefl _)

/-! ## The left side `((f ∗ g) ∗ h)(c)` -/

/-- A cell of `F ∗ h` as a scaled term of the right cell. -/
theorem ga_assoc_left_cell (F h : PTm 2) (x y c q U w : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaCellB F h)) y (pairT x (pairT c (pairT q (pairT U w)))) ≐
      inst2 (Foundations.EigenvalueBound.mB (gaAssocRightB h)) y
        (pairT (inst2 F x U) (pairT x (pairT c (pairT q w)))) := by
  have hL : Γ ⊢[PRAAx] inst2 (rowB (gaCellB F h)) y (pairT x (pairT c (pairT q (pairT U w)))) ≐
      eqb (rem (x * y) q) c * (inst2 F x U * inst2 h y w) :=
    (ga_row_at (gaCellB F h) x y (pairT c (pairT q (pairT U w)))).eqTrans (ga_cell_at F h x y c q U w)
  have hR : Γ ⊢[PRAAx] inst2 (Foundations.EigenvalueBound.mB (gaAssocRightB h)) y
        (pairT (inst2 F x U) (pairT x (pairT c (pairT q w)))) ≐
      inst2 F x U * (eqb (rem (x * y) q) c * inst2 h y w) :=
    (Foundations.EigenvalueBound.mB_at (gaAssocRightB h) y (inst2 F x U) (pairT x (pairT c (pairT q w)))).eqTrans
      (congrMul (.eqRefl _) (ga_assoc_right_at h y x c q w))
  exact hL.eqTrans ((ga_assoc_swap (eqb (rem (x * y) q) c) (inst2 F x U) (inst2 h y w)).eqTrans hR.eqSymm)

/-- The row `x` of `F ∗ h` is `weight(x) · F(x)`. -/
theorem ga_assoc_left_row (F h : PTm 2) (x c q U w : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaRowB F h)) x (pairT c (pairT q (pairT U w))) ≐
      inst2 (gaAssocWeightB h) x (pairT c (pairT q w)) * inst2 F x U := by
  have h1 : Γ ⊢[PRAAx] inst2 (rowB (gaRowB F h)) x (pairT c (pairT q (pairT U w))) ≐
      ap2 (sumF (rowB (gaCellB F h))) q (pairT x (pairT c (pairT q (pairT U w)))) :=
    ga_term_at F h x c q U w
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (rowB (gaCellB F h))) q (pairT x (pairT c (pairT q (pairT U w)))) ≐
      ap2 (sumF (Foundations.EigenvalueBound.mB (gaAssocRightB h))) q
        (pairT (inst2 F x U) (pairT x (pairT c (pairT q w)))) := by
    refine sum_congr_bounded (rowB (gaCellB F h)) (Foundations.EigenvalueBound.mB (gaAssocRightB h))
      (pairT x (pairT c (pairT q (pairT U w)))) (pairT (inst2 F x U) (pairT x (pairT c (pairT q w)))) q
      (.allI (.impI ?_))
    simp only [shift_pairT, ga_sh_inst2]
    exact ga_assoc_left_cell F h (Syn.shift x) (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift U) (Syn.shift w)
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (Foundations.EigenvalueBound.mB (gaAssocRightB h))) q
        (pairT (inst2 F x U) (pairT x (pairT c (pairT q w)))) ≐
      inst2 F x U * ap2 (sumF (gaAssocRightB h)) q (pairT x (pairT c (pairT q w))) :=
    Foundations.EigenvalueBound.sum_scale (gaAssocRightB h) q (inst2 F x U) (pairT x (pairT c (pairT q w)))
  have h4 : Γ ⊢[PRAAx] inst2 F x U * ap2 (sumF (gaAssocRightB h)) q (pairT x (pairT c (pairT q w))) ≐
      inst2 (gaAssocWeightB h) x (pairT c (pairT q w)) * inst2 F x U :=
    (mul_comm _ _).eqTrans (congrMul (ga_assoc_weight_at h x c q w).eqSymm (.eqRefl _))
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4))

/-- `((f ∗ g) ∗ h)(c) = Σ_{a<q} Σ_{b<q} weight(a·b mod q) · f(a, u) · g(b, v)` for `q ≥ 1`. -/
theorem ga_assoc_left_expand (f g h : PTm 2) (q c u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] gaMul (gaMulB f g) h q c (gaPar q u v) w ≐
      ap2 (sumF (oB (gaPushOutB (gaAssocWeightB h) f g))) q
        (pairT q (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) := by
  have h1 : Γ ⊢[PRAAx] gaMul (gaMulB f g) h q c (gaPar q u v) w ≐
      ap2 (sumF (rowB (gaRowB (gaMulB f g) h))) q (pairT c (pairT q (pairT (pairT q (pairT q (pairT u v))) w))) :=
    ga_mul_at (gaMulB f g) h q c (pairT q (pairT q (pairT u v))) w
  have hW : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (rowB (gaRowB (gaMulB f g) h)) (var 0)
          (Syn.shift (pairT c (pairT q (pairT (pairT q (pairT q (pairT u v))) w)))) ≐
        inst2 (gaAssocWeightB h) (var 0) (Syn.shift (pairT c (pairT q w))) *
          inst2 (gaMulB f g) (var 0)
            (pairT (Syn.shift q) (pairT (Syn.shift q) (pairT (Syn.shift u) (Syn.shift v)))))) := by
    simp only [shift_pairT]
    exact .allI (.impI (ga_assoc_left_row (gaMulB f g) h (var 0) (Syn.shift c) (Syn.shift q)
      (pairT (Syn.shift q) (pairT (Syn.shift q) (pairT (Syn.shift u) (Syn.shift v)))) (Syn.shift w)))
  exact h1.eqTrans (ga_push (gaAssocWeightB h) f g (rowB (gaRowB (gaMulB f g) h)) hq hW)

/-! ## The right side `(f ∗ (g ∗ h))(c)` -/

/-- A cell of `f ∗ (g ∗ h)` is `leftWeight(z) · (g ∗ h)(z)`. -/
theorem ga_assoc_right_cell (f g h : PTm 2) (a z c q u v w : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaCellB f (gaMulB g h))) z
        (pairT a (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w))))))) ≐
      inst2 (gaAssocLeftB f) z (pairT a (pairT c (pairT q u))) *
        inst2 (gaMulB g h) z (pairT q (pairT q (pairT v w))) := by
  have hL : Γ ⊢[PRAAx] inst2 (rowB (gaCellB f (gaMulB g h))) z
        (pairT a (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w))))))) ≐
      eqb (rem (a * z) q) c * (inst2 f a u * inst2 (gaMulB g h) z (pairT q (pairT q (pairT v w)))) :=
    (ga_row_at (gaCellB f (gaMulB g h)) a z (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w))))))).eqTrans
      (ga_cell_at f (gaMulB g h) a z c q u (pairT q (pairT q (pairT v w))))
  have hA : Γ ⊢[PRAAx]
      eqb (rem (a * z) q) c * (inst2 f a u * inst2 (gaMulB g h) z (pairT q (pairT q (pairT v w)))) ≐
      eqb (rem (a * z) q) c * inst2 f a u * inst2 (gaMulB g h) z (pairT q (pairT q (pairT v w))) :=
    (mul_assoc (eqb (rem (a * z) q) c) (inst2 f a u) (inst2 (gaMulB g h) z (pairT q (pairT q (pairT v w))))).eqSymm
  exact hL.eqTrans (hA.eqTrans (congrMul (ga_assoc_left_at f z a c q u).eqSymm (.eqRefl _)))

/-- The row `a` of `f ∗ (g ∗ h)`, pushed: `Σ_{b<q} Σ_{y<q} [a·(b·y mod q) ≡ c] f(a) g(b) h(y)`. -/
theorem ga_assoc_right_term (f g h : PTm 2) (a c q u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (rowB (gaRowB f (gaMulB g h))) a
        (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w)))))) ≐
      ap2 (sumF (oB (gaPushOutB (gaAssocLeftB f) g h))) q
        (pairT q (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) := by
  have h1 : Γ ⊢[PRAAx] inst2 (rowB (gaRowB f (gaMulB g h))) a
        (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w)))))) ≐
      ap2 (sumF (rowB (gaCellB f (gaMulB g h)))) q
        (pairT a (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w))))))) :=
    ga_term_at f (gaMulB g h) a c q u (pairT q (pairT q (pairT v w)))
  have hW : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (rowB (gaCellB f (gaMulB g h))) (var 0)
          (Syn.shift (pairT a (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w)))))))) ≐
        inst2 (gaAssocLeftB f) (var 0) (Syn.shift (pairT a (pairT c (pairT q u)))) *
          inst2 (gaMulB g h) (var 0)
            (pairT (Syn.shift q) (pairT (Syn.shift q) (pairT (Syn.shift v) (Syn.shift w)))))) := by
    simp only [shift_pairT]
    exact .allI (.impI (ga_assoc_right_cell f g h (Syn.shift a) (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift u)
      (Syn.shift v) (Syn.shift w)))
  exact h1.eqTrans (ga_push (gaAssocLeftB f) g h (rowB (gaCellB f (gaMulB g h))) hq hW)

/-- The terms of the two triple sums agree, for `q ≥ 1`. -/
theorem ga_assoc_cell (f g h : PTm 2) (a b y c q u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (rowB (gaPushOutB (gaAssocLeftB f) g h)) y
        (pairT b (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) ≐
      inst2 (Foundations.EigenvalueBound.mB (gaAssocRightB h)) y
        (pairT (inst2 f a u * inst2 g b v) (pairT (rem (a * b) q) (pairT c (pairT q w)))) := by
  have hL : Γ ⊢[PRAAx] inst2 (rowB (gaPushOutB (gaAssocLeftB f) g h)) y
        (pairT b (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) ≐
      eqb (rem (a * rem (b * y) q) q) c * inst2 f a u * (inst2 g b v * inst2 h y w) :=
    (ga_row_at (gaPushOutB (gaAssocLeftB f) g h) b y
        (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))).eqTrans
      ((ga_push_out_at (gaAssocLeftB f) g h b y (pairT a (pairT c (pairT q u))) q v w).eqTrans
        (congrMul (ga_assoc_left_at f (rem (b * y) q) a c q u) (.eqRefl _)))
  have hR : Γ ⊢[PRAAx] inst2 (Foundations.EigenvalueBound.mB (gaAssocRightB h)) y
        (pairT (inst2 f a u * inst2 g b v) (pairT (rem (a * b) q) (pairT c (pairT q w)))) ≐
      inst2 f a u * inst2 g b v * (eqb (rem (rem (a * b) q * y) q) c * inst2 h y w) :=
    (Foundations.EigenvalueBound.mB_at (gaAssocRightB h) y (inst2 f a u * inst2 g b v)
        (pairT (rem (a * b) q) (pairT c (pairT q w)))).eqTrans
      (congrMul (.eqRefl _) (ga_assoc_right_at h y (rem (a * b) q) c q w))
  have hE : Γ ⊢[PRAAx] eqb (rem (a * rem (b * y) q) q) c ≐ eqb (rem (rem (a * b) q * y) q) c :=
    Common.congrEqb (ga_assoc_rem a b y q hq).eqSymm (.eqRefl c)
  have hM : Γ ⊢[PRAAx] eqb (rem (a * rem (b * y) q) q) c * inst2 f a u * (inst2 g b v * inst2 h y w) ≐
      inst2 f a u * inst2 g b v * (eqb (rem (rem (a * b) q * y) q) c * inst2 h y w) :=
    (congrMul (congrMul hE (.eqRefl (inst2 f a u))) (.eqRefl (inst2 g b v * inst2 h y w))).eqTrans
      (ga_assoc_ring4 (eqb (rem (rem (a * b) q * y) q) c) (inst2 f a u) (inst2 g b v) (inst2 h y w))
  exact hL.eqTrans (hM.eqTrans hR.eqSymm)

/-- For each `a` and `b`, the inner sum over `y` of the right side is the left side's term. -/
theorem ga_assoc_regroup_row (f g h : PTm 2) (a b c q u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (oB (gaPushOutB (gaAssocLeftB f) g h)) b
        (pairT q (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) ≐
      inst2 (rowB (gaPushOutB (gaAssocWeightB h) f g)) b
        (pairT a (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) := by
  have h1 : Γ ⊢[PRAAx] inst2 (oB (gaPushOutB (gaAssocLeftB f) g h)) b
        (pairT q (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) ≐
      ap2 (sumF (rowB (gaPushOutB (gaAssocLeftB f) g h))) q
        (pairT b (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) :=
    oB_at (gaPushOutB (gaAssocLeftB f) g h) b q (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (rowB (gaPushOutB (gaAssocLeftB f) g h))) q
        (pairT b (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) ≐
      ap2 (sumF (Foundations.EigenvalueBound.mB (gaAssocRightB h))) q
        (pairT (inst2 f a u * inst2 g b v) (pairT (rem (a * b) q) (pairT c (pairT q w)))) := by
    refine sum_congr_bounded (rowB (gaPushOutB (gaAssocLeftB f) g h))
      (Foundations.EigenvalueBound.mB (gaAssocRightB h))
      (pairT b (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w))))
      (pairT (inst2 f a u * inst2 g b v) (pairT (rem (a * b) q) (pairT c (pairT q w)))) q (.allI (.impI ?_))
    simp only [shift_pairT, ga_sh_mul, ga_sh_inst2, ga_sh_rem]
    exact ga_assoc_cell f g h (Syn.shift a) (Syn.shift b) (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift u)
      (Syn.shift v) (Syn.shift w) (Order.shift_one_le hq).wk
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (Foundations.EigenvalueBound.mB (gaAssocRightB h))) q
        (pairT (inst2 f a u * inst2 g b v) (pairT (rem (a * b) q) (pairT c (pairT q w)))) ≐
      inst2 f a u * inst2 g b v * ap2 (sumF (gaAssocRightB h)) q (pairT (rem (a * b) q) (pairT c (pairT q w))) :=
    Foundations.EigenvalueBound.sum_scale (gaAssocRightB h) q (inst2 f a u * inst2 g b v)
      (pairT (rem (a * b) q) (pairT c (pairT q w)))
  have h4 : Γ ⊢[PRAAx] inst2 (rowB (gaPushOutB (gaAssocWeightB h) f g)) b
        (pairT a (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) ≐
      ap2 (sumF (gaAssocRightB h)) q (pairT (rem (a * b) q) (pairT c (pairT q w))) *
        (inst2 f a u * inst2 g b v) :=
    (ga_row_at (gaPushOutB (gaAssocWeightB h) f g) a b (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))).eqTrans
      ((ga_push_out_at (gaAssocWeightB h) f g a b (pairT c (pairT q w)) q u v).eqTrans
        (congrMul (ga_assoc_weight_at h (rem (a * b) q) c q w) (.eqRefl _)))
  exact h1.eqTrans (h2.eqTrans (h3.eqTrans ((mul_comm _ _).eqTrans h4.eqSymm)))

/-- The pushed row `a` of the right side is the row `a` of the left side's double sum. -/
theorem ga_assoc_regroup (f g h : PTm 2) (a c q u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (gaPushOutB (gaAssocLeftB f) g h))) q
        (pairT q (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w)))) ≐
      ap2 (sumF (rowB (gaPushOutB (gaAssocWeightB h) f g))) q
        (pairT a (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) := by
  refine sum_congr_bounded (oB (gaPushOutB (gaAssocLeftB f) g h)) (rowB (gaPushOutB (gaAssocWeightB h) f g))
    (pairT q (pairT (pairT a (pairT c (pairT q u))) (pairT q (pairT v w))))
    (pairT a (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) q (.allI (.impI ?_))
  simp only [shift_pairT]
  exact ga_assoc_regroup_row f g h (Syn.shift a) (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift u) (Syn.shift v)
    (Syn.shift w) (Order.shift_one_le hq).wk

theorem ga_assoc_right_row (f g h : PTm 2) (a c q u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 (rowB (gaRowB f (gaMulB g h))) a
        (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w)))))) ≐
      inst2 (oB (gaPushOutB (gaAssocWeightB h) f g)) a
        (pairT q (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) :=
  (ga_assoc_right_term f g h a c q u v w hq).eqTrans ((ga_assoc_regroup f g h a c q u v w hq).eqTrans
    (oB_at (gaPushOutB (gaAssocWeightB h) f g) a q (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))).eqSymm)

/-- `(f ∗ (g ∗ h))(c)` is the left side's double sum, for `q ≥ 1`. -/
theorem ga_assoc_right_expand (f g h : PTm 2) (q c u v w : PTm k) (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] gaMul f (gaMulB g h) q c u (gaPar q v w) ≐
      ap2 (sumF (oB (gaPushOutB (gaAssocWeightB h) f g))) q
        (pairT q (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) := by
  have h1 : Γ ⊢[PRAAx] gaMul f (gaMulB g h) q c u (gaPar q v w) ≐
      ap2 (sumF (rowB (gaRowB f (gaMulB g h)))) q (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w)))))) :=
    ga_mul_at f (gaMulB g h) q c u (pairT q (pairT q (pairT v w)))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (rowB (gaRowB f (gaMulB g h)))) q
        (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w)))))) ≐
      ap2 (sumF (oB (gaPushOutB (gaAssocWeightB h) f g))) q
        (pairT q (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) := by
    refine sum_congr_bounded (rowB (gaRowB f (gaMulB g h))) (oB (gaPushOutB (gaAssocWeightB h) f g))
      (pairT c (pairT q (pairT u (pairT q (pairT q (pairT v w))))))
      (pairT q (pairT (pairT c (pairT q w)) (pairT q (pairT u v)))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact ga_assoc_right_row f g h (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift u) (Syn.shift v) (Syn.shift w)
      (Order.shift_one_le hq).wk
  exact h1.eqTrans h2

/-! ## Associativity -/

/-- `((f ∗ g) ∗ h)(c) = (f ∗ (g ∗ h))(c)` for `q ≥ 1`: the inner products are bodies read at their
`gaPar` parameters. -/
theorem ga_mul_assoc (f g h : PTm 2) {q c u v w : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] gaMul (gaMulB f g) h q c (gaPar q u v) w ≐ gaMul f (gaMulB g h) q c u (gaPar q v w) :=
  (ga_assoc_left_expand f g h q c u v w hq).eqTrans (ga_assoc_right_expand f g h q c u v w hq).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
