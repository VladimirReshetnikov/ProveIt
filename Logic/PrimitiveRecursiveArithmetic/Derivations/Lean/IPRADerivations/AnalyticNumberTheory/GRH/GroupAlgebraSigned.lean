import IPRADerivations.AnalyticNumberTheory.GRH.GroupAlgebra
import IPRADerivations.AnalyticNumberTheory.AbsDiff
import IPRADerivations.AnalyticNumberTheory.FactorialLambda

/-!
# GRH in iPRA, step 55: signed elements of the group algebra and the `ℓ¹` norm

The certificate inequality of the translation report, `|Û(χ)| ≥ (1 − ‖e − U ∗ V‖₁) / ‖V‖₁`, needs
signed coefficients and the true `ℓ¹` norm. `GRH/GroupAlgebra` works over natural coefficients; here
a signed element is a pair of natural bodies `(f⁺, f⁻)` (positive and negative part) read at one
parameter `u`, with value `f(c) = f⁺(c, u) − f⁻(c, u)` at a residue `c < q`. Absolute values are
`AnalyticNumberTheory/AbsDiff.absd` (`|a − b| = (a ∸ b) + (b ∸ a)`).

**Definitions.**

* `gaNorm f⁺ f⁻ q u = Σ_{c<q} |f⁺(c, u) − f⁻(c, u)|` (the body `AbsDiff.adB f⁺ f⁻`): the `ℓ¹` norm;
* the signed product `(f⁺, f⁻) ∗ (g⁺, g⁻) = (f⁺∗g⁺ + f⁻∗g⁻, f⁺∗g⁻ + f⁻∗g⁺)`: the bodies `gaSPosB` and
  `gaSNegB`, sums (`Core/SumLemmas.addBody`) of the products `gaMulB` of `GRH/GroupAlgebra`, read at
  that module's parameter `gaPar q u v = ⟨q, ⟨q, ⟨u, v⟩⟩⟩` (`f±` read `u`, `g±` read `v`);
* the signed unit `(e, 0)`: the bodies `gaIdB` (parameter `q`) and `zero`;
* the difference `e − X = (e + X⁻, X⁺)` of the unit and a signed element `(X⁺, X⁻)` with parameter
  `w`: the bodies `gaSubPB X⁻` and `gaSubNB X⁺`, read at `⟨q, w⟩` (`ga_sub_pos_at`, `ga_sub_neg_at`);
  its norm is `gaNorm (gaSubPB X⁻) (gaSubNB X⁺) q ⟨q, w⟩`.

**Results**, for arbitrary bodies and terms:

1. `absd_sum_le`: `|Σ_{i<N} a_i − Σ_{i<N} b_i| ≤ Σ_{i<N} |a_i − b_i|` (the library's `AbsDiff.absd_sum`);
2. `absd_mul_le`: `|(x p + y m) − (x m + y p)| ≤ |x − y| · |p − m|`, the signed product of two signed
   scalars (four certificates, one for each order of `x, y` and of `p, m`);
3. `ga_norm_mul_le`: `‖f ∗ g‖₁ ≤ ‖f‖₁ ‖g‖₁` for `q ≥ 1`. For each `c` the two parts of `(f ∗ g)(c)`
   are double sums `Σ_x Σ_y` of the cells `[x y ≡ c] f±(x) g±(y)`; the triangle inequality for sums
   (twice) and target 2 at each cell bound `|(f ∗ g)⁺(c) − (f ∗ g)⁻(c)|` by
   `Σ_x Σ_y [x y ≡ c] |f(x)| |g(y)| = (|f| ∗ |g|)(c)`, and `GroupAlgebra.ga_mul_mass` sums this over `c`;
4. `ga_norm_unit`: `‖(e, 0)‖₁ = 1` for `q ≥ 1` (`GroupAlgebra.ga_sum_single` at the residue `1 mod q`).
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

/-- The `ℓ¹` norm `Σ_{c<q} |f⁺(c, u) − f⁻(c, u)|` of the signed element `(f⁺, f⁻)` with parameter `u`. -/
abbrev gaNorm (fp fm : PTm 2) (q u : PTm k) : PTm k := ap2 (sumF (adB fp fm)) q u

/-- The positive part `f⁺ ∗ g⁺ + f⁻ ∗ g⁻` of the signed product, read at `gaPar q u v`. -/
def gaSPosB (fp fm gp gm : PTm 2) : PTm 2 := addBody (gaMulB fp gp) (gaMulB fm gm)

/-- The negative part `f⁺ ∗ g⁻ + f⁻ ∗ g⁺` of the signed product, read at `gaPar q u v`. -/
def gaSNegB (fp fm gp gm : PTm 2) : PTm 2 := addBody (gaMulB fp gm) (gaMulB fm gp)

/-- The positive part `e + X⁻` of `e − X`, read at `⟨q, w⟩`: `e` reads `q`, `X⁻` reads `w`. -/
def gaSubPB (xm : PTm 2) : PTm 2 := addBody (FactorialLambda.fB gaIdB) (FactorialLambda.sB xm)

/-- The negative part `X⁺` of `e − X`, read at `⟨q, w⟩`. -/
def gaSubNB (xp : PTm 2) : PTm 2 := FactorialLambda.sB xp

/-- The cells of the two parts of a product row: `cell(f⁺, g⁺) + cell(f⁻, g⁻)`. -/
def gasCellPB (fp fm gp gm : PTm 2) : PTm 2 := addBody (rowB (gaCellB fp gp)) (rowB (gaCellB fm gm))

/-- `cell(f⁺, g⁻) + cell(f⁻, g⁺)`. -/
def gasCellNB (fp fm gp gm : PTm 2) : PTm 2 := addBody (rowB (gaCellB fp gm)) (rowB (gaCellB fm gp))

/-- The rows of the two parts of a product coefficient: `row(f⁺, g⁺) + row(f⁻, g⁻)`. -/
def gasRowPB (fp fm gp gm : PTm 2) : PTm 2 := addBody (rowB (gaRowB fp gp)) (rowB (gaRowB fm gm))

/-- `row(f⁺, g⁻) + row(f⁻, g⁺)`. -/
def gasRowNB (fp fm gp gm : PTm 2) : PTm 2 := addBody (rowB (gaRowB fp gm)) (rowB (gaRowB fm gp))

theorem inst2_gaSPosB (fp fm gp gm : PTm 2) (c P : PTm k) :
    inst2 (gaSPosB fp fm gp gm) c P = inst2 (gaMulB fp gp) c P + inst2 (gaMulB fm gm) c P :=
  inst2_addBody (gaMulB fp gp) (gaMulB fm gm) c P

theorem inst2_gaSNegB (fp fm gp gm : PTm 2) (c P : PTm k) :
    inst2 (gaSNegB fp fm gp gm) c P = inst2 (gaMulB fp gm) c P + inst2 (gaMulB fm gp) c P :=
  inst2_addBody (gaMulB fp gm) (gaMulB fm gp) c P

theorem inst2_gaSubPB (xm : PTm 2) (c z : PTm k) :
    inst2 (gaSubPB xm) c z = inst2 gaIdB c (fstT z) + inst2 xm c (sndT z) := by
  rw [show inst2 (gaSubPB xm) c z =
      inst2 (FactorialLambda.fB gaIdB) c z + inst2 (FactorialLambda.sB xm) c z from
    inst2_addBody (FactorialLambda.fB gaIdB) (FactorialLambda.sB xm) c z,
    FactorialLambda.inst2_fB, FactorialLambda.inst2_sB]

theorem inst2_gaSubNB (xp : PTm 2) (c z : PTm k) : inst2 (gaSubNB xp) c z = inst2 xp c (sndT z) :=
  FactorialLambda.inst2_sB xp c z

theorem inst2_gasCellPB (fp fm gp gm : PTm 2) (i z : PTm k) :
    inst2 (gasCellPB fp fm gp gm) i z = inst2 (rowB (gaCellB fp gp)) i z + inst2 (rowB (gaCellB fm gm)) i z :=
  inst2_addBody (rowB (gaCellB fp gp)) (rowB (gaCellB fm gm)) i z

theorem inst2_gasCellNB (fp fm gp gm : PTm 2) (i z : PTm k) :
    inst2 (gasCellNB fp fm gp gm) i z = inst2 (rowB (gaCellB fp gm)) i z + inst2 (rowB (gaCellB fm gp)) i z :=
  inst2_addBody (rowB (gaCellB fp gm)) (rowB (gaCellB fm gp)) i z

theorem inst2_gasRowPB (fp fm gp gm : PTm 2) (i z : PTm k) :
    inst2 (gasRowPB fp fm gp gm) i z = inst2 (rowB (gaRowB fp gp)) i z + inst2 (rowB (gaRowB fm gm)) i z :=
  inst2_addBody (rowB (gaRowB fp gp)) (rowB (gaRowB fm gm)) i z

theorem inst2_gasRowNB (fp fm gp gm : PTm 2) (i z : PTm k) :
    inst2 (gasRowNB fp fm gp gm) i z = inst2 (rowB (gaRowB fp gm)) i z + inst2 (rowB (gaRowB fm gp)) i z :=
  inst2_addBody (rowB (gaRowB fp gm)) (rowB (gaRowB fm gp)) i z

/-- `(e − X)⁺(c) = e(c) + X⁻(c)` at `⟨q, w⟩`. -/
theorem ga_sub_pos_at (xm : PTm 2) (c q w : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaSubPB xm) c (pairT q w) ≐ inst2 gaIdB c q + inst2 xm c w := by
  rw [inst2_gaSubPB]
  exact congrAdd (congrInst2 gaIdB (.eqRefl _) (fst_pair _ _)) (congrInst2 xm (.eqRefl _) (snd_pair _ _))

/-- `(e − X)⁻(c) = X⁺(c)` at `⟨q, w⟩`. -/
theorem ga_sub_neg_at (xp : PTm 2) (c q w : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaSubNB xp) c (pairT q w) ≐ inst2 xp c w := by
  rw [inst2_gaSubNB]
  exact congrInst2 xp (.eqRefl _) (snd_pair _ _)

/-! ## Target 1: the triangle inequality for sums -/

/-- Target 1: `|Σ_{i<N} f(i) − Σ_{i<N} g(i)| ≤ Σ_{i<N} |f(i) − g(i)|`. -/
theorem absd_sum_le (f g : PTm 2) (N y : PTm k) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF f) N y) (ap2 (sumF g) N y)) (ap2 (sumF (adB f g)) N y) :=
  absd_sum f g N y

theorem ga_absd_congr {a a' b b' : PTm k} (h₁ : Γ ⊢[PRAAx] a ≐ a') (h₂ : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] absd a b ≐ absd a' b' :=
  congrAdd (congrMonus h₁ h₂) (congrMonus h₂ h₁)

/-- `|a − 0| = a`. -/
theorem ga_absd_zero (a : PTm k) : Γ ⊢[PRAAx] absd a zero ≐ a :=
  (congrAdd (monus_zero a) (zero_monus a)).eqTrans (add_zero a)

/-! ## Target 4: the norm of the signed unit -/

/-- `|e(j) − 0| = [j = 1 mod q]`. -/
theorem gas_unit_term (j q : PTm k) :
    Γ ⊢[PRAAx] inst2 (adB gaIdB (zero : PTm 2)) j q ≐ eqb j (rem (succ zero) q) := by
  have e : inst2 (zero : PTm 2) j q = zero := by simp [inst2]
  rw [inst2_adB, inst2_gaIdB, e]
  exact ga_absd_zero _

/-- Target 4: `‖(e, 0)‖₁ = Σ_{c<q} [c = 1 mod q] = 1` for `q ≥ 1`. -/
theorem ga_norm_unit {q : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] gaNorm gaIdB (zero : PTm 2) q q ≐ succ zero := by
  have hr : Γ ⊢[PRAAx] lt (rem (succ zero) q) q := rem_lt (succ zero) q hq
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶ (neg (Syn.shift (rem (succ zero) q) ≐ var 0) ⟶
      (inst2 (adB gaIdB (zero : PTm 2)) (var 0) (Syn.shift q) ≐ zero))) := by
    simp only [ga_sh_rem, ga_sh_one]
    refine .allI (.impI (.impI ?_))
    have hne : (neg (rem (succ zero) (Syn.shift q) ≐ var 0) :: lt (var 0) (Syn.shift q) :: Γ.map Fm.shift)
        ⊢[PRAAx] neg (rem (succ zero) (Syn.shift q) ≐ var 0) := Prf.hyp0
    exact (gas_unit_term (var 0) (Syn.shift q)).eqTrans (eqb_of_ne (Order.ne_symm hne))
  have hc : Γ ⊢[PRAAx] inst2 (adB gaIdB (zero : PTm 2)) (rem (succ zero) q) q ≐ succ zero :=
    (gas_unit_term (rem (succ zero) q) q).eqTrans (eqb_of_eq (.eqRefl _))
  exact (ga_sum_single (adB gaIdB (zero : PTm 2)) hr hz).eqTrans hc

/-! ## Target 2: the product of two signed scalars

With `A = x ∸ y`, `B = y ∸ x`, `C = p ∸ m`, `D = m ∸ p`, the right side minus the left side of
`gas_half` is `(x − y)(m − p) + (A + B)(C + D)`. In each order case one of `A, B` and one of `C, D`
vanish, and the certificate is `0` or `2 B C` or `2 A D`. -/

theorem gas_half_ll {x y p m : PTm k} (h₁ : Γ ⊢[PRAAx] le x y) (h₂ : Γ ⊢[PRAAx] le p m) :
    Γ ⊢[PRAAx] le (x * p + y * m) ((x * m + y * p) + absd x y * absd p m) := by
  have z₁ := natEq h₁; have z₂ := natEq h₂
  have e₁ := natEq (eq_add_of_le h₁); have e₂ := natEq (eq_add_of_le h₂)
  ipra_le 0 with 𝔞 p * e₁ - 𝔞 m * e₁ - 𝔞 (monus y x) * e₂ + 𝔞 (monus p m) * z₁ + 𝔞 (monus m p) * z₁ +
    𝔞 (monus y x) * z₂

theorem gas_half_lg {x y p m : PTm k} (h₁ : Γ ⊢[PRAAx] le x y) (h₂ : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] le (x * p + y * m) ((x * m + y * p) + absd x y * absd p m) := by
  have z₁ := natEq h₁; have z₂ := natEq h₂
  have e₁ := natEq (eq_add_of_le h₁); have e₂ := natEq (eq_add_of_le h₂)
  ipra_le 2 * 𝔞 (monus y x) * 𝔞 (monus p m) with 𝔞 p * e₁ - 𝔞 m * e₁ + 𝔞 (monus y x) * e₂ +
    𝔞 (monus p m) * z₁ + 𝔞 (monus m p) * z₁ + 𝔞 (monus y x) * z₂

theorem gas_half_gl {x y p m : PTm k} (h₁ : Γ ⊢[PRAAx] le y x) (h₂ : Γ ⊢[PRAAx] le p m) :
    Γ ⊢[PRAAx] le (x * p + y * m) ((x * m + y * p) + absd x y * absd p m) := by
  have z₁ := natEq h₁; have z₂ := natEq h₂
  have e₁ := natEq (eq_add_of_le h₁); have e₂ := natEq (eq_add_of_le h₂)
  ipra_le 2 * 𝔞 (monus x y) * 𝔞 (monus m p) with 𝔞 m * e₁ - 𝔞 p * e₁ + 𝔞 (monus x y) * e₂ +
    𝔞 (monus x y) * z₂ + 𝔞 (monus p m) * z₁ + 𝔞 (monus m p) * z₁

theorem gas_half_gg {x y p m : PTm k} (h₁ : Γ ⊢[PRAAx] le y x) (h₂ : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] le (x * p + y * m) ((x * m + y * p) + absd x y * absd p m) := by
  have z₁ := natEq h₁; have z₂ := natEq h₂
  have e₁ := natEq (eq_add_of_le h₁); have e₂ := natEq (eq_add_of_le h₂)
  ipra_le 0 with 𝔞 m * e₁ - 𝔞 p * e₁ - 𝔞 (monus x y) * e₂ + 𝔞 (monus x y) * z₂ + 𝔞 (monus p m) * z₁ +
    𝔞 (monus m p) * z₁

/-- `x p + y m ≤ (x m + y p) + |x − y| |p − m|`. -/
theorem gas_half (x y p m : PTm k) :
    Γ ⊢[PRAAx] le (x * p + y * m) ((x * m + y * p) + absd x y * absd p m) := by
  refine .orE (le_total x y) (.orE (le_total p m) ?_ ?_) (.orE (le_total p m) ?_ ?_)
  · have h₁ : (le p m :: le x y :: Γ) ⊢[PRAAx] le x y := Prf.hyp1
    have h₂ : (le p m :: le x y :: Γ) ⊢[PRAAx] le p m := Prf.hyp0
    exact gas_half_ll h₁ h₂
  · have h₁ : (le m p :: le x y :: Γ) ⊢[PRAAx] le x y := Prf.hyp1
    have h₂ : (le m p :: le x y :: Γ) ⊢[PRAAx] le m p := Prf.hyp0
    exact gas_half_lg h₁ h₂
  · have h₁ : (le p m :: le y x :: Γ) ⊢[PRAAx] le y x := Prf.hyp1
    have h₂ : (le p m :: le y x :: Γ) ⊢[PRAAx] le p m := Prf.hyp0
    exact gas_half_gl h₁ h₂
  · have h₁ : (le m p :: le y x :: Γ) ⊢[PRAAx] le y x := Prf.hyp1
    have h₂ : (le m p :: le y x :: Γ) ⊢[PRAAx] le m p := Prf.hyp0
    exact gas_half_gg h₁ h₂

/-- Target 2: `|(x p + y m) − (x m + y p)| ≤ |x − y| · |p − m|`. -/
theorem absd_mul_le (x y p m : PTm k) :
    Γ ⊢[PRAAx] le (absd (x * p + y * m) (x * m + y * p)) (absd x y * absd p m) := by
  have h₁ := gas_half (Γ := Γ) x y p m
  have h₂ : Γ ⊢[PRAAx] le (x * m + y * p) ((x * p + y * m) + absd x y * absd p m) :=
    le_congr (.eqRefl _) (by ipra_ring) (gas_half x y m p)
  exact absd_le h₁ h₂

/-- One cell: `|δ(a b) + δ(a' b') − (δ(a b') + δ(a' b))| ≤ δ · |a − a'| · |b − b'|`. -/
theorem gas_cell_le (d a a' b b' : PTm k) :
    Γ ⊢[PRAAx] le (absd (d * (a * b) + d * (a' * b')) (d * (a * b') + d * (a' * b)))
      (d * (absd a a' * absd b b')) := by
  have e₁ : Γ ⊢[PRAAx] d * (a * b) + d * (a' * b') ≐ d * (a * b + a' * b') := by ipra_ring
  have e₂ : Γ ⊢[PRAAx] d * (a * b') + d * (a' * b) ≐ d * (a * b' + a' * b) := by ipra_ring
  have s := absd_scale (Γ := Γ) d (a * b + a' * b') (a * b' + a' * b)
  have t := mul_le_mul_left d (absd_mul_le (Γ := Γ) a a' b b')
  exact le_trans (le_congr (ga_absd_congr e₁ e₂).eqSymm (.eqRefl _) s) t

/-! ## Target 3: submultiplicativity of the norm -/

/-- A cell of a product row, read off the packed parameter. -/
theorem gas_cell (f g : PTm 2) (x y c q u v : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (gaCellB f g)) y (pairT x (pairT c (pairT q (pairT u v)))) ≐
      eqb (rem (x * y) q) c * (inst2 f x u * inst2 g y v) :=
  (ga_row_at (gaCellB f g) x y (pairT c (pairT q (pairT u v)))).eqTrans (ga_cell_at f g x y c q u v)

/-- The cell `(x, y)` of the coefficient `c`: the signed cell is bounded by the cell of `|f| ∗ |g|`. -/
theorem gas_row_pt (fp fm gp gm : PTm 2) (x y c q u v : PTm k) :
    Γ ⊢[PRAAx] le (inst2 (adB (gasCellPB fp fm gp gm) (gasCellNB fp fm gp gm)) y
        (pairT x (pairT c (pairT q (pairT u v)))))
      (inst2 (rowB (gaCellB (adB fp fm) (adB gp gm))) y (pairT x (pairT c (pairT q (pairT u v))))) := by
  rw [inst2_adB, inst2_gasCellPB, inst2_gasCellNB]
  have hab : Γ ⊢[PRAAx] inst2 (rowB (gaCellB (adB fp fm) (adB gp gm))) y (pairT x (pairT c (pairT q (pairT u v)))) ≐
      eqb (rem (x * y) q) c * (absd (inst2 fp x u) (inst2 fm x u) * absd (inst2 gp y v) (inst2 gm y v)) := by
    refine (gas_cell (adB fp fm) (adB gp gm) x y c q u v).eqTrans ?_
    rw [inst2_adB, inst2_adB]
    exact .eqRefl _
  exact le_congr
    (ga_absd_congr (congrAdd (gas_cell fp gp x y c q u v) (gas_cell fm gm x y c q u v))
      (congrAdd (gas_cell fp gm x y c q u v) (gas_cell fm gp x y c q u v))).eqSymm
    hab.eqSymm
    (gas_cell_le (eqb (rem (x * y) q) c) (inst2 fp x u) (inst2 fm x u) (inst2 gp y v) (inst2 gm y v))

/-- The row `x` of the coefficient `c`: `|Σ_y (cells⁺) − Σ_y (cells⁻)| ≤ Σ_y cell(|f|, |g|)`. -/
theorem gas_row_le (fp fm gp gm : PTm 2) (x c q u v : PTm k) :
    Γ ⊢[PRAAx] le (absd
        (ap2 (sumF (rowB (gaCellB fp gp))) q (pairT x (pairT c (pairT q (pairT u v)))) +
          ap2 (sumF (rowB (gaCellB fm gm))) q (pairT x (pairT c (pairT q (pairT u v)))))
        (ap2 (sumF (rowB (gaCellB fp gm))) q (pairT x (pairT c (pairT q (pairT u v)))) +
          ap2 (sumF (rowB (gaCellB fm gp))) q (pairT x (pairT c (pairT q (pairT u v))))))
      (ap2 (sumF (rowB (gaCellB (adB fp fm) (adB gp gm)))) q (pairT x (pairT c (pairT q (pairT u v))))) := by
  have s₁ : Γ ⊢[PRAAx] ap2 (sumF (gasCellPB fp fm gp gm)) q (pairT x (pairT c (pairT q (pairT u v)))) ≐
      ap2 (sumF (rowB (gaCellB fp gp))) q (pairT x (pairT c (pairT q (pairT u v)))) +
        ap2 (sumF (rowB (gaCellB fm gm))) q (pairT x (pairT c (pairT q (pairT u v)))) :=
    sum_add (rowB (gaCellB fp gp)) (rowB (gaCellB fm gm)) q (pairT x (pairT c (pairT q (pairT u v))))
  have s₂ : Γ ⊢[PRAAx] ap2 (sumF (gasCellNB fp fm gp gm)) q (pairT x (pairT c (pairT q (pairT u v)))) ≐
      ap2 (sumF (rowB (gaCellB fp gm))) q (pairT x (pairT c (pairT q (pairT u v)))) +
        ap2 (sumF (rowB (gaCellB fm gp))) q (pairT x (pairT c (pairT q (pairT u v)))) :=
    sum_add (rowB (gaCellB fp gm)) (rowB (gaCellB fm gp)) q (pairT x (pairT c (pairT q (pairT u v))))
  have t := absd_sum (Γ := Γ) (gasCellPB fp fm gp gm) (gasCellNB fp fm gp gm) q
    (pairT x (pairT c (pairT q (pairT u v))))
  have w : Γ ⊢[PRAAx] le
      (ap2 (sumF (adB (gasCellPB fp fm gp gm) (gasCellNB fp fm gp gm))) q (pairT x (pairT c (pairT q (pairT u v)))))
      (ap2 (sumF (rowB (gaCellB (adB fp fm) (adB gp gm)))) q (pairT x (pairT c (pairT q (pairT u v))))) := by
    refine sum_le_params (adB (gasCellPB fp fm gp gm) (gasCellNB fp fm gp gm))
      (rowB (gaCellB (adB fp fm) (adB gp gm))) (pairT x (pairT c (pairT q (pairT u v))))
      (pairT x (pairT c (pairT q (pairT u v)))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gas_row_pt fp fm gp gm (Syn.shift x) (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift u) (Syn.shift v)
  exact le_congr (ga_absd_congr s₁ s₂) (.eqRefl _) (le_trans t w)

/-- The term `x` of the coefficient `c`, as a row body. -/
theorem gas_term_le (fp fm gp gm : PTm 2) (x c q u v : PTm k) :
    Γ ⊢[PRAAx] le (inst2 (adB (gasRowPB fp fm gp gm) (gasRowNB fp fm gp gm)) x (pairT c (pairT q (pairT u v))))
      (inst2 (rowB (gaRowB (adB fp fm) (adB gp gm))) x (pairT c (pairT q (pairT u v)))) := by
  rw [inst2_adB, inst2_gasRowPB, inst2_gasRowNB]
  exact le_congr
    (ga_absd_congr (congrAdd (ga_term_at fp gp x c q u v) (ga_term_at fm gm x c q u v))
      (congrAdd (ga_term_at fp gm x c q u v) (ga_term_at fm gp x c q u v))).eqSymm
    (ga_term_at (adB fp fm) (adB gp gm) x c q u v).eqSymm
    (gas_row_le fp fm gp gm x c q u v)

/-- The coefficient `c`: `|(f ∗ g)⁺(c) − (f ∗ g)⁻(c)| ≤ (|f| ∗ |g|)(c)`. -/
theorem gas_coef_le (fp fm gp gm : PTm 2) (c q u v : PTm k) :
    Γ ⊢[PRAAx] le (inst2 (adB (gaSPosB fp fm gp gm) (gaSNegB fp fm gp gm)) c (gaPar q u v))
      (gaMul (adB fp fm) (adB gp gm) q c u v) := by
  rw [inst2_adB, inst2_gaSPosB, inst2_gaSNegB]
  have hP : Γ ⊢[PRAAx] gaMul fp gp q c u v + gaMul fm gm q c u v ≐
      ap2 (sumF (gasRowPB fp fm gp gm)) q (pairT c (pairT q (pairT u v))) :=
    (congrAdd (ga_mul_at fp gp q c u v) (ga_mul_at fm gm q c u v)).eqTrans
      (sum_add (rowB (gaRowB fp gp)) (rowB (gaRowB fm gm)) q (pairT c (pairT q (pairT u v)))).eqSymm
  have hN : Γ ⊢[PRAAx] gaMul fp gm q c u v + gaMul fm gp q c u v ≐
      ap2 (sumF (gasRowNB fp fm gp gm)) q (pairT c (pairT q (pairT u v))) :=
    (congrAdd (ga_mul_at fp gm q c u v) (ga_mul_at fm gp q c u v)).eqTrans
      (sum_add (rowB (gaRowB fp gm)) (rowB (gaRowB fm gp)) q (pairT c (pairT q (pairT u v)))).eqSymm
  have t := absd_sum (Γ := Γ) (gasRowPB fp fm gp gm) (gasRowNB fp fm gp gm) q (pairT c (pairT q (pairT u v)))
  have w : Γ ⊢[PRAAx] le
      (ap2 (sumF (adB (gasRowPB fp fm gp gm) (gasRowNB fp fm gp gm))) q (pairT c (pairT q (pairT u v))))
      (ap2 (sumF (rowB (gaRowB (adB fp fm) (adB gp gm)))) q (pairT c (pairT q (pairT u v)))) := by
    refine sum_le_params (adB (gasRowPB fp fm gp gm) (gasRowNB fp fm gp gm))
      (rowB (gaRowB (adB fp fm) (adB gp gm))) (pairT c (pairT q (pairT u v)))
      (pairT c (pairT q (pairT u v))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gas_term_le fp fm gp gm (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift u) (Syn.shift v)
  exact le_congr (ga_absd_congr hP hN).eqSymm (ga_mul_at (adB fp fm) (adB gp gm) q c u v).eqSymm
    (le_trans t w)

/-- Target 3: `‖(f⁺, f⁻) ∗ (g⁺, g⁻)‖₁ ≤ ‖(f⁺, f⁻)‖₁ · ‖(g⁺, g⁻)‖₁` for `q ≥ 1`. -/
theorem ga_norm_mul_le (fp fm gp gm : PTm 2) {q u v : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] le (gaNorm (gaSPosB fp fm gp gm) (gaSNegB fp fm gp gm) q (gaPar q u v))
      (gaNorm fp fm q u * gaNorm gp gm q v) := by
  have h₁ : Γ ⊢[PRAAx] le (gaNorm (gaSPosB fp fm gp gm) (gaSNegB fp fm gp gm) q (gaPar q u v))
      (ap2 (sumF (gaMulB (adB fp fm) (adB gp gm))) q (gaPar q u v)) := by
    refine sum_le_params (adB (gaSPosB fp fm gp gm) (gaSNegB fp fm gp gm)) (gaMulB (adB fp fm) (adB gp gm))
      (pairT q (pairT q (pairT u v))) (pairT q (pairT q (pairT u v))) q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gas_coef_le fp fm gp gm (var 0) (Syn.shift q) (Syn.shift u) (Syn.shift v)
  exact le_congr (.eqRefl _) (ga_mul_mass (adB fp fm) (adB gp gm) (u := u) (v := v) hq) h₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
