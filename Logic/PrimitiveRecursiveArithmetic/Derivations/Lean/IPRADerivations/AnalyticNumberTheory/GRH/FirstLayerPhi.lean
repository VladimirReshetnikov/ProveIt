import IPRADerivations.AnalyticNumberTheory.GRH.RootCount
import IPRADerivations.AnalyticNumberTheory.GcdPhiSum
import IPRADerivations.Foundations.ProductPowers
import IPRADerivations.Core.Fubini

/-!
# GRH in iPRA, step 47: the first layer as products over progressions

The first layer of the compiled product is `F_m(x) = Π_{p ≤ x} layerOneB(p, m)`, whose factor is
`p^{gcd(m, p − 1)}` at a prime `p` (the packet's test) and `1` otherwise. For `m ≥ 1`,

    F_m(x) = Π_{r ≤ m} [r ∣ m] P(x; r)^{φ(r)},    P(x; r) = Π_{p ≤ x, p prime, r ∣ p − 1} p
                                                                         (`first_layer_phi`).

1. `gcd(m, p − 1) = Σ_{r ≤ m} [r ∣ m] [r ∣ p − 1] φ(r)` (`GcdPhiSum.gcd_phi_sum`).
2. With the term `T(p, r, m) = apB(p, r)^{[r ∣ m] φ(r)}` (`layerT`): at a prime `p`,
   `T(p, r, m) = p^{[r ∣ m] [r ∣ p − 1] φ(r)}` (`layerT_prime`), so by `Foundations/ProductPowers.prod_pw_of`
   `Π_{r ≤ m} T(p, r, m) = p^{gcd(m, p − 1)} = layerOneB(p, m)`; at a non-prime every `T` is `1`
   (`layerT_nonprime`). Hence `layerOneB(p, m) = Π_{r ≤ m} T(p, r, m)` (`layer_row`).
3. The two products exchange (`prod_fubini`, the product form of `Core/Fubini.fubini`, by one
   induction with `Core/MultiSums.prod_mul_body`).
4. For fixed `r`: `Π_{p ≤ x} T(p, r, m) = P(x; r)^{[r ∣ m] φ(r)}` (`col_pow`, a power of a product
   with a constant exponent), which is the factor `ppB(r, ⟨m, x⟩)` (`layer_col`; `P(x; r) ≥ 1`).
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The pinned definitions -/

/-- The first-layer factor of `p` (variable 0) for the degree `m` (variable 1): `p^gcd(m, p − 1)` at a prime, else 1. -/
abbrev layerOneB : PTm 2 :=
  succ zero + sg (ap1 primeCode (var 0)) * monus (pw (var 0) (gcd (var 1) (monus (var 0) (succ zero)))) (succ zero)
/-- `F_m(x) = Π_{p ≤ x} layerOneB(p, m)`. -/
abbrev firstLayer (m x : PTm k) : PTm k := ap2 (prodF layerOneB) (succ x) m
/-- The factor of `p` (variable 0) in the progression `1 mod r` (variable 1): `p` if `p` is prime and `r ∣ p − 1`, else 1. -/
abbrev apB : PTm 2 :=
  succ zero + sg (ap1 primeCode (var 0)) * eqb (rem (monus (var 0) (succ zero)) (var 1)) zero * monus (var 0) (succ zero)
/-- `P(x; r) = Π_{p ≤ x, p prime, p ≡ 1 mod r} p`. -/
abbrev apProd (x r : PTm k) : PTm k := ap2 (prodF apB) (succ x) r
/-- `[r ∣ m] P(x; r)^{φ(r)}` over `r` (variable 0) with `⟨m, x⟩` (variable 1). -/
abbrev ppB : PTm 2 :=
  succ zero + eqb (rem (fstT (var 1)) (var 0)) zero * monus (pw (apProd (sndT (var 1)) (var 0)) (phi (var 0))) (succ zero)
/-- `Π_{r ≤ m} [r ∣ m] P(x; r)^{φ(r)}`. -/
abbrev phiProd (m x : PTm k) : PTm k := ap2 (prodF ppB) (succ m) (pairT m x)

/-! ## Reading the factors -/

theorem inst2_layerOneB (p m : PTm k) :
    inst2 layerOneB p m =
      succ zero + sg (ap1 primeCode p) * monus (pw p (gcd m (monus p (succ zero)))) (succ zero) := by
  simp only [inst2, layerOneB, sg, pw, gcd, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_ap1, subst_ap2,
    subst_ex2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

theorem inst2_apB (p r : PTm k) :
    inst2 apB p r =
      succ zero + sg (ap1 primeCode p) * eqb (rem (monus p (succ zero)) r) zero * monus p (succ zero) := by
  simp only [inst2, apB, sg, rem, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_ap1, subst_ap2, subst_eqb,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

theorem inst2_ppB (r z : PTm k) :
    inst2 ppB r z =
      succ zero + eqb (rem (fstT z) r) zero * monus (pw (apProd (sndT z) r) (phi r)) (succ zero) := by
  simp only [inst2, ppB, apProd, rem, pw, phi, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_ap2,
    subst_eqb, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- `ppB(r, ⟨m, x⟩) = 1 + [r ∣ m] (P(x; r)^{φ(r)} − 1)`. -/
theorem ppB_at (r m x : PTm k) :
    Γ ⊢[PRAAx] inst2 ppB r (pairT m x) ≐
      succ zero + eqb (rem m r) zero * monus (pw (apProd x r) (phi r)) (succ zero) := by
  rw [inst2_ppB]
  exact congrAdd (.eqRefl _) (congrMul (Common.congrEqb (congrAp2 remF (fst_pair m x) (.eqRefl r)) (.eqRefl _))
    (congrMonus (congrAp2 powF (.eqRefl _) (congrAp2 (prodF apB) (congrSucc (snd_pair m x)) (.eqRefl r)))
      (.eqRefl _)))

/-- Every factor of `P(x; r)` is at least `1`. -/
theorem apB_pos (p r : PTm k) : Γ ⊢[PRAAx] le (succ zero) (inst2 apB p r) := by
  rw [inst2_apB]
  exact le_add_right _ _

/-! ## The prime bit -/

/-- A prime bit `1` comes from a positive prime test. -/
theorem one_le_of_sg {x : PTm k} (h : Γ ⊢[PRAAx] sg x ≐ succ zero) : Γ ⊢[PRAAx] le (succ zero) x := by
  refine .orE (zero_or_succ x) ?_ ?_
  · have h0 : ((x ≐ zero) :: Γ) ⊢[PRAAx] sg x ≐ zero := (Common.congrSg Prf.hyp0).eqTrans sg_zero
    exact succ_ne_zero' _ (h.wk.eqSymm.eqTrans h0)
  · exact Common.one_le_of_pos Prf.hyp0

theorem shf_bit (p : PTm k) : Syn.shift (sg (ap1 primeCode p)) = sg (ap1 primeCode (Syn.shift p)) := by
  simp only [sg, sh_monus, shift_succ'', shf_zero, shf_ap1]

theorem shift_bit_zero {p : PTm k} (h : Γ ⊢[PRAAx] sg (ap1 primeCode p) ≐ zero) :
    Γ.map Fm.shift ⊢[PRAAx] sg (ap1 primeCode (Syn.shift p)) ≐ zero := by
  have h' := Order.shift_eq h
  rw [shf_bit, shf_zero] at h'
  exact h'

theorem shift_bit_one {p : PTm k} (h : Γ ⊢[PRAAx] sg (ap1 primeCode p) ≐ succ zero) :
    Γ.map Fm.shift ⊢[PRAAx] sg (ap1 primeCode (Syn.shift p)) ≐ succ zero := by
  have h' := Order.shift_eq h
  rw [shf_bit, shift_succ'', shf_zero] at h'
  exact h'

/-! ## Exchanging two products -/

/-- The row product `∏_{j < fst y} a(i, j, snd y)`. -/
def rowProdB (a : PTm 3) : PTm 2 := ap2 (prodF (rowB a)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
/-- The column product `∏_{i < fst y} a(i, j, snd y)`. -/
def colProdB (a : PTm 3) : PTm 2 := ap2 (prodF (colB a)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem inst2_rowProdB (a : PTm 3) (i y : PTm k) :
    inst2 (rowProdB a) i y = ap2 (prodF (rowB a)) (fstT y) (pairT i (sndT y)) := by
  simp only [inst2, rowProdB, subst_ap2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem inst2_colProdB (a : PTm 3) (j y : PTm k) :
    inst2 (colProdB a) j y = ap2 (prodF (colB a)) (fstT y) (pairT j (sndT y)) := by
  simp only [inst2, colProdB, subst_ap2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem inst2_prodMul (f g : PTm 2) (i x : PTm k) : inst2 (f * g) i x = inst2 f i x * inst2 g i x := by
  simp only [inst2, PTm.subst_mul]

theorem prod_succ_inst (body : PTm 2) (N x : PTm k) :
    Γ ⊢[PRAAx] ap2 (prodF body) (succ N) x ≐ ap2 (prodF body) N x * inst2 body N x :=
  prod_succ body N x

/-- The row product at `i = M`, as an outer factor. -/
theorem rowProdB_at (a : PTm 3) (M N x : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowProdB a) M (pairT N x) ≐ ap2 (prodF (rowB a)) N (pairT M x) := by
  rw [inst2_rowProdB]
  exact congrAp2 (prodF (rowB a)) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

/-- The column product at `j`, as an outer factor. -/
theorem colProdB_at (a : PTm 3) (j M x : PTm k) :
    Γ ⊢[PRAAx] inst2 (colProdB a) j (pairT M x) ≐ ap2 (prodF (colB a)) M (pairT j x) := by
  rw [inst2_colProdB]
  exact congrAp2 (prodF (colB a)) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem pfub_point (a : PTm 3) (M j x : PTm k) :
    Γ ⊢[PRAAx] inst2 (colProdB a) j (pairT (succ M) x) ≐ inst2 (colProdB a * rowB a) j (pairT M x) := by
  rw [inst2_prodMul, inst2_rowB]
  have e₁ : Γ ⊢[PRAAx] inst2 (colProdB a) j (pairT (succ M) x) ≐
      ap2 (prodF (colB a)) M (pairT j x) * inst3 a M j x := by
    refine (colProdB_at a j (succ M) x).eqTrans
      ((prod_succ_inst (colB a) M (pairT j x)).eqTrans (congrMul (.eqRefl _) ?_))
    rw [inst2_colB]
    exact congrInst3 a (.eqRefl _) (fst_pair _ _) (snd_pair _ _)
  exact e₁.eqTrans (congrMul (colProdB_at a j M x) (congrInst3 a (fst_pair _ _) (.eqRefl _) (snd_pair _ _))).eqSymm

theorem pfub_step (a : PTm 3) {M N x : PTm k}
    (ih : Γ ⊢[PRAAx] ap2 (prodF (rowProdB a)) M (pairT N x) ≐ ap2 (prodF (colProdB a)) N (pairT M x)) :
    Γ ⊢[PRAAx] ap2 (prodF (rowProdB a)) (succ M) (pairT N x) ≐ ap2 (prodF (colProdB a)) N (pairT (succ M) x) := by
  have eL := (prod_succ_inst (Γ := Γ) (rowProdB a) M (pairT N x)).eqTrans (congrMul ih (rowProdB_at a M N x))
  have eR : Γ ⊢[PRAAx] ap2 (prodF (colProdB a)) N (pairT (succ M) x) ≐
      ap2 (prodF (colProdB a)) N (pairT M x) * ap2 (prodF (rowB a)) N (pairT M x) := by
    refine (prod_congr_bounded (colProdB a) (colProdB a * rowB a) (pairT (succ M) x) (pairT M x) N
      (.allI (.impI ?_))).eqTrans (prod_mul_body (colProdB a) (rowB a) N (pairT M x))
    rw [shift_pairT, shift_pairT, shift_succ'']
    exact pfub_point a _ _ _
  exact eL.eqTrans eR.eqSymm

/-- Variables: `0 = M`, `1 = N`, `2 = x`. -/
private abbrev pfubF (a : PTm 3) : Fm PTm 3 :=
  ap2 (prodF (rowProdB a)) (var 0) (pairT (var 1) (var 2)) ≐ ap2 (prodF (colProdB a)) (var 1) (pairT (var 0) (var 2))

private theorem pfub₀ (a : PTm 3) : ([] : List (Fm PTm 3)) ⊢[PRAAx] pfubF a := by
  ipra_ind [subst_ap2, subst_pairT]
  · refine (prod_zero _ _).eqTrans (.eqSymm ?_)
    -- every column product over `i < 0` is `1`
    refine (prod_congr_bounded (colProdB a) (one : PTm 2) (pairT zero (var 1)) (pairT zero (var 1)) (var 0)
      (.allI (.impI ?_))).eqTrans (prod_one _ _)
    have e : inst2 (one : PTm 2) (var 0 : PTm 3) (Syn.shift (pairT (zero : PTm 2) (var 1))) = one := by
      simp [inst2]
    rw [e, inst2_colProdB, shift_pairT, shf_zero]
    exact (congrAp2 (prodF (colB a)) (fst_pair _ _) (.eqRefl _)).eqTrans (prod_zero _ _)
  · exact pfub_step a Prf.hyp0

/-- `∏_{i<M} ∏_{j<N} a(i, j, x) = ∏_{j<N} ∏_{i<M} a(i, j, x)`. -/
theorem prod_fubini (a : PTm 3) (M N x : PTm k) :
    Γ ⊢[PRAAx] ap2 (prodF (rowProdB a)) M (pairT N x) ≐ ap2 (prodF (colProdB a)) N (pairT M x) := by
  have h := inst (Γ := Γ) (pfub₀ a) (![M, N, x] : Fin 3 → PTm k)
  simp only [pfubF, Fm.subst_eq, subst_ap2, subst_pairT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact h

/-! ## The double product: `T(p, r, m) = apB(p, r)^{[r ∣ m] φ(r)}` -/

/-- `apB(p, r)^{[r ∣ m] φ(r)}` over `0 = p`, `1 = r`, `2 = m`. -/
def layerT : PTm 3 :=
  pw (succ zero + sg (ap1 primeCode (var 0)) * eqb (rem (monus (var 0) (succ zero)) (var 1)) zero *
    monus (var 0) (succ zero)) (eqb (rem (var 2) (var 1)) zero * phi (var 1))

theorem inst3_layerT (p r m : PTm k) :
    inst3 layerT p r m = pw (inst2 apB p r) (eqb (rem m r) zero * phi r) := by
  rw [inst2_apB]
  simp only [inst3, layerT, sg, rem, pw, phi, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_ap1, subst_ap2,
    subst_eqb, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

theorem layerT_eq (p r m : PTm k) :
    Γ ⊢[PRAAx] inst3 layerT p r m ≐ pw (inst2 apB p r) (eqb (rem m r) zero * phi r) := by
  rw [inst3_layerT]
  exact .eqRefl _

/-- At a non-prime every term is `1`. -/
theorem layerT_nonprime {p r m : PTm k} (hs : Γ ⊢[PRAAx] sg (ap1 primeCode p) ≐ zero) :
    Γ ⊢[PRAAx] inst3 layerT p r m ≐ succ zero := by
  rw [inst3_layerT, inst2_apB]
  exact (congrAp2 powF (.eqRefl _) ((congrAdd (.eqRefl _) (mul_eq_zero_of_left (mul_eq_zero_of_left hs))).eqTrans
    (add_zero _))).eqTrans (pw_base_one _)

/-- At a prime `p ≥ 1`: `T(p, r, m) = p^{[r ∣ m] [r ∣ p − 1] φ(r)}`, the exponent being the summand of
`GcdPhiSum.gcd_phi_sum` at `⟨m, p − 1⟩`. -/
theorem layerT_prime {p r m : PTm k} (hs : Γ ⊢[PRAAx] sg (ap1 primeCode p) ≐ succ zero)
    (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] inst3 layerT p r m ≐ pw p (inst2 GcdPhiSum.gB r (pairT m (monus p (succ zero)))) := by
  rw [inst3_layerT, inst2_apB]
  refine .eqTrans ?_ (congrAp2 powF (GcdPhiSum.gB_at r m (monus p (succ zero))).eqSymm (.eqRefl p))
  refine .orE (Common.eqb_zero_or_one (rem (monus p (succ zero)) r) zero) ?_ ?_
  · -- `r ∤ p − 1`: the base is `1` and the exponent `0`.
    have he : ((eqb (rem (monus p (succ zero)) r) zero ≐ zero) :: Γ) ⊢[PRAAx]
        eqb (rem (monus p (succ zero)) r) zero ≐ zero := Prf.hyp0
    have hb : ((eqb (rem (monus p (succ zero)) r) zero ≐ zero) :: Γ) ⊢[PRAAx]
        succ zero + sg (ap1 primeCode p) * eqb (rem (monus p (succ zero)) r) zero * monus p (succ zero) ≐
          succ zero :=
      (congrAdd (.eqRefl _) (mul_eq_zero_of_left (mul_eq_zero_of_right he))).eqTrans (add_zero _)
    have hx : ((eqb (rem (monus p (succ zero)) r) zero ≐ zero) :: Γ) ⊢[PRAAx]
        eqb (rem m r) zero * eqb (rem (monus p (succ zero)) r) zero * phi r ≐ zero :=
      mul_eq_zero_of_left (mul_eq_zero_of_right he)
    exact ((congrAp2 powF (.eqRefl _) hb).eqTrans (pw_base_one _)).eqTrans
      ((congrAp2 powF hx (.eqRefl p)).eqTrans (pw_zero p)).eqSymm
  · -- `r ∣ p − 1`: the base is `1 + (p − 1) = p`.
    have he : ((eqb (rem (monus p (succ zero)) r) zero ≐ one) :: Γ) ⊢[PRAAx]
        eqb (rem (monus p (succ zero)) r) zero ≐ succ zero := Prf.hyp0
    have e₁ : ((eqb (rem (monus p (succ zero)) r) zero ≐ one) :: Γ) ⊢[PRAAx]
        p ≐ succ zero + monus p (succ zero) := (eq_add_of_le hp).wk
    have hb : ((eqb (rem (monus p (succ zero)) r) zero ≐ one) :: Γ) ⊢[PRAAx]
        succ zero + sg (ap1 primeCode p) * eqb (rem (monus p (succ zero)) r) zero * monus p (succ zero) ≐ p :=
      (congrAdd (.eqRefl _) ((congrMul (congrMul hs.wk he) (.eqRefl _)).eqTrans
        ((congrMul (one_mul _) (.eqRefl _)).eqTrans (one_mul _)))).eqTrans e₁.eqSymm
    have hx : ((eqb (rem (monus p (succ zero)) r) zero ≐ one) :: Γ) ⊢[PRAAx]
        eqb (rem m r) zero * phi r ≐ eqb (rem m r) zero * eqb (rem (monus p (succ zero)) r) zero * phi r :=
      ((congrMul (congrMul (.eqRefl _) he) (.eqRefl _)).eqTrans
        (congrMul (Common.mul_one_right _) (.eqRefl _))).eqSymm
    exact congrAp2 powF hx hb

/-! ## Rows: `layerOneB(p, m) = Π_{r ≤ m} T(p, r, m)` -/

theorem row_nonprime {p m : PTm k} (hs : Γ ⊢[PRAAx] sg (ap1 primeCode p) ≐ zero) :
    Γ ⊢[PRAAx] ap2 (prodF (rowB layerT)) (succ m) (pairT p m) ≐ inst2 layerOneB p m := by
  rw [inst2_layerOneB]
  refine .eqTrans ?_ ((congrAdd (.eqRefl _) (mul_eq_zero_of_left hs)).eqTrans (add_zero _)).eqSymm
  refine (prod_congr_bounded (rowB layerT) (one : PTm 2) (pairT p m) (pairT p m) (succ m)
    (.allI (.impI ?_))).eqTrans (prod_one _ _)
  have e1 : inst2 (one : PTm 2) (var 0 : PTm (k + 1)) (Syn.shift (pairT p m)) = one := by simp [inst2]
  rw [e1, inst2_rowB, shift_pairT p m]
  have hs' : (lt (var 0) (Syn.shift (succ m)) :: Γ.map Fm.shift) ⊢[PRAAx]
      sg (ap1 primeCode (Syn.shift p)) ≐ zero := (shift_bit_zero hs).wk
  exact (congrInst3 layerT (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans (layerT_nonprime hs')

theorem row_prime {p m : PTm k} (hs : Γ ⊢[PRAAx] sg (ap1 primeCode p) ≐ succ zero)
    (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] ap2 (prodF (rowB layerT)) (succ m) (pairT p m) ≐ inst2 layerOneB p m := by
  have hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p) := one_le_of_sg hs
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two (Prf.andE₁ (prime_of_test hpc))
  -- Step 2: the factors are powers of `p` (`prod_pw_of`).
  have eS : Syn.shift (pairT m (monus p (succ zero))) = pairT (Syn.shift m) (monus (Syn.shift p) (succ zero)) := by
    simp only [shift_pairT, sh_monus, shift_succ'', shf_zero]
  have hpow : Γ ⊢[PRAAx] ap2 (prodF (rowB layerT)) (succ m) (pairT p m) ≐
      pw p (ap2 (sumF GcdPhiSum.gB) (succ m) (pairT m (monus p (succ zero)))) := by
    refine prod_pw_of (rowB layerT) GcdPhiSum.gB (N := succ m) (c := p) (x := pairT p m)
      (y := pairT m (monus p (succ zero))) (.allI (.impI ?_))
    rw [inst2_rowB, shift_pairT p m, eS]
    have hs' : (lt (var 0) (Syn.shift (succ m)) :: Γ.map Fm.shift) ⊢[PRAAx]
        sg (ap1 primeCode (Syn.shift p)) ≐ succ zero := (shift_bit_one hs).wk
    have hp' : (lt (var 0) (Syn.shift (succ m)) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
      (Order.shift_one_le hp).wk
    exact (congrInst3 layerT (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans (layerT_prime hs' hp')
  -- Step 1: the exponent is `gcd(m, p − 1)`.
  have hg := GcdPhiSum.gcd_phi_sum (e := monus p (succ zero)) (Common.pos_of_one_le hm) (le_refl m)
  have hpos : Γ ⊢[PRAAx] le (succ zero) (pw p (gcd m (monus p (succ zero)))) := pw_one_le hp _
  have e := eq_add_of_le hpos
  rw [inst2_layerOneB]
  exact hpow.eqTrans ((congrAp2 powF hg (.eqRefl p)).eqTrans
    (e.eqTrans (congrAdd (.eqRefl _) ((one_mul _).eqSymm.eqTrans (congrMul hs.eqSymm (.eqRefl _))))))

/-- Step 3: `layerOneB(p, m) = Π_{r ≤ m} T(p, r, m)` for `m ≥ 1`. -/
theorem layer_row {p m : PTm k} (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] ap2 (prodF (rowB layerT)) (succ m) (pairT p m) ≐ inst2 layerOneB p m :=
  .orE (Common.sg_zero_or_one (ap1 primeCode p)) (row_nonprime Prf.hyp0) (row_prime Prf.hyp0 hm.wk)

/-! ## Columns: `Π_{p ≤ x} T(p, r, m) = ppB(r, ⟨m, x⟩)` -/

/-- Variables: `0 = N`, `1 = r`, `2 = m`. -/
private abbrev colPowF : Fm PTm 3 :=
  ap2 (prodF (colB layerT)) (var 0) (pairT (var 1) (var 2)) ≐
    pw (ap2 (prodF apB) (var 0) (var 1)) (eqb (rem (var 2) (var 1)) zero * phi (var 1))

private theorem col_pow₀ : ([] : List (Fm PTm 3)) ⊢[PRAAx] colPowF := by
  ipra_ind [phi, rem, pw, subst_ap2, subst_pairT, subst_eqb]
  · exact (prod_zero _ _).eqTrans ((congrAp2 powF (.eqRefl _) (prod_zero _ _)).eqTrans (pw_base_one _)).eqSymm
  · have hrow : [colPowF] ⊢[PRAAx] inst2 (colB layerT) (var 0) (pairT (var 1) (var 2)) ≐
        pw (inst2 apB (var 0) (var 1)) (eqb (rem (var 2) (var 1)) zero * phi (var 1)) := by
      rw [inst2_colB]
      exact (congrInst3 layerT (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans (layerT_eq _ _ _)
    exact (prod_succ_inst _ _ _).eqTrans ((congrMul Prf.hyp0 hrow).eqTrans
      ((pw_mul_bases _ _ _).eqSymm.eqTrans (congrAp2 powF (.eqRefl _) (prod_succ_inst _ _ _).eqSymm)))

/-- Step 4: a power with a constant exponent, `Π_{p<N} apB(p, r)^{[r ∣ m] φ(r)} = P^{[r ∣ m] φ(r)}`. -/
theorem col_pow (N r m : PTm k) :
    Γ ⊢[PRAAx] ap2 (prodF (colB layerT)) N (pairT r m) ≐
      pw (ap2 (prodF apB) N r) (eqb (rem m r) zero * phi r) := by
  have h := inst (Γ := Γ) col_pow₀ (![N, r, m] : Fin 3 → PTm k)
  simp only [colPowF, phi, rem, pw, Fm.subst_eq, subst_ap2, subst_pairT, subst_eqb, PTm.subst_mul,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  exact h

/-- The column of `r` is the factor `ppB(r, ⟨m, x⟩)`. -/
theorem layer_col (r m x : PTm k) :
    Γ ⊢[PRAAx] inst2 (colProdB layerT) r (pairT (succ x) m) ≐ inst2 ppB r (pairT m x) := by
  have hA : Γ ⊢[PRAAx] le (succ zero) (apProd x r) :=
    prod_one_le_bounded apB r (succ x) (.allI (.impI (apB_pos _ _)))
  have hP : Γ ⊢[PRAAx] le (succ zero) (pw (apProd x r) (phi r)) := pw_one_le hA _
  have e := eq_add_of_le hP
  refine (colProdB_at layerT r (succ x) m).eqTrans ((col_pow (succ x) r m).eqTrans
    (.eqTrans ?_ (ppB_at r m x).eqSymm))
  refine .orE (Common.eqb_zero_or_one (rem m r) zero) ?_ ?_
  · -- `r ∤ m`: both sides are `1`.
    have hd : ((eqb (rem m r) zero ≐ zero) :: Γ) ⊢[PRAAx] eqb (rem m r) zero ≐ zero := Prf.hyp0
    exact ((congrAp2 powF (mul_eq_zero_of_left hd) (.eqRefl _)).eqTrans (pw_zero _)).eqTrans
      ((congrAdd (.eqRefl _) (mul_eq_zero_of_left hd)).eqTrans (add_zero _)).eqSymm
  · -- `r ∣ m`: `P^{φ(r)} = 1 + (P^{φ(r)} − 1)`, as `P ≥ 1`.
    have hd : ((eqb (rem m r) zero ≐ one) :: Γ) ⊢[PRAAx] eqb (rem m r) zero ≐ succ zero := Prf.hyp0
    exact (congrAp2 powF ((congrMul hd (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)).eqTrans
      (e.wk.eqTrans (congrAdd (.eqRefl _) ((one_mul _).eqSymm.eqTrans (congrMul hd.eqSymm (.eqRefl _)))))

/-! ## The first layer -/

/-- `F_m(x) = Π_{r ≤ m} [r ∣ m] P(x; r)^{φ(r)}` for `m ≥ 1`. -/
theorem first_layer_phi (m x : PTm k) (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] firstLayer m x ≐ phiProd m x := by
  -- Rows: each factor of the first layer is a product over `r ≤ m`.
  have hrows : Γ ⊢[PRAAx] firstLayer m x ≐ ap2 (prodF (rowProdB layerT)) (succ x) (pairT (succ m) m) := by
    refine prod_congr_bounded layerOneB (rowProdB layerT) m (pairT (succ m) m) (succ x) (.allI (.impI ?_))
    have eS : Syn.shift (pairT (succ m) m) = pairT (succ (Syn.shift m)) (Syn.shift m) := by
      simp only [shift_pairT, shift_succ'']
    rw [eS]
    have hms : (lt (var 0) (Syn.shift (succ x)) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift m) :=
      (Order.shift_one_le hm).wk
    exact (layer_row hms).eqSymm.eqTrans (rowProdB_at layerT (var 0) (succ (Syn.shift m)) (Syn.shift m)).eqSymm
  -- Columns: each column product is the factor `ppB(r, ⟨m, x⟩)`.
  have hcols : Γ ⊢[PRAAx] ap2 (prodF (colProdB layerT)) (succ m) (pairT (succ x) m) ≐ phiProd m x := by
    refine prod_congr_bounded (colProdB layerT) ppB (pairT (succ x) m) (pairT m x) (succ m) (.allI (.impI ?_))
    have eS : Syn.shift (pairT (succ x) m) = pairT (succ (Syn.shift x)) (Syn.shift m) := by
      simp only [shift_pairT, shift_succ'']
    rw [eS, shift_pairT m x]
    exact layer_col _ _ _
  exact hrows.eqTrans ((prod_fubini layerT (succ x) (succ m) m).eqTrans hcols)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
