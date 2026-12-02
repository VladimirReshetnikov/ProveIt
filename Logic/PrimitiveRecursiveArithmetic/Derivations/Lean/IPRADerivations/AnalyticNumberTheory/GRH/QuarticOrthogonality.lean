import IPRADerivations.AnalyticNumberTheory.GRH.QuarticCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.CrtTwist
import IPRADerivations.DiophantineNumberTheory.GaussLemma
import IPRADerivations.Foundations.BoundedReflection

/-!
# GRH in iPRA, step 75: the four classes of the quartic character are equal

Step 74 (`GRH/QuarticCharacter`) builds the quartic residue character modulo a prime `p = 4m + 1`
(`p = qchP m`, parameter `m`) as four bits `c₀ … c₃` (`quartC0 … quartC3`), `c_k(c) = 1` when `c` is a
unit with `r(c) = c^m mod p = w_k` (`w₀ = 1`, `w₁ = j`, `w₂ = p − 1`, `w₃ = p − j`). This module proves
orthogonality:

  `Σ_{c<p} c_k(c, m) = m` for `k = 0, 1, 2, 3` (`quart_orth`),

so the real part `c₀ − c₂` and the imaginary part `c₁ − c₃` have mean zero (`quart_mean_re`,
`quart_mean_im`). No roots are counted.

1. **`sum_unit_translate`**: for `q ≥ 2`, a unit `a` and any body `f`,
   `Σ_{c<q} f(a c mod q, u) = Σ_{c<q} f(c, u)`. As in `CrtTwist.crt_transport`, the map
   `c ↦ a c mod q` (`qorMulS`, parameter `⟨a, q⟩`, read through `CrtTwist.fstS`) and the body
   (`CrtTwist.sndS`) share the parameter `⟨⟨a, q⟩, u⟩`, and `SumPhi.sum_permute` applies: the fiber count
   of `j < q` is `Σ_{i<q} [a i mod q = j] = Σ_{i<q} [i = a⁻¹ j mod q] = 1`, by `GroupAlgebra.ga_point_hit`
   at the solution `PowerResidue.res` and `Core/MultiSums.sum2_delta` (`qor_count`).
2. **`quart_shift`**: if the bits of `x` are `(0, 1, 0, 0)` (`χ(x) = i`), then
   `c_{k+1}(x y mod p) = c_k(y)`: each `quart_mul` convolution collapses by `qch_col1`. With step 1
   (`qor_sum_step`), `Σ c₀ = Σ c₁ = Σ c₂ = Σ c₃` (`qor_sums_eq`); the bits of `x` are shifted under the
   bound variable by `ga_sh_inst2`.
3. **`quart_class1_witness`**: the term `qchA m` is a unit below `p` with `r = j`. `quad_orth_neg` gives
   `Σ_{c<p} χm(c) = half p = 2m ≠ 0`, so the bounded-reflection witness `g = qchG m` is a nonresidue
   (`qor_sum_wit`); Euler (`GaussLemma.euler_nr`) gives `r(g)² ≡ g^{2m} ≡ −1`, so `r(g) ∉ {1, p − 1}`
   and `r(g) ∈ {j, p − j}` (`quart_four_cases`, `qor_g_root`). `qchA m` is `g` in the first case and
   `g³ = ((g² mod p) g) mod p` in the second (`r(g³) ≡ (p − j)³ ≡ j`, table `qch_t33`, `qch_t23`), selected by
   the bit `[r(g) = j]`.
4. **`quart_orth`**: pointwise `c₀ + c₁ + c₂ + c₃ = [gcd(c, p) = 1]` (`qor_split_at`: one bit at a unit,
   none at a non-unit), so the four equal sums add up to `φ(p) = p − 1 = 4m` (`GoldbachPhi.phi_prime`);
   cancel `4`.
5. **`quart_mean_re`**, **`quart_mean_im`**: `Σ c₀ = Σ c₂`, `Σ c₁ = Σ c₃`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Target 1: translation by a unit permutes the residues -/

/-- `a · i mod q`, over `0 = i`, `1 = ⟨a, q⟩`. -/
def qorMulS : PTm 2 := rem (fstT (var 1) * var 0) (sndT (var 1))

theorem inst2_qorMulS (i w : PTm k) : inst2 qorMulS i w = rem (fstT w * i) (sndT w) := by
  first
  | (simp only [inst2, qorMulS, rem, subst_ap2, PTm.subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp [inst2, qorMulS]; done)
  | (simp [inst2, qorMulS, rem]; done)

/-- The translated body `f(a i mod q, u)`, read at `(i, ⟨⟨a, q⟩, u⟩)`. -/
def qorTrB (f : PTm 2) : PTm 2 := Permutation.FS (sndS f) (fstS qorMulS)

theorem qor_sig_at (i a q u : PTm k) :
    Γ ⊢[PRAAx] inst2 (fstS qorMulS) i (pairT (pairT a q) u) ≐ rem (a * i) q := by
  rw [inst2_fstS, inst2_qorMulS]
  exact congrAp2 remF (congrMul (ct_ff a q u) (.eqRefl i)) (ct_sf a q u)

/-- The reading of the translated body. -/
theorem qor_tr_at (f : PTm 2) (i a q u : PTm k) :
    Γ ⊢[PRAAx] inst2 (qorTrB f) i (pairT (pairT a q) u) ≐ inst2 f (rem (a * i) q) u := by
  rw [qorTrB, Permutation.inst2_FS, inst2_sndS]
  exact congrInst2 f (qor_sig_at i a q u) (snd_pair (pairT a q) u)

/-- `i ↦ a i mod q` maps into `[0, q)`. -/
theorem qor_range {q : PTm k} (hq1 : Γ ⊢[PRAAx] q ≐ succ (pred q)) (a u : PTm k) :
    Γ ⊢[PRAAx] Permutation.rangeAll (fstS qorMulS) q (pairT (pairT a q) u) := by
  refine .allI ?_
  simp only [shift_pairT]
  exact lt_congr (qor_sig_at (var 0) _ _ _).eqSymm (.eqRefl _)
    (AnalyticNumberTheory.Multiplicative.rem_lt' (Common.pos_shift hq1) _)

theorem qor_inst3_ind (i c x : PTm k) : inst3 indBody i c x = eqb i c := by
  first
  | (simp [inst3]; done)
  | (simp [inst3, indBody]; done)
  | (simp only [inst3, indBody, subst_eqb, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]; done)

/-- The fiber of `j < q` under `i ↦ a i mod q` is the single solution `x₀` of `a x₀ ≡ j`. -/
theorem qor_count {q a j x0 u : PTm k} (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] gcd a q ≐ succ zero)
    (hj : Γ ⊢[PRAAx] lt j q) (hx0lt : Γ ⊢[PRAAx] lt x0 q) (hx0 : Γ ⊢[PRAAx] rem (a * x0) q ≐ rem j q) :
    Γ ⊢[PRAAx] ap3 (sum2F (Permutation.mB (fstS qorMulS))) q j (pairT (pairT a q) u) ≐ one := by
  refine (sum2_congr_bounded (Permutation.mB (fstS qorMulS)) indBody j (pairT (pairT a q) u) x0 u q
    (.allI (.impI ?_))).eqTrans (sum2_delta hx0lt)
  have hx0s : Γ.map Fm.shift ⊢[PRAAx] rem (Syn.shift a * Syn.shift x0) (Syn.shift q) ≐
      rem (Syn.shift j) (Syn.shift q) := by
    simpa only [ga_sh_rem, ga_sh_mul] using Order.shift_eq hx0
  have hit : (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx]
      eqb (rem (var 0 * Syn.shift a) (Syn.shift q)) (Syn.shift j) ≐ eqb (Syn.shift x0) (var 0) :=
    ga_point_hit (AnalyticNumberTheory.Euler.shift_le_two hq).wk (AnalyticNumberTheory.Euler.shift_cop ha).wk
      (Order.shift_lt hj).wk Prf.hyp0 (Order.shift_lt hx0lt).wk hx0s.wk
  rw [Permutation.inst3_mB, qor_inst3_ind]
  simp only [shift_pairT]
  have hs : (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx]
      inst2 (fstS qorMulS) (var 0) (pairT (pairT (Syn.shift a) (Syn.shift q)) (Syn.shift u)) ≐
        rem (var 0 * Syn.shift a) (Syn.shift q) :=
    (qor_sig_at (var 0) (Syn.shift a) (Syn.shift q) (Syn.shift u)).eqTrans
      (congrAp2 remF (mul_comm (Syn.shift a) (var 0)) (.eqRefl (Syn.shift q)))
  exact (Common.congrEqb hs (.eqRefl (Syn.shift j))).eqTrans (hit.eqTrans (ct_eqb_comm _ _))

/-- **Target 1**: `Σ_{c<q} f(a c mod q, u) = Σ_{c<q} f(c, u)` for `q ≥ 2` and a unit `a`. -/
theorem sum_unit_translate (f : PTm 2) {q a u : PTm k} (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] gcd a q ≐ succ zero) :
    Γ ⊢[PRAAx] ap2 (sumF (qorTrB f)) q (pairT (pairT a q) u) ≐ ap2 (sumF f) q u := by
  refine (SumPhi.sum_permute (f := sndS f) (qor_range (Common.pos_of_two_le hq) a u)
    (.allI (.impI ?_))).eqTrans ?_
  · simp only [shift_pairT]
    have hq' : (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx] le two (Syn.shift q) :=
      (AnalyticNumberTheory.Euler.shift_le_two hq).wk
    have ha' : (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx]
        gcd (Syn.shift a) (Syn.shift q) ≐ succ zero :=
      (AnalyticNumberTheory.Euler.shift_cop ha).wk
    exact qor_count hq' ha' Prf.hyp0 (PowerResidue.res_lt (D := Syn.shift a) (b := var 0) hq')
      (PowerResidue.res_spec (b := var 0) hq' ha')
  refine sum_congr_bounded (sndS f) f (pairT (pairT a q) u) u q (.allI (.impI ?_))
  rw [shift_pairT, inst2_sndS]
  exact congrInst2 f (.eqRefl _) (snd_pair _ _)

/-- A pointwise reading `g(a c mod q) = f(c)` below `q` makes the two sums equal. -/
theorem qor_sum_step (f g : PTm 2) {q m a : PTm k} (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] gcd a q ≐ succ zero)
    (h : (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx]
      inst2 g (rem (Syn.shift a * var 0) (Syn.shift q)) (Syn.shift m) ≐ inst2 f (var 0) (Syn.shift m)) :
    Γ ⊢[PRAAx] ap2 (sumF f) q m ≐ ap2 (sumF g) q m := by
  refine (sum_congr_bounded f (qorTrB g) m (pairT (pairT a q) m) q (.allI (.impI ?_))).eqTrans
    (sum_unit_translate g hq ha)
  simp only [shift_pairT]
  exact h.eqSymm.eqTrans (qor_tr_at g (var 0) (Syn.shift a) (Syn.shift q) (Syn.shift m)).eqSymm

/-! ## Target 2: multiplication by a class-1 unit shifts the classes -/

/-- **Target 2**: if `x` has bits `(0, 1, 0, 0)`, then `c_{k+1}(x y mod p) = c_k(y)` (indices mod 4). -/
theorem quart_shift {p m x y : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (h0 : Γ ⊢[PRAAx] inst2 quartC0 x m ≐ zero) (h1 : Γ ⊢[PRAAx] inst2 quartC1 x m ≐ succ zero)
    (h2 : Γ ⊢[PRAAx] inst2 quartC2 x m ≐ zero) (h3 : Γ ⊢[PRAAx] inst2 quartC3 x m ≐ zero) :
    Γ ⊢[PRAAx] (inst2 quartC1 (rem (x * y) p) m ≐ inst2 quartC0 y m) ⋏
      ((inst2 quartC2 (rem (x * y) p) m ≐ inst2 quartC1 y m) ⋏
      ((inst2 quartC3 (rem (x * y) p) m ≐ inst2 quartC2 y m) ⋏
      (inst2 quartC0 (rem (x * y) p) m ≐ inst2 quartC3 y m))) :=
  .andI ((qch_mul_at1 hq hpm).eqTrans (qch_col1 h0 h1 h2 h3))
    (.andI ((qch_mul_at2 hq hpm).eqTrans (qch_col1 h0 h1 h2 h3))
      (.andI ((qch_mul_at3 hq hpm).eqTrans (qch_col1 h0 h1 h2 h3))
        ((qch_mul_at0 hq hpm).eqTrans (qch_col1 h0 h1 h2 h3))))

/-- A unit `x` with `r(x) = j` has bits `(0, 1, 0, 0)`. -/
theorem qor_bits {m x : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m))
    (hu : Γ ⊢[PRAAx] gcd x (qchP m) ≐ succ zero) (hr : Γ ⊢[PRAAx] qchR m x ≐ qchJ m) :
    Γ ⊢[PRAAx] (inst2 quartC0 x m ≐ zero) ⋏ ((inst2 quartC1 x m ≐ succ zero) ⋏
      ((inst2 quartC2 x m ≐ zero) ⋏ (inst2 quartC3 x m ≐ zero))) := by
  simp only [inst2_quartC0, inst2_quartC1, inst2_quartC2, inst2_quartC3]
  exact .andI (qch_bit0 hr (Order.ne_symm (qch_ne01 hq)))
    (.andI (qch_bit1 (eqb_of_eq hu) hr) (.andI (qch_bit0 hr (qch_ne12 hq)) (qch_bit0 hr (qch_ne13 hq))))

/-- The bits of `x`, under one new variable. -/
theorem qor_bits_shift {m x : PTm k} (h0 : Γ ⊢[PRAAx] inst2 quartC0 x m ≐ zero)
    (h1 : Γ ⊢[PRAAx] inst2 quartC1 x m ≐ succ zero) (h2 : Γ ⊢[PRAAx] inst2 quartC2 x m ≐ zero)
    (h3 : Γ ⊢[PRAAx] inst2 quartC3 x m ≐ zero) :
    Γ.map Fm.shift ⊢[PRAAx] (inst2 quartC0 (Syn.shift x) (Syn.shift m) ≐ zero) ⋏
      ((inst2 quartC1 (Syn.shift x) (Syn.shift m) ≐ succ zero) ⋏
      ((inst2 quartC2 (Syn.shift x) (Syn.shift m) ≐ zero) ⋏
      (inst2 quartC3 (Syn.shift x) (Syn.shift m) ≐ zero))) := by
  have s0 : Γ.map Fm.shift ⊢[PRAAx] inst2 quartC0 (Syn.shift x) (Syn.shift m) ≐ zero := by
    simpa only [ga_sh_inst2, qo_shf_zero] using Order.shift_eq h0
  have s1 : Γ.map Fm.shift ⊢[PRAAx] inst2 quartC1 (Syn.shift x) (Syn.shift m) ≐ succ zero := by
    simpa only [ga_sh_inst2, ga_sh_one] using Order.shift_eq h1
  have s2 : Γ.map Fm.shift ⊢[PRAAx] inst2 quartC2 (Syn.shift x) (Syn.shift m) ≐ zero := by
    simpa only [ga_sh_inst2, qo_shf_zero] using Order.shift_eq h2
  have s3 : Γ.map Fm.shift ⊢[PRAAx] inst2 quartC3 (Syn.shift x) (Syn.shift m) ≐ zero := by
    simpa only [ga_sh_inst2, qo_shf_zero] using Order.shift_eq h3
  exact .andI s0 (.andI s1 (.andI s2 s3))

/-- With a class-1 unit `x`: `Σ c₀ = Σ c₁`, `Σ c₁ = Σ c₂`, `Σ c₂ = Σ c₃`. -/
theorem qor_sums_eq {p m x : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (hu : Γ ⊢[PRAAx] gcd x (qchP m) ≐ succ zero) (hr : Γ ⊢[PRAAx] qchR m x ≐ qchJ m) :
    Γ ⊢[PRAAx] (ap2 (sumF quartC0) p m ≐ ap2 (sumF quartC1) p m) ⋏
      ((ap2 (sumF quartC1) p m ≐ ap2 (sumF quartC2) p m) ⋏
      (ap2 (sumF quartC2) p m ≐ ap2 (sumF quartC3) p m)) := by
  have hq : Γ ⊢[PRAAx] Primes.prime (qchP m) := AnalyticNumberTheory.Valuation.prime_congr hpm hp
  have hp2 : Γ ⊢[PRAAx] le two p := AnalyticNumberTheory.Mobius.prime_two hp
  have hux : Γ ⊢[PRAAx] gcd x p ≐ succ zero :=
    (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl x) hpm).eqTrans hu
  have b := qor_bits hq hu hr
  have sb := qor_bits_shift b.andE₁ b.andE₂.andE₁ b.andE₂.andE₂.andE₁ b.andE₂.andE₂.andE₂
  have hpm' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift p ≐ qchP (Syn.shift m) := qch_shift_pm hpm
  have hq' : Γ.map Fm.shift ⊢[PRAAx] Primes.prime (qchP (Syn.shift m)) :=
    AnalyticNumberTheory.Valuation.prime_congr hpm' (AnalyticNumberTheory.Fermat.prime_shift hp)
  have sh := quart_shift (Γ := lt (var 0) (Syn.shift p) :: Γ.map Fm.shift) (y := var 0) hq'.wk hpm'.wk
    sb.andE₁.wk sb.andE₂.andE₁.wk sb.andE₂.andE₂.andE₁.wk sb.andE₂.andE₂.andE₂.wk
  exact .andI (qor_sum_step quartC0 quartC1 hp2 hux sh.andE₁)
    (.andI (qor_sum_step quartC1 quartC2 hp2 hux sh.andE₂.andE₁)
      (qor_sum_step quartC2 quartC3 hp2 hux sh.andE₂.andE₂.andE₁))

/-! ## Target 3: a unit of class 1 -/

theorem qor_sh_exB (f : PTm 2) (N x : PTm k) :
    Syn.shift (Foundations.BoundedReflection.exB f N x) =
      Foundations.BoundedReflection.exB f (Syn.shift N) (Syn.shift x) := by
  first
  | (simp only [Foundations.BoundedReflection.exB, Foundations.BoundedReflection.allB, Syn.shift, subst_ap2,
      PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]; done)
  | (simp only [Foundations.BoundedReflection.exB, Foundations.BoundedReflection.allB, one, Syn.shift,
      subst_ap2, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]; done)
  | (simp [Syn.shift, Foundations.BoundedReflection.exB, Foundations.BoundedReflection.allB]; done)
  | (simp [Syn.shift]; done)

/-- A bounded sum that is not `0` has a nonzero term at the bounded-reflection witness `wit f N x`. -/
theorem qor_sum_wit (f : PTm 2) {N x : PTm k} (h : Γ ⊢[PRAAx] neg (ap2 (sumF f) N x ≐ zero)) :
    Γ ⊢[PRAAx] lt (Foundations.BoundedReflection.wit f N x) N ⋏
      neg (inst2 f (Foundations.BoundedReflection.wit f N x) x ≐ zero) := by
  refine .orE (Foundations.BoundedReflection.ex_cases f N x) ?_
    (Foundations.BoundedReflection.ex_elim f Prf.hyp0)
  let Δ : List (Fm PTm k) := (Foundations.BoundedReflection.exB f N x ≐ zero) :: Γ
  have hz : Δ ⊢[PRAAx] Foundations.BoundedReflection.exB f N x ≐ zero := Prf.hyp0
  have hz' : Δ.map Fm.shift ⊢[PRAAx]
      Foundations.BoundedReflection.exB f (Syn.shift N) (Syn.shift x) ≐ zero := by
    simpa only [qor_sh_exB, qo_shf_zero] using Order.shift_eq hz
  have z : Δ ⊢[PRAAx] ap2 (sumF f) N x ≐ zero :=
    sum_zero_of_bounded f x N (.allI (.impI (Foundations.BoundedReflection.ex_none f hz'.wk Prf.hyp0)))
  exact .botE _ (.impE h.wk z)

/-- `p = 4m + 1` is odd. -/
theorem qor_odd (m : PTm k) : Γ ⊢[PRAAx] par (qchP m) ≐ one :=
  (congrAp1 parF (qch_hP m)).eqTrans (par_double_succ (two * m))

/-- `half p = 2m`. -/
theorem qor_half (m : PTm k) : Γ ⊢[PRAAx] half (qchP m) ≐ two * m :=
  Common.two_mul_cancel (add_right_cancel ((odd_of (qor_odd m)).eqSymm.eqTrans (qch_hP m)))

/-- `Σ_{c<p} χm(c) = half p ≠ 0`, since `p ≠ 1`. -/
theorem qor_quadM_pos {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] neg (ap2 (sumF quadM) (qchP m) (qchP m) ≐ zero) := by
  have hsum : Γ ⊢[PRAAx] ap2 (sumF quadM) (qchP m) (qchP m) ≐ half (qchP m) := quad_orth_neg hq (qor_odd m)
  refine .impI ?_
  let Δ : List (Fm PTm k) := (ap2 (sumF quadM) (qchP m) (qchP m) ≐ zero) :: Γ
  have h0 : Δ ⊢[PRAAx] half (qchP m) ≐ zero := hsum.wk.eqSymm.eqTrans Prf.hyp0
  have hO : Δ ⊢[PRAAx] qchP m ≐ two * half (qchP m) + one := odd_of (qor_odd m)
  have e1 : Δ ⊢[PRAAx] two * half (qchP m) ≐ zero := (congrMul (.eqRefl two) h0).eqTrans (mul_zero two)
  have e : Δ ⊢[PRAAx] qchP m ≐ one := hO.eqTrans ((congrAdd e1 (.eqRefl one)).eqTrans (zero_add one))
  exact lt_irrefl (succ zero) _ (lt_congr (.eqRefl (succ zero)) e (qch_lt_one hq.wk))

/-- A nonzero `χm(g)` makes `g` a unit. -/
theorem qor_nr_unit {g P : PTm k} (hnz : Γ ⊢[PRAAx] neg (inst2 quadM g P ≐ zero)) :
    Γ ⊢[PRAAx] gcd g P ≐ succ zero := by
  refine .orE (Common.eqb_zero_or_one (gcd g P) (succ zero)) ?_ (Common.eq_of_eqb Prf.hyp0)
  have z : ((eqb (gcd g P) (succ zero) ≐ zero) :: Γ) ⊢[PRAAx] inst2 quadM g P ≐ zero := by
    rw [inst2_quadM]
    exact mul_eq_zero_of_left Prf.hyp0
  exact .botE _ (.impE hnz.wk z)

/-- A nonzero `χm(g)` makes `g` a nonresidue. -/
theorem qor_nr_rb {g P : PTm k} (hnz : Γ ⊢[PRAAx] neg (inst2 quadM g P ≐ zero)) :
    Γ ⊢[PRAAx] DiophantineNumberTheory.GaussLemma.rb P g ≐ zero := by
  refine .orE (qc_rb_cases P g) Prf.hyp0 ?_
  have z : ((DiophantineNumberTheory.GaussLemma.rb P g ≐ succ zero) :: Γ) ⊢[PRAAx]
      inst2 quadM g P ≐ zero := by
    rw [inst2_quadM]
    exact mul_eq_zero_of_right ((congrMonus (.eqRefl (succ zero)) Prf.hyp0).eqTrans (monus_self (succ zero)))
  exact .botE _ (.impE hnz.wk z)

/-- The nonresidue `g`: the least `c < p` with `χm(c) ≠ 0`. -/
abbrev qchG (m : PTm k) : PTm k := Foundations.BoundedReflection.wit quadM (qchP m) (qchP m)

/-- `g³ mod p`, computed as `((g² mod p) · g) mod p`. -/
abbrev qchG3 (m : PTm k) : PTm k := rem (rem (qchG m * qchG m) (qchP m) * qchG m) (qchP m)

/-- The class-1 witness: `g` if `r(g) = j`, otherwise `g³ mod p`. -/
abbrev qchA (m : PTm k) : PTm k :=
  eqb (qchR m (qchG m)) (qchJ m) * qchG m + monus (succ zero) (eqb (qchR m (qchG m)) (qchJ m)) * qchG3 m

/-- `g < p` is a unit with `r(g)² ≡ −1`. -/
theorem qor_g_facts {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] lt (qchG m) (qchP m) ⋏ ((gcd (qchG m) (qchP m) ≐ succ zero) ⋏
      (rem (qchR m (qchG m) * qchR m (qchG m)) (qchP m) ≐ pred (qchP m))) := by
  have hM : Γ ⊢[PRAAx] qchP m ≐ succ (pred (qchP m)) := qch_hM hq
  have w := qor_sum_wit quadM (qor_quadM_pos hq)
  have hlt : Γ ⊢[PRAAx] lt (qchG m) (qchP m) := w.andE₁
  have hnz : Γ ⊢[PRAAx] neg (inst2 quadM (qchG m) (qchP m) ≐ zero) := w.andE₂
  have hu : Γ ⊢[PRAAx] gcd (qchG m) (qchP m) ≐ succ zero := qor_nr_unit hnz
  have hr : Γ ⊢[PRAAx] DiophantineNumberTheory.GaussLemma.rb (qchP m) (qchG m) ≐ zero := qor_nr_rb hnz
  have e : Γ ⊢[PRAAx] rem (pw (qchG m) (half (qchP m))) (qchP m) ≐ pred (qchP m) :=
    DiophantineNumberTheory.GaussLemma.euler_nr hq (qor_odd m)
      (AnalyticNumberTheory.Euler.cop_comm (qch_two hq) hu) hu hr
  have e2 : Γ ⊢[PRAAx] pw (qchG m) m * pw (qchG m) m ≐ pw (qchG m) (half (qchP m)) :=
    (Common.pw_double (qchG m) m).eqSymm.eqTrans (congrAp2 powF (qor_half m).eqSymm (.eqRefl (qchG m)))
  have e3 : Γ ⊢[PRAAx] rem (qchR m (qchG m) * qchR m (qchG m)) (qchP m) ≐
      rem (pw (qchG m) (half (qchP m))) (qchP m) :=
    (rem_mul_rems (pw (qchG m) m) (pw (qchG m) m) hM).eqSymm.eqTrans (congrAp2 remF e2 (.eqRefl (qchP m)))
  exact .andI hlt (.andI hu (e3.eqTrans e))

/-- `r(g) = w` with `w² ≡ 1` contradicts `r(g)² ≡ −1`. -/
theorem qor_not_real {m g w : PTm k} (φ : Fm PTm k) (hq : Γ ⊢[PRAAx] Primes.prime (qchP m))
    (hsq : Γ ⊢[PRAAx] rem (qchR m g * qchR m g) (qchP m) ≐ pred (qchP m))
    (hw : Γ ⊢[PRAAx] rem (w * w) (qchP m) ≐ succ zero) (h : Γ ⊢[PRAAx] qchR m g ≐ w) : Γ ⊢[PRAAx] φ := by
  have e1 : Γ ⊢[PRAAx] rem (qchR m g * qchR m g) (qchP m) ≐ rem (w * w) (qchP m) :=
    congrAp2 remF (congrMul h h) (.eqRefl (qchP m))
  have e2 : Γ ⊢[PRAAx] pred (qchP m) ≐ succ zero := (hsq.eqSymm.eqTrans e1).eqTrans hw
  have e3 : Γ ⊢[PRAAx] qchP m ≐ succ (succ zero) := (qch_hM hq).eqTrans (congrSucc e2)
  exact lt_irrefl two φ (lt_congr (.eqRefl two) e3 (qch_lt_two hq))

/-- `r(g) ∈ {j, p − j}` for a unit `g` with `r(g)² ≡ −1`. -/
theorem qor_g_root {m g : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m))
    (hu : Γ ⊢[PRAAx] gcd g (qchP m) ≐ succ zero)
    (hsq : Γ ⊢[PRAAx] rem (qchR m g * qchR m g) (qchP m) ≐ pred (qchP m)) :
    Γ ⊢[PRAAx] (qchR m g ≐ qchJ m) ⋎ (qchR m g ≐ qchW3 m) := by
  refine .orE (quart_four_cases hq hu) ?_ (.orI₂ Prf.hyp0)
  refine .orE Prf.hyp0 ?_ (qor_not_real _ hq.wk.wk hsq.wk.wk (qch_t22 hq.wk.wk) Prf.hyp0)
  exact .orE Prf.hyp0
    (qor_not_real _ hq.wk.wk.wk hsq.wk.wk.wk (qch_t0 hq.wk.wk.wk (qch_lt_one hq.wk.wk.wk)) Prf.hyp0)
    (.orI₁ Prf.hyp0)

/-- The witness properties transfer along `a = b`. -/
theorem qor_transfer {m a b : PTm k} (e : Γ ⊢[PRAAx] a ≐ b) (hlt : Γ ⊢[PRAAx] lt b (qchP m))
    (hu : Γ ⊢[PRAAx] gcd b (qchP m) ≐ succ zero) (hr : Γ ⊢[PRAAx] qchR m b ≐ qchJ m) :
    Γ ⊢[PRAAx] lt a (qchP m) ⋏ ((gcd a (qchP m) ≐ succ zero) ⋏ (qchR m a ≐ qchJ m)) :=
  .andI (lt_congr e.eqSymm (.eqRefl _) hlt)
    (.andI ((DiophantineNumberTheory.QuarticStep.congrGcd e (.eqRefl (qchP m))).eqTrans hu)
      ((congrAp2 remF (congrAp2 powF (.eqRefl m) e) (.eqRefl (qchP m))).eqTrans hr))

/-- Case `r(g) = j`: `qchA m = g`. -/
theorem qor_wit_j {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m))
    (h : Γ ⊢[PRAAx] qchR m (qchG m) ≐ qchJ m) :
    Γ ⊢[PRAAx] lt (qchA m) (qchP m) ⋏ ((gcd (qchA m) (qchP m) ≐ succ zero) ⋏ (qchR m (qchA m) ≐ qchJ m)) := by
  have f := qor_g_facts hq
  have he : Γ ⊢[PRAAx] eqb (qchR m (qchG m)) (qchJ m) ≐ succ zero := eqb_of_eq h
  have hc : Γ ⊢[PRAAx] monus (succ zero) (eqb (qchR m (qchG m)) (qchJ m)) ≐ zero :=
    (congrMonus (.eqRefl (succ zero)) he).eqTrans (monus_self (succ zero))
  have eA : Γ ⊢[PRAAx] qchA m ≐ qchG m :=
    (congrAdd (mul_eq_of_left_one he) (mul_eq_zero_of_left hc)).eqTrans (add_zero (qchG m))
  exact qor_transfer eA f.andE₁ f.andE₂.andE₁ h

/-- Case `r(g) = p − j`: `qchA m = g³ mod p` with `r(g³) ≡ (p − j)³ ≡ j`. -/
theorem qor_wit_3 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m))
    (h : Γ ⊢[PRAAx] qchR m (qchG m) ≐ qchW3 m) :
    Γ ⊢[PRAAx] lt (qchA m) (qchP m) ⋏ ((gcd (qchA m) (qchP m) ≐ succ zero) ⋏ (qchR m (qchA m) ≐ qchJ m)) := by
  have f := qor_g_facts hq
  have hM : Γ ⊢[PRAAx] qchP m ≐ succ (pred (qchP m)) := qch_hM hq
  have hu : Γ ⊢[PRAAx] gcd (qchG m) (qchP m) ≐ succ zero := f.andE₂.andE₁
  have hne : Γ ⊢[PRAAx] neg (qchR m (qchG m) ≐ qchJ m) :=
    .impI (.impE (qch_ne13 hq).wk (Prf.hyp0.eqSymm.eqTrans h.wk))
  have hz : Γ ⊢[PRAAx] eqb (qchR m (qchG m)) (qchJ m) ≐ zero := eqb_of_ne hne
  have hc : Γ ⊢[PRAAx] monus (succ zero) (eqb (qchR m (qchG m)) (qchJ m)) ≐ succ zero :=
    (congrMonus (.eqRefl (succ zero)) hz).eqTrans (monus_zero (succ zero))
  have eA : Γ ⊢[PRAAx] qchA m ≐ qchG3 m :=
    (congrAdd (mul_eq_zero_of_left hz) (mul_eq_of_left_one hc)).eqTrans (zero_add (qchG3 m))
  have lt3 : Γ ⊢[PRAAx] lt (qchG3 m) (qchP m) := AnalyticNumberTheory.Multiplicative.rem_lt' hM _
  have u3 : Γ ⊢[PRAAx] gcd (qchG3 m) (qchP m) ≐ succ zero := qc_unit_mul hM (qc_unit_mul hM hu hu) hu
  have r2 : Γ ⊢[PRAAx] qchR m (rem (qchG m * qchG m) (qchP m)) ≐ qchW2 m :=
    (qch_r_mul hq (.eqRefl (qchP m))).eqTrans
      ((congrAp2 remF (congrMul h h) (.eqRefl (qchP m))).eqTrans (qch_t33 hq))
  have r3 : Γ ⊢[PRAAx] qchR m (qchG3 m) ≐ qchJ m :=
    (qch_r_mul hq (.eqRefl (qchP m))).eqTrans
      ((congrAp2 remF (congrMul r2 h) (.eqRefl (qchP m))).eqTrans (qch_t23 hq))
  exact qor_transfer eA lt3 u3 r3

/-- **Target 3**: `qchA m < p` is a unit with `r(qchA m) = j`. -/
theorem quart_class1_witness {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] lt (qchA m) (qchP m) ⋏ ((gcd (qchA m) (qchP m) ≐ succ zero) ⋏ (qchR m (qchA m) ≐ qchJ m)) := by
  have f := qor_g_facts hq
  exact .orE (qor_g_root hq f.andE₂.andE₁ f.andE₂.andE₂) (qor_wit_j hq.wk Prf.hyp0) (qor_wit_3 hq.wk Prf.hyp0)

/-- `c₁(qchA m) = 1`. -/
theorem quart_class1_one {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] inst2 quartC1 (qchA m) m ≐ succ zero := by
  have w := quart_class1_witness hq
  exact (qor_bits hq w.andE₂.andE₁ w.andE₂.andE₂).andE₂.andE₁

/-! ## Target 4: orthogonality -/

/-- The four bits add up to the unit bit when exactly one value is taken at a unit. -/
theorem qor_one4 {X0 X1 X2 X3 d0 d1 d2 d3 u : PTm k} (h0 : Γ ⊢[PRAAx] X0 ≐ d0) (h1 : Γ ⊢[PRAAx] X1 ≐ d1)
    (h2 : Γ ⊢[PRAAx] X2 ≐ d2) (h3 : Γ ⊢[PRAAx] X3 ≐ d3) (hu : Γ ⊢[PRAAx] u ≐ succ zero)
    (hd : Γ ⊢[PRAAx] d0 + d1 + d2 + d3 ≐ succ zero) :
    Γ ⊢[PRAAx] X0 + X1 + X2 + X3 ≐ u :=
  ((congrAdd (congrAdd (congrAdd h0 h1) h2) h3).eqTrans hd).eqTrans hu.eqSymm

/-- `u [r = W₀] + u [r = W₁] + u [r = W₂] + u [r = W₃] = u` for a bit `u` and distinct `W_i` taken at
`u = 1`. -/
theorem qor_split_gen {u r W0 W1 W2 W3 : PTm k} (hux : Γ ⊢[PRAAx] (u ≐ zero) ⋎ (u ≐ succ zero))
    (hc : Γ ⊢[PRAAx] (u ≐ succ zero) ⟶ ((((r ≐ W0) ⋎ (r ≐ W1)) ⋎ (r ≐ W2)) ⋎ (r ≐ W3)))
    (n01 : Γ ⊢[PRAAx] neg (W0 ≐ W1)) (n02 : Γ ⊢[PRAAx] neg (W0 ≐ W2)) (n03 : Γ ⊢[PRAAx] neg (W0 ≐ W3))
    (n12 : Γ ⊢[PRAAx] neg (W1 ≐ W2)) (n13 : Γ ⊢[PRAAx] neg (W1 ≐ W3)) (n23 : Γ ⊢[PRAAx] neg (W2 ≐ W3)) :
    Γ ⊢[PRAAx] u * eqb r W0 + u * eqb r W1 + u * eqb r W2 + u * eqb r W3 ≐ u := by
  refine .orE hux ?_ ?_
  · have h0 : ((u ≐ zero) :: Γ) ⊢[PRAAx] u ≐ zero := Prf.hyp0
    exact (qch_sum_zero h0).eqTrans h0.eqSymm
  · let Δ : List (Fm PTm k) := (u ≐ succ zero) :: Γ
    have h1 : Δ ⊢[PRAAx] u ≐ succ zero := Prf.hyp0
    have m01 : Δ ⊢[PRAAx] neg (W0 ≐ W1) := n01.wk
    have m02 : Δ ⊢[PRAAx] neg (W0 ≐ W2) := n02.wk
    have m03 : Δ ⊢[PRAAx] neg (W0 ≐ W3) := n03.wk
    have m12 : Δ ⊢[PRAAx] neg (W1 ≐ W2) := n12.wk
    have m13 : Δ ⊢[PRAAx] neg (W1 ≐ W3) := n13.wk
    have m23 : Δ ⊢[PRAAx] neg (W2 ≐ W3) := n23.wk
    refine .orE (.impE hc.wk h1) ?_ ?_
    · refine .orE Prf.hyp0 ?_ ?_
      · refine .orE Prf.hyp0 ?_ ?_
        · exact qor_one4 (qch_bit1 h1.wk.wk.wk Prf.hyp0) (qch_bit0 Prf.hyp0 m01.wk.wk.wk)
            (qch_bit0 Prf.hyp0 m02.wk.wk.wk) (qch_bit0 Prf.hyp0 m03.wk.wk.wk) h1.wk.wk.wk (by ipra_lc)
        · exact qor_one4 (qch_bit0 Prf.hyp0 (Order.ne_symm m01.wk.wk.wk)) (qch_bit1 h1.wk.wk.wk Prf.hyp0)
            (qch_bit0 Prf.hyp0 m12.wk.wk.wk) (qch_bit0 Prf.hyp0 m13.wk.wk.wk) h1.wk.wk.wk (by ipra_lc)
      · exact qor_one4 (qch_bit0 Prf.hyp0 (Order.ne_symm m02.wk.wk))
          (qch_bit0 Prf.hyp0 (Order.ne_symm m12.wk.wk)) (qch_bit1 h1.wk.wk Prf.hyp0)
          (qch_bit0 Prf.hyp0 m23.wk.wk) h1.wk.wk (by ipra_lc)
    · exact qor_one4 (qch_bit0 Prf.hyp0 (Order.ne_symm m03.wk)) (qch_bit0 Prf.hyp0 (Order.ne_symm m13.wk))
        (qch_bit0 Prf.hyp0 (Order.ne_symm m23.wk)) (qch_bit1 h1.wk Prf.hyp0) h1.wk (by ipra_lc)

/-- Pointwise: `c₀ + c₁ + c₂ + c₃ = [gcd(c, p) = 1]`. -/
theorem qor_split_at {m c : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] inst2 quartC0 c m + inst2 quartC1 c m + inst2 quartC2 c m + inst2 quartC3 c m ≐ qchU m c := by
  simp only [inst2_quartC0, inst2_quartC1, inst2_quartC2, inst2_quartC3]
  exact qor_split_gen (Common.eqb_zero_or_one _ _) (.impI (quart_four_cases hq.wk (Common.eq_of_eqb Prf.hyp0)))
    (qch_ne01 hq) (qch_ne02 hq) (qch_ne03 hq) (qch_ne12 hq) (qch_ne13 hq) (qch_ne23 hq)

/-- The sum of the four bodies is the sum of the four sums. -/
theorem qor_sum4 (p m : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (addBody (addBody (addBody quartC0 quartC1) quartC2) quartC3)) p m ≐
      ap2 (sumF quartC0) p m + ap2 (sumF quartC1) p m + ap2 (sumF quartC2) p m + ap2 (sumF quartC3) p m :=
  (sum_add _ quartC3 p m).eqTrans (congrAdd ((sum_add _ quartC2 p m).eqTrans
    (congrAdd (sum_add quartC0 quartC1 p m) (.eqRefl _))) (.eqRefl _))

/-- The four bodies add up to the units: their sum is `φ(p)`. -/
theorem qor_sum_units {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] ap2 (sumF (addBody (addBody (addBody quartC0 quartC1) quartC2) quartC3)) p m ≐
      AnalyticNumberTheory.Totient.phi p := by
  have hpm' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift p ≐ qchP (Syn.shift m) := qch_shift_pm hpm
  have hq' : Γ.map Fm.shift ⊢[PRAAx] Primes.prime (qchP (Syn.shift m)) :=
    AnalyticNumberTheory.Valuation.prime_congr hpm' (AnalyticNumberTheory.Fermat.prime_shift hp)
  refine sum_congr_bounded _ AnalyticNumberTheory.Totient.totBody m p p (.allI (.impI ?_))
  simp only [inst2_addBody, AnalyticNumberTheory.Totient.inst2_tot]
  exact (qor_split_at hq'.wk).eqTrans (Common.congrEqb
    (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl (var 0)) hpm'.wk.eqSymm) (.eqRefl (succ zero)))

/-- **Target 4**: `Σ_{c<p} c_k(c, m) = m` for `k = 0, 1, 2, 3`, for a prime `p = 4m + 1`. -/
theorem quart_orth {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] (ap2 (sumF quartC0) p m ≐ m) ⋏ ((ap2 (sumF quartC1) p m ≐ m) ⋏
      ((ap2 (sumF quartC2) p m ≐ m) ⋏ (ap2 (sumF quartC3) p m ≐ m))) := by
  have hq : Γ ⊢[PRAAx] Primes.prime (qchP m) := AnalyticNumberTheory.Valuation.prime_congr hpm hp
  have w := quart_class1_witness hq
  have es := qor_sums_eq hp hpm w.andE₂.andE₁ w.andE₂.andE₂
  have e01 : Γ ⊢[PRAAx] ap2 (sumF quartC0) p m ≐ ap2 (sumF quartC1) p m := es.andE₁
  have e12 : Γ ⊢[PRAAx] ap2 (sumF quartC1) p m ≐ ap2 (sumF quartC2) p m := es.andE₂.andE₁
  have e23 : Γ ⊢[PRAAx] ap2 (sumF quartC2) p m ≐ ap2 (sumF quartC3) p m := es.andE₂.andE₂
  have eT : Γ ⊢[PRAAx] ap2 (sumF quartC0) p m + ap2 (sumF quartC1) p m + ap2 (sumF quartC2) p m +
      ap2 (sumF quartC3) p m ≐ AnalyticNumberTheory.Totient.phi p :=
    (qor_sum4 p m).eqSymm.eqTrans (qor_sum_units hp hpm)
  have eP : Γ ⊢[PRAAx] AnalyticNumberTheory.Totient.phi p + one ≐ p := AnalyticNumberTheory.GoldbachPhi.phi_prime hp
  have hpm2 : Γ ⊢[PRAAx] p ≐ succ (two * (two * m)) := hpm
  have e4 : Γ ⊢[PRAAx] two * (two * ap2 (sumF quartC0) p m) ≐ two * (two * m) := by
    ipra_lc natEq eT + natEq eP + natEq hpm2 + 3 * natEq e01 + 2 * natEq e12 + natEq e23
  have h0 : Γ ⊢[PRAAx] ap2 (sumF quartC0) p m ≐ m := Common.two_mul_cancel (Common.two_mul_cancel e4)
  have h1 : Γ ⊢[PRAAx] ap2 (sumF quartC1) p m ≐ m := e01.eqSymm.eqTrans h0
  have h2 : Γ ⊢[PRAAx] ap2 (sumF quartC2) p m ≐ m := e12.eqSymm.eqTrans h1
  have h3 : Γ ⊢[PRAAx] ap2 (sumF quartC3) p m ≐ m := e23.eqSymm.eqTrans h2
  exact .andI h0 (.andI h1 (.andI h2 h3))

/-! ## Target 5: the real and imaginary parts have mean zero -/

/-- **Target 5**, real part: `Σ_{c<p} c₀(c) = Σ_{c<p} c₂(c)`. -/
theorem quart_mean_re {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] ap2 (sumF quartC0) p m ≐ ap2 (sumF quartC2) p m := by
  have o := quart_orth hp hpm
  exact o.andE₁.eqTrans o.andE₂.andE₂.andE₁.eqSymm

/-- **Target 5**, imaginary part: `Σ_{c<p} c₁(c) = Σ_{c<p} c₃(c)`. -/
theorem quart_mean_im {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] ap2 (sumF quartC1) p m ≐ ap2 (sumF quartC3) p m := by
  have o := quart_orth hp hpm
  exact o.andE₂.andE₁.eqTrans o.andE₂.andE₂.andE₂.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
