import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.CertificateTest

/-!
# GRH in iPRA, step 73: evaluation at a quartic character and the Gaussian certificate

`GRH/Characters/Arithmetic/GroupAlgebraEval` and `GRH/Certificates/Reports/CertificateTest` prove the group inequality of the formal chapter
`dsk:group-algebra` and its residual test for **real** characters. The chapter adds: "For Gaussian
rationals an upper bound from sums of absolute real and imaginary parts can replace the norms." This
module carries that out for **quartic** characters, whose values lie in `{0, ±1, ±i}`. The size used is
`|z|₁ = |Re z| + |Im z|`, which is submultiplicative on `ℤ[i]`; `|χ(g)|₁ ≤ 1`, so the certificate
inequality holds verbatim with `|·|₁` in place of `|·|`. General complex characters are not covered.

**Characters** (the shared interface of steps 73 and 74). A quartic character modulo `q` is four
bodies `c₀, c₁, c₂, c₃ : PTm 2` read at `(c, t)`; `c_k(c) = 1` means `χ(c) = i^k`, and all four vanish
where `χ(c) = 0`. The hypotheses, verbatim in every statement below: `hm0 … hm3` (multiplicativity,
`c_k(x y mod q) = Σ_{a+b≡k} c_a(x) c_b(y)` for `x, y < q`, the pairs ordered by `a`), `hb`
(`c₀ + c₁ + c₂ + c₃ ≤ 1` below `q`), `h10 … h13` (`χ(1 mod q) = 1`).

**Gaussian values.** A quadruple `(z₀, z₁, z₂, z₃)` of naturals stands for `Σ z_k i^k`; its real part is
`z₀ − z₂`, its imaginary part `z₁ − z₃`, and `gnorm z₀ z₁ z₂ z₃ = |z₀ − z₂| + |z₁ − z₃|` is `|·|₁`.

**Evaluation.** A signed element `F = (f⁺, f⁻)` (parameter `u`) is evaluated at `χ` as the quadruple

    E_k(F) = Σ_{c<q} (f⁺(c, u) c_k(c, t) + f⁻(c, u) c_{k+2}(c, t))       (indices mod 4),

the negative part entering with `i² = −1`. No new body is defined: `E_k(F)` is `GroupAlgebraEval.evP`
at the pair `(c_k, c_{k+2})`, i.e. `evP f⁺ f⁻ c_k c_{k+2} q u t`, and `E_{k+2}(F)` is `evM` at the same
pair (the two `abbrev`s agree definitionally), so the real-character lemmas `ga_eval_unit_*`,
`ga_eval_subsc_*` apply to each pair. `gevNorm F = gnorm E₀ E₁ E₂ E₃` is `|F̂(χ)|₁`.

**Results.**

1. `gauss_mul_le`: for naturals, `|P|₁ ≤ |z|₁ |w|₁` with `P_k = Σ_{a+b≡k} z_a w_b` (the product in
   `ℤ[C₄]`), from `P₀ − P₂ = (z₀ − z₂)(w₀ − w₂) − (z₁ − z₃)(w₁ − w₃)`,
   `P₁ − P₃ = (z₀ − z₂)(w₁ − w₃) + (z₁ − z₃)(w₀ − w₂)`, `GroupAlgebraSigned.absd_mul_le` and
   `AbsDiff.absd_add`;
2. `gauss_one_le`: `c ≤ |z|₁ + |c − z|₁` with `c − z = (c + z₂, z₃, z₀, z₁)` (`gev_c_le` on the real parts);
3. `gauss_eval_mul`: `E_k(F ∗ G) = Σ_{a+b≡k} E_a(F) E_b(G)`, stated once for a positive weight `w` and
   a negative weight `w'` with the separations `Σ₀`, `Σ₂` (pattern of `hm0`, `hm2`) in rotated
   indices; the four quartic instances are `w = c_k`, `w' = c_{k+2}`, `b_j = c_{j+k}`
   (`gauss_eval_mul_le`). Its engine `gauss_eval_sep` is `ga_eval_sep` for four-term separations;
4. `gauss_eval_unit`: `E(e, 0) = (1, 0, 0, 0)`, so `|ê(χ)|₁ = 1`;
5. `gauss_eval_le_norm`: `|F̂(χ)|₁ ≤ ‖F‖₁`, termwise
   `|f⁺ − f⁻| (|c₀ − c₂| + |c₁ − c₃|) ≤ |f⁺ − f⁻| (c₀ + c₁ + c₂ + c₃) ≤ |f⁺ − f⁻|`;
6. `gauss_eval_subsc`: `E(c · e − X) = (c + E₂ X, E₃ X, E₀ X, E₁ X)`, read through `gnorm`;
7. `gauss_certificate_scaled`: `c ≤ |Û(χ)|₁ ‖V‖₁ + ‖c · e − U ∗ V‖₁`, and `gauss_cert_test`: the residual
   test `D ‖c · e − U ∗ V‖₁ + ‖V‖₁ E ≤ D c` with `‖V‖₁ ≥ 1` gives `E ≤ D |Û(χ)|₁` (`cert_test`).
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

/-- `|z|₁ = |z₀ − z₂| + |z₁ − z₃|` for the Gaussian value `Σ z_k i^k`. -/
abbrev gnorm (z0 z1 z2 z3 : PTm k) : PTm k := absd z0 z2 + absd z1 z3

/-- `|F̂(χ)|₁ = gnorm E₀ E₁ E₂ E₃` with `E_k = evP f⁺ f⁻ c_k c_{k+2}`. -/
abbrev gevNorm (fp fm c0 c1 c2 c3 : PTm 2) (q u t : PTm k) : PTm k :=
  gnorm (evP fp fm c0 c2 q u t) (evP fp fm c1 c3 q u t) (evP fp fm c2 c0 q u t) (evP fp fm c3 c1 q u t)

/-- `K f(i, x) + K' f'(i, x')`, read at `⟨⟨K, x⟩, ⟨K', x'⟩⟩` (two scaled bodies with one parameter). -/
def gaScale2B (f f' : PTm 2) : PTm 2 :=
  addBody (FactorialLambda.fB (Foundations.EigenvalueBound.mB f))
    (FactorialLambda.sB (Foundations.EigenvalueBound.mB f'))

theorem gauss_scale2_at (f f' : PTm 2) (i K x K' x' : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaScale2B f f') i (pairT (pairT K x) (pairT K' x')) ≐
      K * inst2 f i x + K' * inst2 f' i x' := by
  rw [show inst2 (gaScale2B f f') i (pairT (pairT K x) (pairT K' x')) =
      inst2 (FactorialLambda.fB (Foundations.EigenvalueBound.mB f)) i (pairT (pairT K x) (pairT K' x')) +
        inst2 (FactorialLambda.sB (Foundations.EigenvalueBound.mB f')) i (pairT (pairT K x) (pairT K' x')) from
    inst2_addBody (FactorialLambda.fB (Foundations.EigenvalueBound.mB f))
      (FactorialLambda.sB (Foundations.EigenvalueBound.mB f')) i (pairT (pairT K x) (pairT K' x')),
    FactorialLambda.inst2_fB, FactorialLambda.inst2_sB]
  exact congrAdd
    ((congrInst2 (Foundations.EigenvalueBound.mB f) (.eqRefl i) (fst_pair _ _)).eqTrans
      (Foundations.EigenvalueBound.mB_at f i K x))
    ((congrInst2 (Foundations.EigenvalueBound.mB f') (.eqRefl i) (snd_pair _ _)).eqTrans
      (Foundations.EigenvalueBound.mB_at f' i K' x'))

/-! ## Ring identities (atoms) -/

theorem gauss_ring_swap (a b c d : PTm k) : Γ ⊢[PRAAx] a + b + c + d ≐ (a + c) + (b + d) := by ipra_ring

theorem gauss_ring_assoc4 (a b c d : PTm k) : Γ ⊢[PRAAx] a + b + c + d ≐ (a + b) + (c + d) := by ipra_ring

theorem gauss_ring_norm (A B C D : PTm k) :
    Γ ⊢[PRAAx] (A * C + B * D) + (A * D + B * C) ≐ (A + B) * (C + D) := by ipra_ring

theorem gauss_ring_dist (F X Y : PTm k) : Γ ⊢[PRAAx] F * X + F * Y ≐ F * (X + Y) := by ipra_ring

theorem gauss_ring_sep (F G A0 B0 A1 B1 A2 B2 A3 B3 : PTm k) :
    Γ ⊢[PRAAx] (F * G) * (A0 * B0 + A1 * B1 + A2 * B2 + A3 * B3) ≐
      (F * A0) * (G * B0) + (F * A1) * (G * B1) + (F * A2) * (G * B2) + (F * A3) * (G * B3) := by ipra_ring

theorem gauss_ring_mul (P0 P1 P2 P3 M0 M1 M2 M3 G0 G1 G2 G3 H0 H1 H2 H3 : PTm k) :
    Γ ⊢[PRAAx] ((P0 * G0 + P1 * G3 + P2 * G2 + P3 * G1) + (M0 * H0 + M1 * H3 + M2 * H2 + M3 * H1)) +
        ((P0 * H2 + P1 * H1 + P2 * H0 + P3 * H3) + (M0 * G2 + M1 * G1 + M2 * G0 + M3 * G3)) ≐
      (P0 + M2) * (G0 + H2) + (P1 + M3) * (G3 + H1) + (P2 + M0) * (G2 + H0) + (P3 + M1) * (G1 + H3) := by
  ipra_ring

/-! ## Target 1: `|·|₁` is submultiplicative on `ℤ[C₄]` -/

/-- Target 1: `|P|₁ ≤ |z|₁ |w|₁` for the product `P_k = Σ_{a+b≡k} z_a w_b`. -/
theorem gauss_mul_le (z0 z1 z2 z3 w0 w1 w2 w3 : PTm k) :
    Γ ⊢[PRAAx] le (gnorm (z0 * w0 + z1 * w3 + z2 * w2 + z3 * w1) (z0 * w1 + z1 * w0 + z2 * w3 + z3 * w2)
        (z0 * w2 + z1 * w1 + z2 * w0 + z3 * w3) (z0 * w3 + z1 * w2 + z2 * w1 + z3 * w0))
      (gnorm z0 z1 z2 z3 * gnorm w0 w1 w2 w3) := by
  have hR : Γ ⊢[PRAAx] le (absd (z0 * w0 + z1 * w3 + z2 * w2 + z3 * w1) (z0 * w2 + z1 * w1 + z2 * w0 + z3 * w3))
      (absd z0 z2 * absd w0 w2 + absd z1 z3 * absd w1 w3) :=
    le_congr (ga_absd_congr (gauss_ring_swap (z0 * w0) (z1 * w3) (z2 * w2) (z3 * w1))
        (gauss_ring_swap (z0 * w2) (z1 * w1) (z2 * w0) (z3 * w3))).eqSymm
      (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (AbsDiff.absd_symm w3 w1)))
      (le_trans (AbsDiff.absd_add (z0 * w0 + z2 * w2) (z1 * w3 + z3 * w1) (z0 * w2 + z2 * w0) (z1 * w1 + z3 * w3))
        (Common.add_le_add (absd_mul_le z0 z2 w0 w2) (absd_mul_le z1 z3 w3 w1)))
  have hI : Γ ⊢[PRAAx] le (absd (z0 * w1 + z1 * w0 + z2 * w3 + z3 * w2) (z0 * w3 + z1 * w2 + z2 * w1 + z3 * w0))
      (absd z0 z2 * absd w1 w3 + absd z1 z3 * absd w0 w2) :=
    le_congr (ga_absd_congr (gauss_ring_swap (z0 * w1) (z1 * w0) (z2 * w3) (z3 * w2))
        (gauss_ring_swap (z0 * w3) (z1 * w2) (z2 * w1) (z3 * w0))).eqSymm (.eqRefl _)
      (le_trans (AbsDiff.absd_add (z0 * w1 + z2 * w3) (z1 * w0 + z3 * w2) (z0 * w3 + z2 * w1) (z1 * w2 + z3 * w0))
        (Common.add_le_add (absd_mul_le z0 z2 w1 w3) (absd_mul_le z1 z3 w0 w2)))
  exact le_congr (.eqRefl _) (gauss_ring_norm (absd z0 z2) (absd z1 z3) (absd w0 w2) (absd w1 w3))
    (Common.add_le_add hR hI)

/-! ## Target 2: `c ≤ |z|₁ + |c − z|₁` -/

/-- Target 2: `c ≤ |z|₁ + |c − z|₁`, with `c − z` the quadruple `(c + z₂, z₃, z₀, z₁)`. -/
theorem gauss_one_le (c z0 z1 z2 z3 : PTm k) :
    Γ ⊢[PRAAx] le c (gnorm z0 z1 z2 z3 + gnorm (c + z2) z3 z0 z1) :=
  le_trans (gev_c_le c z0 z2)
    (Common.add_le_add (le_add_right (absd z0 z2) (absd z1 z3)) (le_add_right (absd (c + z2) z0) (absd z3 z1)))

/-! ## Target 3: evaluation of a product -/

/-- `Σ h = K₀ Σ f₀ + K₁ Σ f₁ + K₂ Σ f₂ + K₃ Σ f₃` when `h = K₀ f₀ + K₁ f₁ + K₂ f₂ + K₃ f₃` below `N`
(`gev_sum_scale2` on the bodies `gaScale2B`). -/
theorem gauss_sum_scale4 (h f0 f1 f2 f3 : PTm 2) {N z K0 x0 K1 x1 K2 x2 K3 x3 : PTm k}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 h (var 0) (Syn.shift z) ≐
      Syn.shift K0 * inst2 f0 (var 0) (Syn.shift x0) + Syn.shift K1 * inst2 f1 (var 0) (Syn.shift x1) +
        Syn.shift K2 * inst2 f2 (var 0) (Syn.shift x2) + Syn.shift K3 * inst2 f3 (var 0) (Syn.shift x3)))) :
    Γ ⊢[PRAAx] ap2 (sumF h) N z ≐
      K0 * ap2 (sumF f0) N x0 + K1 * ap2 (sumF f1) N x1 + K2 * ap2 (sumF f2) N x2 + K3 * ap2 (sumF f3) N x3 := by
  have hA : Γ ⊢[PRAAx] ap2 (sumF (gaScale2B f0 f1)) N (pairT (pairT K0 x0) (pairT K1 x1)) ≐
      K0 * ap2 (sumF f0) N x0 + K1 * ap2 (sumF f1) N x1 := by
    refine gev_sum_scale2 (gaScale2B f0 f1) f0 f1 (N := N) (z := pairT (pairT K0 x0) (pairT K1 x1))
      (K1 := K0) (x1 := x0) (K2 := K1) (x2 := x1) (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gauss_scale2_at f0 f1 (var 0) (Syn.shift K0) (Syn.shift x0) (Syn.shift K1) (Syn.shift x1)
  have hB : Γ ⊢[PRAAx] ap2 (sumF (gaScale2B f2 f3)) N (pairT (pairT K2 x2) (pairT K3 x3)) ≐
      K2 * ap2 (sumF f2) N x2 + K3 * ap2 (sumF f3) N x3 := by
    refine gev_sum_scale2 (gaScale2B f2 f3) f2 f3 (N := N) (z := pairT (pairT K2 x2) (pairT K3 x3))
      (K1 := K2) (x1 := x2) (K2 := K3) (x2 := x3) (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gauss_scale2_at f2 f3 (var 0) (Syn.shift K2) (Syn.shift x2) (Syn.shift K3) (Syn.shift x3)
  have hs : Γ ⊢[PRAAx] ap2 (sumF h) N z ≐
      ap2 (sumF (gaScale2B f0 f1)) N (pairT (pairT K0 x0) (pairT K1 x1)) +
        ap2 (sumF (gaScale2B f2 f3)) N (pairT (pairT K2 x2) (pairT K3 x3)) := by
    refine FactorialLambda.sum_add2 (gaScale2B f0 f1) (gaScale2B f2 f3) h (.allI (.impI ?_))
    simp only [shift_pairT]
    exact (Prf.impE hp.allOpen.wk Prf.hyp0).eqTrans
      ((gauss_ring_assoc4 (Syn.shift K0 * inst2 f0 (var 0) (Syn.shift x0))
          (Syn.shift K1 * inst2 f1 (var 0) (Syn.shift x1)) (Syn.shift K2 * inst2 f2 (var 0) (Syn.shift x2))
          (Syn.shift K3 * inst2 f3 (var 0) (Syn.shift x3))).eqTrans
        (congrAdd (gauss_scale2_at f0 f1 (var 0) (Syn.shift K0) (Syn.shift x0) (Syn.shift K1) (Syn.shift x1)).eqSymm
          (gauss_scale2_at f2 f3 (var 0) (Syn.shift K2) (Syn.shift x2) (Syn.shift K3) (Syn.shift x3)).eqSymm))
  exact hs.eqTrans ((congrAdd hA hB).eqTrans
    (gauss_ring_assoc4 (K0 * ap2 (sumF f0) N x0) (K1 * ap2 (sumF f1) N x1) (K2 * ap2 (sumF f2) N x2)
      (K3 * ap2 (sumF f3) N x3)).eqSymm)

/-- The four-term separation hypothesis, read with `x` the variable of the outer binder
(`gev_row_hyp` for four terms). -/
theorem gauss_row_hyp (w a0 b0 a1 b1 a2 b2 a3 b3 : PTm 2) {q t : PTm k}
    (hW : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 w (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 a0 (var 1) (Syn.shift (Syn.shift t)) * inst2 b0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a1 (var 1) (Syn.shift (Syn.shift t)) * inst2 b1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a2 (var 1) (Syn.shift (Syn.shift t)) * inst2 b2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a3 (var 1) (Syn.shift (Syn.shift t)) * inst2 b3 (var 0) (Syn.shift (Syn.shift t))))))) :
    (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 w (rem (Syn.shift (var 0) * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
        inst2 a0 (Syn.shift (var 0)) (Syn.shift (Syn.shift t)) * inst2 b0 (var 0) (Syn.shift (Syn.shift t)) +
        inst2 a1 (Syn.shift (var 0)) (Syn.shift (Syn.shift t)) * inst2 b1 (var 0) (Syn.shift (Syn.shift t)) +
        inst2 a2 (Syn.shift (var 0)) (Syn.shift (Syn.shift t)) * inst2 b2 (var 0) (Syn.shift (Syn.shift t)) +
        inst2 a3 (Syn.shift (var 0)) (Syn.shift (Syn.shift t)) * inst2 b3 (var 0) (Syn.shift (Syn.shift t)))) := by
  refine .allI (.impI ?_)
  have hψ : (lt (var 0) (Syn.shift (Syn.shift q)) :: (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift).map Fm.shift)
      ⊢[PRAAx] (lt (var 1) (Syn.shift (Syn.shift q)) ⟶ (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 w (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 a0 (var 1) (Syn.shift (Syn.shift t)) * inst2 b0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a1 (var 1) (Syn.shift (Syn.shift t)) * inst2 b1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a2 (var 1) (Syn.shift (Syn.shift t)) * inst2 b2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a3 (var 1) (Syn.shift (Syn.shift t)) * inst2 b3 (var 0) (Syn.shift (Syn.shift t))))) :=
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

/-- A cell of the collapsed row splits under a four-term separation (`gev_pt_sep` for four terms). -/
theorem gauss_pt_sep (f g w a0 b0 a1 b1 a2 b2 a3 b3 : PTm 2) {x y q u v t : PTm k}
    (hw : Γ ⊢[PRAAx] inst2 w (rem (x * y) q) t ≐ inst2 a0 x t * inst2 b0 y t + inst2 a1 x t * inst2 b1 y t +
      inst2 a2 x t * inst2 b2 y t + inst2 a3 x t * inst2 b3 y t) :
    Γ ⊢[PRAAx] inst2 (rowB (gaWPairB f g w)) y (pairT x (pairT q (pairT u (pairT v t)))) ≐
      (inst2 f x u * inst2 a0 x t) * inst2 (gaEvB g b0) y (pairT v t) +
        (inst2 f x u * inst2 a1 x t) * inst2 (gaEvB g b1) y (pairT v t) +
        (inst2 f x u * inst2 a2 x t) * inst2 (gaEvB g b2) y (pairT v t) +
        (inst2 f x u * inst2 a3 x t) * inst2 (gaEvB g b3) y (pairT v t) := by
  have h1 : Γ ⊢[PRAAx] inst2 (rowB (gaWPairB f g w)) y (pairT x (pairT q (pairT u (pairT v t)))) ≐
      (inst2 f x u * inst2 g y v) * (inst2 a0 x t * inst2 b0 y t + inst2 a1 x t * inst2 b1 y t +
        inst2 a2 x t * inst2 b2 y t + inst2 a3 x t * inst2 b3 y t) :=
    (ga_row_at (gaWPairB f g w) x y (pairT q (pairT u (pairT v t)))).eqTrans
      ((gev_wpair_at f g w x y q u v t).eqTrans (congrMul (.eqRefl _) hw))
  have h2 := gauss_ring_sep (Γ := Γ) (inst2 f x u) (inst2 g y v) (inst2 a0 x t) (inst2 b0 y t) (inst2 a1 x t)
    (inst2 b1 y t) (inst2 a2 x t) (inst2 b2 y t) (inst2 a3 x t) (inst2 b3 y t)
  exact h1.eqTrans (h2.eqTrans (congrAdd (congrAdd (congrAdd
    (congrMul (.eqRefl _) (gev_ev_at g b0 y v t).eqSymm) (congrMul (.eqRefl _) (gev_ev_at g b1 y v t).eqSymm))
    (congrMul (.eqRefl _) (gev_ev_at g b2 y v t).eqSymm)) (congrMul (.eqRefl _) (gev_ev_at g b3 y v t).eqSymm)))

/-- The row `x` of the collapsed double sum under a four-term separation (`gev_col_sep`). -/
theorem gauss_col_sep (f g w a0 b0 a1 b1 a2 b2 a3 b3 : PTm 2) {x q u v t : PTm k}
    (hX : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 w (rem (Syn.shift x * var 0) (Syn.shift q)) (Syn.shift t) ≐
        inst2 a0 (Syn.shift x) (Syn.shift t) * inst2 b0 (var 0) (Syn.shift t) +
        inst2 a1 (Syn.shift x) (Syn.shift t) * inst2 b1 (var 0) (Syn.shift t) +
        inst2 a2 (Syn.shift x) (Syn.shift t) * inst2 b2 (var 0) (Syn.shift t) +
        inst2 a3 (Syn.shift x) (Syn.shift t) * inst2 b3 (var 0) (Syn.shift t)))) :
    Γ ⊢[PRAAx] inst2 (oB (gaWPairB f g w)) x (pairT q (pairT q (pairT u (pairT v t)))) ≐
      ap2 (sumF (gaEvB g b0)) q (pairT v t) * inst2 (gaEvB f a0) x (pairT u t) +
        ap2 (sumF (gaEvB g b1)) q (pairT v t) * inst2 (gaEvB f a1) x (pairT u t) +
        ap2 (sumF (gaEvB g b2)) q (pairT v t) * inst2 (gaEvB f a2) x (pairT u t) +
        ap2 (sumF (gaEvB g b3)) q (pairT v t) * inst2 (gaEvB f a3) x (pairT u t) := by
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (rowB (gaWPairB f g w)) (var 0) (Syn.shift (pairT x (pairT q (pairT u (pairT v t))))) ≐
        Syn.shift (inst2 f x u * inst2 a0 x t) * inst2 (gaEvB g b0) (var 0) (Syn.shift (pairT v t)) +
        Syn.shift (inst2 f x u * inst2 a1 x t) * inst2 (gaEvB g b1) (var 0) (Syn.shift (pairT v t)) +
        Syn.shift (inst2 f x u * inst2 a2 x t) * inst2 (gaEvB g b2) (var 0) (Syn.shift (pairT v t)) +
        Syn.shift (inst2 f x u * inst2 a3 x t) * inst2 (gaEvB g b3) (var 0) (Syn.shift (pairT v t)))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, ga_sh_mul, ga_sh_inst2]
    exact gauss_pt_sep f g w a0 b0 a1 b1 a2 b2 a3 b3 (Prf.impE hX.allOpen.wk Prf.hyp0)
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (rowB (gaWPairB f g w))) q (pairT x (pairT q (pairT u (pairT v t)))) ≐
      (inst2 f x u * inst2 a0 x t) * ap2 (sumF (gaEvB g b0)) q (pairT v t) +
        (inst2 f x u * inst2 a1 x t) * ap2 (sumF (gaEvB g b1)) q (pairT v t) +
        (inst2 f x u * inst2 a2 x t) * ap2 (sumF (gaEvB g b2)) q (pairT v t) +
        (inst2 f x u * inst2 a3 x t) * ap2 (sumF (gaEvB g b3)) q (pairT v t) :=
    gauss_sum_scale4 (rowB (gaWPairB f g w)) (gaEvB g b0) (gaEvB g b1) (gaEvB g b2) (gaEvB g b3) (N := q)
      (z := pairT x (pairT q (pairT u (pairT v t))))
      (K0 := inst2 f x u * inst2 a0 x t) (x0 := pairT v t) (K1 := inst2 f x u * inst2 a1 x t) (x1 := pairT v t)
      (K2 := inst2 f x u * inst2 a2 x t) (x2 := pairT v t) (K3 := inst2 f x u * inst2 a3 x t) (x3 := pairT v t) hp
  have h3 : Γ ⊢[PRAAx] (inst2 f x u * inst2 a0 x t) * ap2 (sumF (gaEvB g b0)) q (pairT v t) +
        (inst2 f x u * inst2 a1 x t) * ap2 (sumF (gaEvB g b1)) q (pairT v t) +
        (inst2 f x u * inst2 a2 x t) * ap2 (sumF (gaEvB g b2)) q (pairT v t) +
        (inst2 f x u * inst2 a3 x t) * ap2 (sumF (gaEvB g b3)) q (pairT v t) ≐
      ap2 (sumF (gaEvB g b0)) q (pairT v t) * inst2 (gaEvB f a0) x (pairT u t) +
        ap2 (sumF (gaEvB g b1)) q (pairT v t) * inst2 (gaEvB f a1) x (pairT u t) +
        ap2 (sumF (gaEvB g b2)) q (pairT v t) * inst2 (gaEvB f a2) x (pairT u t) +
        ap2 (sumF (gaEvB g b3)) q (pairT v t) * inst2 (gaEvB f a3) x (pairT u t) :=
    congrAdd (congrAdd (congrAdd
      ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (gev_ev_at f a0 x u t).eqSymm))
      ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (gev_ev_at f a1 x u t).eqSymm)))
      ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (gev_ev_at f a2 x u t).eqSymm)))
      ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (gev_ev_at f a3 x u t).eqSymm))
  exact (oB_at (gaWPairB f g w) x q (pairT q (pairT u (pairT v t)))).eqTrans (h2.eqTrans h3)

/-- `ga_eval_sep` for a four-term separation: if `w(x y mod q) = Σ_{i<4} a_i(x) b_i(y)` for `x, y < q`,
then `Σ_c (f ∗ g)(c) w(c) = Σ_{i<4} (Σ f a_i)(Σ g b_i)`. -/
theorem gauss_eval_sep (f g w a0 b0 a1 b1 a2 b2 a3 b3 : PTm 2) {q u v t : PTm k}
    (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hW : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 w (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 a0 (var 1) (Syn.shift (Syn.shift t)) * inst2 b0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a1 (var 1) (Syn.shift (Syn.shift t)) * inst2 b1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a2 (var 1) (Syn.shift (Syn.shift t)) * inst2 b2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a3 (var 1) (Syn.shift (Syn.shift t)) * inst2 b3 (var 0) (Syn.shift (Syn.shift t))))))) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB (gaMulB f g) w)) q (pairT (gaPar q u v) t) ≐
      ap2 (sumF (gaEvB f a0)) q (pairT u t) * ap2 (sumF (gaEvB g b0)) q (pairT v t) +
        ap2 (sumF (gaEvB f a1)) q (pairT u t) * ap2 (sumF (gaEvB g b1)) q (pairT v t) +
        ap2 (sumF (gaEvB f a2)) q (pairT u t) * ap2 (sumF (gaEvB g b2)) q (pairT v t) +
        ap2 (sumF (gaEvB f a3)) q (pairT u t) * ap2 (sumF (gaEvB g b3)) q (pairT v t) := by
  refine (ga_weighted_mass f g w (u := u) (v := v) (t := t) hq).eqTrans ?_
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 (oB (gaWPairB f g w)) (var 0) (Syn.shift (pairT q (pairT q (pairT u (pairT v t))))) ≐
        Syn.shift (ap2 (sumF (gaEvB g b0)) q (pairT v t)) * inst2 (gaEvB f a0) (var 0) (Syn.shift (pairT u t)) +
        Syn.shift (ap2 (sumF (gaEvB g b1)) q (pairT v t)) * inst2 (gaEvB f a1) (var 0) (Syn.shift (pairT u t)) +
        Syn.shift (ap2 (sumF (gaEvB g b2)) q (pairT v t)) * inst2 (gaEvB f a2) (var 0) (Syn.shift (pairT u t)) +
        Syn.shift (ap2 (sumF (gaEvB g b3)) q (pairT v t)) * inst2 (gaEvB f a3) (var 0) (Syn.shift (pairT u t)))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, ga_sh_ap2]
    exact gauss_col_sep f g w a0 b0 a1 b1 a2 b2 a3 b3 (gauss_row_hyp w a0 b0 a1 b1 a2 b2 a3 b3 hW)
  have hs : Γ ⊢[PRAAx] ap2 (sumF (oB (gaWPairB f g w))) q (pairT q (pairT q (pairT u (pairT v t)))) ≐
      ap2 (sumF (gaEvB g b0)) q (pairT v t) * ap2 (sumF (gaEvB f a0)) q (pairT u t) +
        ap2 (sumF (gaEvB g b1)) q (pairT v t) * ap2 (sumF (gaEvB f a1)) q (pairT u t) +
        ap2 (sumF (gaEvB g b2)) q (pairT v t) * ap2 (sumF (gaEvB f a2)) q (pairT u t) +
        ap2 (sumF (gaEvB g b3)) q (pairT v t) * ap2 (sumF (gaEvB f a3)) q (pairT u t) :=
    gauss_sum_scale4 (oB (gaWPairB f g w)) (gaEvB f a0) (gaEvB f a1) (gaEvB f a2) (gaEvB f a3) (N := q)
      (z := pairT q (pairT q (pairT u (pairT v t))))
      (K0 := ap2 (sumF (gaEvB g b0)) q (pairT v t)) (x0 := pairT u t)
      (K1 := ap2 (sumF (gaEvB g b1)) q (pairT v t)) (x1 := pairT u t)
      (K2 := ap2 (sumF (gaEvB g b2)) q (pairT v t)) (x2 := pairT u t)
      (K3 := ap2 (sumF (gaEvB g b3)) q (pairT v t)) (x3 := pairT u t) hp
  exact hs.eqTrans (congrAdd (congrAdd (congrAdd (mul_comm _ _) (mul_comm _ _)) (mul_comm _ _)) (mul_comm _ _))

/-- Target 3: `E_k(F ∗ G) = Σ_{a+b≡k} E_a(F) E_b(G)`. Stated for a positive weight `w` with the
separation pattern of `hm0` and a negative weight `w'` with that of `hm2`, in the bodies `a_i` (read at
`x`) and `b_j` (read at `y`). The quartic instance `k` is `w = c_k`, `w' = c_{k+2}`, `a_i = c_i`,
`b_j = c_{j+k}`: then `hW` is `hm_k` and `hW'` is `hm_{k+2}` verbatim, and the right side is the
interface pattern `Σ_k` of the `E`'s (`gauss_eval_mul_le`). -/
theorem gauss_eval_mul (fp fm gp gm w w' a0 a1 a2 a3 b0 b1 b2 b3 : PTm 2) {q u v t : PTm k}
    (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hW : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 w (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 a0 (var 1) (Syn.shift (Syn.shift t)) * inst2 b0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a1 (var 1) (Syn.shift (Syn.shift t)) * inst2 b3 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a2 (var 1) (Syn.shift (Syn.shift t)) * inst2 b2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a3 (var 1) (Syn.shift (Syn.shift t)) * inst2 b1 (var 0) (Syn.shift (Syn.shift t)))))))
    (hW' : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 w' (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 a0 (var 1) (Syn.shift (Syn.shift t)) * inst2 b2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a1 (var 1) (Syn.shift (Syn.shift t)) * inst2 b1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a2 (var 1) (Syn.shift (Syn.shift t)) * inst2 b0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a3 (var 1) (Syn.shift (Syn.shift t)) * inst2 b3 (var 0) (Syn.shift (Syn.shift t))))))) :
    Γ ⊢[PRAAx] evP (gaSPosB fp fm gp gm) (gaSNegB fp fm gp gm) w w' q (gaPar q u v) t ≐
      evP fp fm a0 a2 q u t * evP gp gm b0 b2 q v t + evP fp fm a1 a3 q u t * evP gp gm b3 b1 q v t +
        evP fp fm a2 a0 q u t * evP gp gm b2 b0 q v t + evP fp fm a3 a1 q u t * evP gp gm b1 b3 q v t := by
  have hL : Γ ⊢[PRAAx] evP (gaSPosB fp fm gp gm) (gaSNegB fp fm gp gm) w w' q (gaPar q u v) t ≐
      (ap2 (sumF (gaEvB (gaMulB fp gp) w)) q (pairT (gaPar q u v) t) +
          ap2 (sumF (gaEvB (gaMulB fm gm) w)) q (pairT (gaPar q u v) t)) +
        (ap2 (sumF (gaEvB (gaMulB fp gm) w')) q (pairT (gaPar q u v) t) +
          ap2 (sumF (gaEvB (gaMulB fm gp) w')) q (pairT (gaPar q u v) t)) :=
    (sum_add (gaEvB (gaSPosB fp fm gp gm) w) (gaEvB (gaSNegB fp fm gp gm) w') q (pairT (gaPar q u v) t)).eqTrans
      (congrAdd (gev_sum_pos fp fm gp gm w q (pairT (gaPar q u v) t))
        (gev_sum_neg fp fm gp gm w' q (pairT (gaPar q u v) t)))
  have e1 := gauss_eval_sep fp gp w a0 b0 a1 b3 a2 b2 a3 b1 (u := u) (v := v) hq hW
  have e2 := gauss_eval_sep fm gm w a0 b0 a1 b3 a2 b2 a3 b1 (u := u) (v := v) hq hW
  have e3 := gauss_eval_sep fp gm w' a0 b2 a1 b1 a2 b0 a3 b3 (u := u) (v := v) hq hW'
  have e4 := gauss_eval_sep fm gp w' a0 b2 a1 b1 a2 b0 a3 b3 (u := u) (v := v) hq hW'
  have hR : Γ ⊢[PRAAx] evP fp fm a0 a2 q u t * evP gp gm b0 b2 q v t + evP fp fm a1 a3 q u t * evP gp gm b3 b1 q v t +
        evP fp fm a2 a0 q u t * evP gp gm b2 b0 q v t + evP fp fm a3 a1 q u t * evP gp gm b1 b3 q v t ≐
      (ap2 (sumF (gaEvB fp a0)) q (pairT u t) + ap2 (sumF (gaEvB fm a2)) q (pairT u t)) *
          (ap2 (sumF (gaEvB gp b0)) q (pairT v t) + ap2 (sumF (gaEvB gm b2)) q (pairT v t)) +
        (ap2 (sumF (gaEvB fp a1)) q (pairT u t) + ap2 (sumF (gaEvB fm a3)) q (pairT u t)) *
          (ap2 (sumF (gaEvB gp b3)) q (pairT v t) + ap2 (sumF (gaEvB gm b1)) q (pairT v t)) +
        (ap2 (sumF (gaEvB fp a2)) q (pairT u t) + ap2 (sumF (gaEvB fm a0)) q (pairT u t)) *
          (ap2 (sumF (gaEvB gp b2)) q (pairT v t) + ap2 (sumF (gaEvB gm b0)) q (pairT v t)) +
        (ap2 (sumF (gaEvB fp a3)) q (pairT u t) + ap2 (sumF (gaEvB fm a1)) q (pairT u t)) *
          (ap2 (sumF (gaEvB gp b1)) q (pairT v t) + ap2 (sumF (gaEvB gm b3)) q (pairT v t)) :=
    congrAdd (congrAdd (congrAdd
      (congrMul (sum_add (gaEvB fp a0) (gaEvB fm a2) q (pairT u t)) (sum_add (gaEvB gp b0) (gaEvB gm b2) q (pairT v t)))
      (congrMul (sum_add (gaEvB fp a1) (gaEvB fm a3) q (pairT u t)) (sum_add (gaEvB gp b3) (gaEvB gm b1) q (pairT v t))))
      (congrMul (sum_add (gaEvB fp a2) (gaEvB fm a0) q (pairT u t)) (sum_add (gaEvB gp b2) (gaEvB gm b0) q (pairT v t))))
      (congrMul (sum_add (gaEvB fp a3) (gaEvB fm a1) q (pairT u t)) (sum_add (gaEvB gp b1) (gaEvB gm b3) q (pairT v t)))
  have hr := gauss_ring_mul (Γ := Γ)
    (ap2 (sumF (gaEvB fp a0)) q (pairT u t)) (ap2 (sumF (gaEvB fp a1)) q (pairT u t))
    (ap2 (sumF (gaEvB fp a2)) q (pairT u t)) (ap2 (sumF (gaEvB fp a3)) q (pairT u t))
    (ap2 (sumF (gaEvB fm a0)) q (pairT u t)) (ap2 (sumF (gaEvB fm a1)) q (pairT u t))
    (ap2 (sumF (gaEvB fm a2)) q (pairT u t)) (ap2 (sumF (gaEvB fm a3)) q (pairT u t))
    (ap2 (sumF (gaEvB gp b0)) q (pairT v t)) (ap2 (sumF (gaEvB gp b1)) q (pairT v t))
    (ap2 (sumF (gaEvB gp b2)) q (pairT v t)) (ap2 (sumF (gaEvB gp b3)) q (pairT v t))
    (ap2 (sumF (gaEvB gm b0)) q (pairT v t)) (ap2 (sumF (gaEvB gm b1)) q (pairT v t))
    (ap2 (sumF (gaEvB gm b2)) q (pairT v t)) (ap2 (sumF (gaEvB gm b3)) q (pairT v t))
  exact hL.eqTrans ((congrAdd (congrAdd e1 e2) (congrAdd e3 e4)).eqTrans (hr.eqTrans hR.eqSymm))

/-- Targets 1 and 3 for a quartic character: `|(U ∗ V)^(χ)|₁ ≤ |Û(χ)|₁ |V̂(χ)|₁`. -/
theorem gauss_eval_mul_le (up um vp vm c0 c1 c2 c3 : PTm 2) {q u v t : PTm k}
    (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hm0 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c0 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)))))))
    (hm1 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c1 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)))))))
    (hm2 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c2 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)))))))
    (hm3 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c3 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t))))))) :
    Γ ⊢[PRAAx] le (gevNorm (gaSPosB up um vp vm) (gaSNegB up um vp vm) c0 c1 c2 c3 q (gaPar q u v) t)
      (gevNorm up um c0 c1 c2 c3 q u t * gevNorm vp vm c0 c1 c2 c3 q v t) := by
  have m0 := gauss_eval_mul up um vp vm c0 c2 c0 c1 c2 c3 c0 c1 c2 c3 (u := u) (v := v) hq hm0 hm2
  have m1 := gauss_eval_mul up um vp vm c1 c3 c0 c1 c2 c3 c1 c2 c3 c0 (u := u) (v := v) hq hm1 hm3
  have m2 := gauss_eval_mul up um vp vm c2 c0 c0 c1 c2 c3 c2 c3 c0 c1 (u := u) (v := v) hq hm2 hm0
  have m3 := gauss_eval_mul up um vp vm c3 c1 c0 c1 c2 c3 c3 c0 c1 c2 (u := u) (v := v) hq hm3 hm1
  exact le_congr (congrAdd (ga_absd_congr m0 m2) (ga_absd_congr m1 m3)).eqSymm (.eqRefl _)
    (gauss_mul_le (evP up um c0 c2 q u t) (evP up um c1 c3 q u t) (evP up um c2 c0 q u t) (evP up um c3 c1 q u t)
      (evP vp vm c0 c2 q v t) (evP vp vm c1 c3 q v t) (evP vp vm c2 c0 q v t) (evP vp vm c3 c1 q v t))

/-! ## Target 4: the unit -/

/-- Target 4: `E(e, 0) = (1, 0, 0, 0)` (`ga_eval_unit_pos` at `(c₀, c₂)`, `ga_eval_unit_neg` at
`(c₀, c₂)`, `(c₃, c₁)`, `(c₁, c₃)`), hence `|ê(χ)|₁ = 1`. -/
theorem gauss_eval_unit (c0 c1 c2 c3 : PTm 2) {q t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (h10 : Γ ⊢[PRAAx] inst2 c0 (rem (succ zero) q) t ≐ succ zero)
    (h11 : Γ ⊢[PRAAx] inst2 c1 (rem (succ zero) q) t ≐ zero)
    (h12 : Γ ⊢[PRAAx] inst2 c2 (rem (succ zero) q) t ≐ zero)
    (h13 : Γ ⊢[PRAAx] inst2 c3 (rem (succ zero) q) t ≐ zero) :
    Γ ⊢[PRAAx] gevNorm gaIdB (zero : PTm 2) c0 c1 c2 c3 q q t ≐ succ zero :=
  (congrAdd (ga_absd_congr (ga_eval_unit_pos c0 c2 hq h10) (ga_eval_unit_neg c0 c2 hq h12))
      (ga_absd_congr (ga_eval_unit_neg c3 c1 hq h11) (ga_eval_unit_neg c1 c3 hq h13))).eqTrans
    ((congrAdd (ga_absd_zero (succ zero)) (ga_absd_zero zero)).eqTrans (add_zero _))

/-! ## Target 5: the evaluation is bounded by the norm -/

/-- `|(f⁺ a + f⁻ b) − (f⁺ b + f⁻ a)| ≤ |f⁺ − f⁻| |a − b|` at one residue. -/
theorem gauss_term_mul (fp fm a b : PTm 2) (c u t : PTm k) :
    Γ ⊢[PRAAx] le (inst2 (adB (gaEvPB fp fm a b) (gaEvMB fp fm a b)) c (pairT u t))
      (absd (inst2 fp c u) (inst2 fm c u) * absd (inst2 a c t) (inst2 b c t)) := by
  rw [inst2_adB, inst2_gaEvPB, inst2_gaEvMB]
  have hP : Γ ⊢[PRAAx] inst2 (gaEvB fp a) c (pairT u t) + inst2 (gaEvB fm b) c (pairT u t) ≐
      inst2 fp c u * inst2 a c t + inst2 fm c u * inst2 b c t :=
    congrAdd (gev_ev_at fp a c u t) (gev_ev_at fm b c u t)
  have hM : Γ ⊢[PRAAx] inst2 (gaEvB fp b) c (pairT u t) + inst2 (gaEvB fm a) c (pairT u t) ≐
      inst2 fp c u * inst2 b c t + inst2 fm c u * inst2 a c t :=
    congrAdd (gev_ev_at fp b c u t) (gev_ev_at fm a c u t)
  exact le_congr (ga_absd_congr hP hM).eqSymm (.eqRefl _)
    (absd_mul_le (inst2 fp c u) (inst2 fm c u) (inst2 a c t) (inst2 b c t))

/-- `|a₀ − a₂| + |a₁ − a₃| ≤ 1` when `a₀ + a₁ + a₂ + a₃ ≤ 1`. -/
theorem gauss_weight_le {a0 a1 a2 a3 : PTm k} (h : Γ ⊢[PRAAx] le (a0 + a1 + a2 + a3) (succ zero)) :
    Γ ⊢[PRAAx] le (absd a0 a2 + absd a1 a3) (succ zero) :=
  le_trans (Common.add_le_add (Common.add_le_add (Common.monus_le_self a0 a2) (Common.monus_le_self a2 a0))
      (Common.add_le_add (Common.monus_le_self a1 a3) (Common.monus_le_self a3 a1)))
    (le_congr (gauss_ring_swap a0 a1 a2 a3) (.eqRefl _) h)

/-- One residue: `|f⁺ − f⁻| (|c₀ − c₂| + |c₁ − c₃|) ≤ |f⁺ − f⁻|`. -/
theorem gauss_term_le (fp fm c0 c1 c2 c3 : PTm 2) {c u t : PTm k}
    (hχ : Γ ⊢[PRAAx] le (inst2 c0 c t + inst2 c1 c t + inst2 c2 c t + inst2 c3 c t) (succ zero)) :
    Γ ⊢[PRAAx] le (inst2 (addBody (adB (gaEvPB fp fm c0 c2) (gaEvMB fp fm c0 c2))
        (adB (gaEvPB fp fm c1 c3) (gaEvMB fp fm c1 c3))) c (pairT u t)) (inst2 (adB fp fm) c u) := by
  rw [inst2_addBody (adB (gaEvPB fp fm c0 c2) (gaEvMB fp fm c0 c2)) (adB (gaEvPB fp fm c1 c3) (gaEvMB fp fm c1 c3))
    c (pairT u t), inst2_adB fp fm c u]
  have hs := Common.add_le_add (gauss_term_mul (Γ := Γ) fp fm c0 c2 c u t) (gauss_term_mul (Γ := Γ) fp fm c1 c3 c u t)
  have hw := gauss_weight_le hχ
  have hm : Γ ⊢[PRAAx] le (absd (inst2 fp c u) (inst2 fm c u) *
        (absd (inst2 c0 c t) (inst2 c2 c t) + absd (inst2 c1 c t) (inst2 c3 c t)))
      (absd (inst2 fp c u) (inst2 fm c u)) :=
    le_congr (.eqRefl _) (Common.mul_one_right _) (mul_le_mul_left (absd (inst2 fp c u) (inst2 fm c u)) hw)
  exact le_trans hs (le_congr (gauss_ring_dist (absd (inst2 fp c u) (inst2 fm c u))
    (absd (inst2 c0 c t) (inst2 c2 c t)) (absd (inst2 c1 c t) (inst2 c3 c t))).eqSymm (.eqRefl _) hm)

/-- Target 5: `|F̂(χ)|₁ ≤ ‖F‖₁` for a quartic character. -/
theorem gauss_eval_le_norm (fp fm c0 c1 c2 c3 : PTm 2) {q u t : PTm k}
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 c0 (var 0) (Syn.shift t) + inst2 c1 (var 0) (Syn.shift t) + inst2 c2 (var 0) (Syn.shift t) +
        inst2 c3 (var 0) (Syn.shift t)) (succ zero))) :
    Γ ⊢[PRAAx] le (gevNorm fp fm c0 c1 c2 c3 q u t) (gaNorm fp fm q u) := by
  have h1 := absd_sum (Γ := Γ) (gaEvPB fp fm c0 c2) (gaEvMB fp fm c0 c2) q (pairT u t)
  have h2 := absd_sum (Γ := Γ) (gaEvPB fp fm c1 c3) (gaEvMB fp fm c1 c3) q (pairT u t)
  have hs := sum_add (Γ := Γ) (adB (gaEvPB fp fm c0 c2) (gaEvMB fp fm c0 c2))
    (adB (gaEvPB fp fm c1 c3) (gaEvMB fp fm c1 c3)) q (pairT u t)
  have h3 : Γ ⊢[PRAAx] le (ap2 (sumF (addBody (adB (gaEvPB fp fm c0 c2) (gaEvMB fp fm c0 c2))
      (adB (gaEvPB fp fm c1 c3) (gaEvMB fp fm c1 c3)))) q (pairT u t)) (gaNorm fp fm q u) := by
    refine sum_le_params (addBody (adB (gaEvPB fp fm c0 c2) (gaEvMB fp fm c0 c2))
      (adB (gaEvPB fp fm c1 c3) (gaEvMB fp fm c1 c3))) (adB fp fm) (pairT u t) u q (.allI (.impI ?_))
    simp only [shift_pairT]
    exact gauss_term_le fp fm c0 c1 c2 c3 (Prf.impE hb.allOpen.wk Prf.hyp0)
  exact le_trans (Common.add_le_add h1 h2) (le_congr hs (.eqRefl _) h3)

/-! ## Target 6: evaluating `c · e − X` -/

/-- Target 6: `E(c · e − X) = (c + E₂ X, E₃ X, E₀ X, E₁ X)` (`ga_eval_subsc_pos` at `(c₀, c₂)`,
`ga_eval_subsc_neg` at `(c₀, c₂)`, `(c₃, c₁)`, `(c₁, c₃)`), read through `gnorm`: `c · e − X` is
`(gaSubScPB X⁻, gaSubNB X⁺)` at `⟨⟨c, q⟩, w⟩`. -/
theorem gauss_eval_subsc (xp xm c0 c1 c2 c3 : PTm 2) {c q w t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (h10 : Γ ⊢[PRAAx] inst2 c0 (rem (succ zero) q) t ≐ succ zero)
    (h11 : Γ ⊢[PRAAx] inst2 c1 (rem (succ zero) q) t ≐ zero)
    (h12 : Γ ⊢[PRAAx] inst2 c2 (rem (succ zero) q) t ≐ zero)
    (h13 : Γ ⊢[PRAAx] inst2 c3 (rem (succ zero) q) t ≐ zero) :
    Γ ⊢[PRAAx] gevNorm (gaSubScPB xm) (gaSubNB xp) c0 c1 c2 c3 q (pairT (pairT c q) w) t ≐
      gnorm (c + evP xp xm c2 c0 q w t) (evP xp xm c3 c1 q w t) (evP xp xm c0 c2 q w t) (evP xp xm c1 c3 q w t) :=
  congrAdd
    (ga_absd_congr (ga_eval_subsc_pos xp xm c0 c2 (c := c) (w := w) hq h10)
      (ga_eval_subsc_neg xp xm c0 c2 (c := c) (w := w) hq h12))
    (ga_absd_congr (ga_eval_subsc_neg xp xm c3 c1 (c := c) (w := w) hq h11)
      (ga_eval_subsc_neg xp xm c1 c3 (c := c) (w := w) hq h13))

/-! ## Target 7: the Gaussian certificate inequality and the residual test -/

/-- Target 7 (`dsk:group-algebra`, quartic characters): with `X = U ∗ V` and any natural term `c`,
`c ≤ |Û(χ)|₁ · ‖V‖₁ + ‖c · e − X‖₁`; `c · e − X` is `(gaSubScPB X⁻, gaSubNB X⁺)` read at
`⟨⟨c, q⟩, gaPar q u v⟩`, as in `ga_certificate_scaled`. -/
theorem gauss_certificate_scaled (up um vp vm c0 c1 c2 c3 : PTm 2) (c : PTm k) {q u v t : PTm k}
    (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hm0 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c0 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)))))))
    (hm1 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c1 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)))))))
    (hm2 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c2 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)))))))
    (hm3 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c3 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)))))))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 c0 (var 0) (Syn.shift t) + inst2 c1 (var 0) (Syn.shift t) + inst2 c2 (var 0) (Syn.shift t) +
        inst2 c3 (var 0) (Syn.shift t)) (succ zero)))
    (h10 : Γ ⊢[PRAAx] inst2 c0 (rem (succ zero) q) t ≐ succ zero)
    (h11 : Γ ⊢[PRAAx] inst2 c1 (rem (succ zero) q) t ≐ zero)
    (h12 : Γ ⊢[PRAAx] inst2 c2 (rem (succ zero) q) t ≐ zero)
    (h13 : Γ ⊢[PRAAx] inst2 c3 (rem (succ zero) q) t ≐ zero) :
    Γ ⊢[PRAAx] le c
      (gevNorm up um c0 c1 c2 c3 q u t * gaNorm vp vm q v +
        gaNorm (gaSubScPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) q
          (pairT (pairT c q) (gaPar q u v))) := by
  have hX := gauss_eval_mul_le up um vp vm c0 c1 c2 c3 (u := u) (v := v) hq hm0 hm1 hm2 hm3
  have hnV := gauss_eval_le_norm vp vm c0 c1 c2 c3 (u := v) hb
  have hUV := mul_le_mul_left (gevNorm up um c0 c1 c2 c3 q u t) hnV
  have hY := gauss_eval_subsc (gaSPosB up um vp vm) (gaSNegB up um vp vm) c0 c1 c2 c3 (c := c)
    (w := gaPar q u v) hq h10 h11 h12 h13
  have hnY := gauss_eval_le_norm (gaSubScPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) c0 c1 c2 c3
    (u := pairT (pairT c q) (gaPar q u v)) hb
  have h1 := gauss_one_le (Γ := Γ) c
    (evP (gaSPosB up um vp vm) (gaSNegB up um vp vm) c0 c2 q (gaPar q u v) t)
    (evP (gaSPosB up um vp vm) (gaSNegB up um vp vm) c1 c3 q (gaPar q u v) t)
    (evP (gaSPosB up um vp vm) (gaSNegB up um vp vm) c2 c0 q (gaPar q u v) t)
    (evP (gaSPosB up um vp vm) (gaSNegB up um vp vm) c3 c1 q (gaPar q u v) t)
  exact le_trans h1 (Common.add_le_add (le_trans hX hUV) (le_congr hY (.eqRefl _) hnY))

/-- Target 7, the verifier's statement (`thm:cert`, quartic characters, cleared denominators): under the
hypotheses of `gauss_certificate_scaled`, if `‖V‖₁ ≥ 1` and the residual test
`D · ‖c · e − U ∗ V‖₁ + ‖V‖₁ · E ≤ D · c` holds, then `E ≤ D · |Û(χ)|₁`. -/
theorem gauss_cert_test (up um vp vm c0 c1 c2 c3 : PTm 2) (c D E : PTm k) {q u v t : PTm k}
    (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hm0 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c0 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)))))))
    (hm1 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c1 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)))))))
    (hm2 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c2 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)))))))
    (hm3 : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 c3 (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 c0 (var 1) (Syn.shift (Syn.shift t)) * inst2 c3 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c1 (var 1) (Syn.shift (Syn.shift t)) * inst2 c2 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c2 (var 1) (Syn.shift (Syn.shift t)) * inst2 c1 (var 0) (Syn.shift (Syn.shift t)) +
          inst2 c3 (var 1) (Syn.shift (Syn.shift t)) * inst2 c0 (var 0) (Syn.shift (Syn.shift t)))))))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 c0 (var 0) (Syn.shift t) + inst2 c1 (var 0) (Syn.shift t) + inst2 c2 (var 0) (Syn.shift t) +
        inst2 c3 (var 0) (Syn.shift t)) (succ zero)))
    (h10 : Γ ⊢[PRAAx] inst2 c0 (rem (succ zero) q) t ≐ succ zero)
    (h11 : Γ ⊢[PRAAx] inst2 c1 (rem (succ zero) q) t ≐ zero)
    (h12 : Γ ⊢[PRAAx] inst2 c2 (rem (succ zero) q) t ≐ zero)
    (h13 : Γ ⊢[PRAAx] inst2 c3 (rem (succ zero) q) t ≐ zero)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm q v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) q
          (pairT (pairT c q) (gaPar q u v)) +
        gaNorm vp vm q v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E (D * gevNorm up um c0 c1 c2 c3 q u t) :=
  cert_test hV (gauss_certificate_scaled up um vp vm c0 c1 c2 c3 c hq hm0 hm1 hm2 hm3 hb h10 h11 h12 h13) hT

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
