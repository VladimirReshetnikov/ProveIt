import IPRADerivations.AnalyticNumberTheory.Multiplicative
import IPRADerivations.Core.BlockSum
import IPRADerivations.AnalyticNumberTheory.GRH.GroupAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.QuadraticOrthogonality

/-!
# GRH in iPRA, step 61: CRT transport of sums and the mean-zero twisted tables

The twist step of the report (`chapters/disks.tex`, `dsk:group-twist`): each twisted table has mean zero over
`Qd` by the Chinese remainder theorem, since its `d`-component is nonprincipal. In sums, for coprime `Q, d ≥ 1`,
`g < Q` and any body `F`:

  `Σ_{n<Qd} [n mod Q = g] · F(n mod d, y) = Σ_{b<d} F(b, y)`,

and with `F` the positive (negative) part `quadP` (`quadM`) of the quadratic character modulo an odd prime `d`
(step 57, parameter `t = d`) both sides are `h = half d` (step 58), so the two parts have equal sums over every
fiber `n ≡ g (mod Q)`.

1. **`crt_transport`** (the reusable core, generalizing `Multiplicative.phi_mul_at`): for coprime `m, N ≥ 1` and
   any body `G`, with `σ(k) = k mod m + m (k mod N)`, `Σ_{k<mN} G(σ(k), z) = Σ_{j<mN} G(j, z)`.
   *Packing.* `Multiplicative.crtS` reads its parameter as `⟨m, N⟩`; the body `G` keeps its own parameter `z`.
   Both are carried in the single parameter `⟨⟨m, N⟩, z⟩`: the map is `fstS crtS` (it reads `fst`), the body is
   `sndS G` (it reads `snd`), and the transported body is `crtB G = Permutation.FS (sndS G) (fstS crtS)`, read
   at `(k, ⟨⟨m, N⟩, z⟩)` as `G(σ(k), z)` (`crtB_at`). `SumPhi.sum_fiber` turns the left side into
   `Σ_j G(j, z) · #{k < mN : σ(k) = j}`, the count reads as `Multiplicative.crtC m N j` (`crt_count`), and
   `Multiplicative.count_one` makes it `1`.
2. **`crt_fiber_sum`**: the twisted table `twistB F`, read at `(n, ⟨⟨Q, d⟩, ⟨g, y⟩⟩)` as
   `[n mod Q = g] · F(n mod d, y)` (`twistB_at`). Pointwise it is `G(σ(n))` for
   `G(j) = [j mod Q = g] · F(j div Q, y)` (`fibB`, parameter `⟨⟨Q, g⟩, y⟩`), since `σ(n) = Q (n mod d) + n mod Q`
   with `n mod Q < Q` (`crt_sig_rq`). Target 1 moves the sum to `Σ_{j<Qd} G(j)`; `BlockSum.flatten`
   (`j = i Q + r`) makes it `Σ_{i<d} Σ_{r<Q} [g = r] F(i, y)`, and the inner sum is the delta sum
   `Core/Fubini.sum_delta` at `g < Q` (`fib_row`, `fib_collapse`).
3. **`twist_mean_pos`**, **`twist_mean_neg`**, **`twist_mean_zero`**: target 2 with `F = quadP`, `quadM` and
   `y = d`, closed by `quad_orth_pos`, `quad_orth_neg`.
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

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Pair parameters -/

theorem ct_ff (a b c : PTm k) : Γ ⊢[PRAAx] fstT (fstT (pairT (pairT a b) c)) ≐ a :=
  (congrFst (fst_pair (pairT a b) c)).eqTrans (fst_pair a b)

theorem ct_sf (a b c : PTm k) : Γ ⊢[PRAAx] sndT (fstT (pairT (pairT a b) c)) ≐ b :=
  (congrSnd (fst_pair (pairT a b) c)).eqTrans (snd_pair a b)

theorem ct_fs (a b c : PTm k) : Γ ⊢[PRAAx] fstT (sndT (pairT a (pairT b c))) ≐ b :=
  (congrFst (snd_pair a (pairT b c))).eqTrans (fst_pair b c)

theorem ct_ss (a b c : PTm k) : Γ ⊢[PRAAx] sndT (sndT (pairT a (pairT b c))) ≐ c :=
  (congrSnd (snd_pair a (pairT b c))).eqTrans (snd_pair b c)

theorem ct_eqb_comm (a b : PTm k) : Γ ⊢[PRAAx] eqb a b ≐ eqb b a :=
  AnalyticNumberTheory.EulerProduct.eqb_comm' a b

/-- `S(i, fst x)`. -/
def fstS (S : PTm 2) : PTm 2 := Syn.subst ![var 0, fstT (var 1)] S
/-- `G(j, snd x)`. -/
def sndS (G : PTm 2) : PTm 2 := Syn.subst ![var 0, sndT (var 1)] G

theorem inst2_fstS (S : PTm 2) (i x : PTm k) : inst2 (fstS S) i x = inst2 S i (fstT x) := by
  simp only [inst2, fstS, Syn.subst_subst]; congr 1; funext l; fin_cases l <;> simp

theorem inst2_sndS (G : PTm 2) (i x : PTm k) : inst2 (sndS G) i x = inst2 G i (sndT x) := by
  simp only [inst2, sndS, Syn.subst_subst]; congr 1; funext l; fin_cases l <;> simp

/-- A body over `(j, p, x)` that ignores `p`. -/
theorem inst3_drop (G : PTm 2) (j p x : PTm k) : inst3 (Syn.subst ![var 0, var 2] G) j p x = inst2 G j x := by
  simp only [inst3, inst2, Syn.subst_subst]; congr 1; funext l; fin_cases l <;> first | rfl | simp

/-! ## Target 1: transport along the CRT map -/

/-- `G(σ(k), z)` with `σ(k) = k mod m + m (k mod N)`, read at `(k, ⟨⟨m, N⟩, z⟩)`. -/
def crtB (G : PTm 2) : PTm 2 := Permutation.FS (sndS G) (fstS Multiplicative.crtS)

theorem crt_sig_at (j m N z : PTm k) :
    Γ ⊢[PRAAx] inst2 (fstS Multiplicative.crtS) j (pairT (pairT m N) z) ≐ rem j m + m * rem j N := by
  rw [inst2_fstS]
  exact (congrInst2 Multiplicative.crtS (.eqRefl j) (fst_pair _ _)).eqTrans (Multiplicative.sig_eq j)

/-- The reading of the transported body: `crtB G (k, ⟨⟨m, N⟩, z⟩) = G(k mod m + m (k mod N), z)`. -/
theorem crtB_at (G : PTm 2) (j m N z : PTm k) :
    Γ ⊢[PRAAx] inst2 (crtB G) j (pairT (pairT m N) z) ≐ inst2 G (rem j m + m * rem j N) z := by
  rw [crtB, Permutation.inst2_FS, inst2_sndS]
  exact congrInst2 G (crt_sig_at j m N z) (snd_pair (pairT m N) z)

/-- The fiber count of `fstS crtS` at `⟨⟨m, N⟩, z⟩` is the count `Multiplicative.crtC m N j`. -/
theorem crt_count (m N z j : PTm k) :
    Γ ⊢[PRAAx] ap3 (sum2F (Permutation.mB (fstS Multiplicative.crtS))) (m * N) j (pairT (pairT m N) z) ≐
      Multiplicative.crtC m N j := by
  refine sum2_congr_bounded _ _ _ _ _ _ _ (.allI (.impI ?_))
  simp only [Permutation.inst3_mB, shift_pairT, inst2_fstS]
  exact Common.congrEqb (congrInst2 Multiplicative.crtS (.eqRefl _) (fst_pair _ _)) (.eqRefl _)

/-- `σ` maps `[0, mN)` into `[0, mN)`. -/
theorem crt_range {m N : PTm k} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (z : PTm k) : Γ ⊢[PRAAx] Permutation.rangeAll (fstS Multiplicative.crtS) (m * N) (pairT (pairT m N) z) := by
  refine .allI ?_
  simp only [shift_pairT, SumPhi.shift_mul']
  exact lt_congr (crt_sig_at (var 0) _ _ _).eqSymm (.eqRefl _)
    (Multiplicative.sig_lt (Common.pos_shift hm) (Common.pos_shift hN) (var 0))

section Transport

variable {m N : PTm k} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
  (hc : Γ ⊢[PRAAx] gcd m N ≐ one)
include hm hN hc

/-- **Target 1**: `Σ_{k<mN} G(k mod m + m (k mod N), z) = Σ_{j<mN} G(j, z)` for coprime `m, N ≥ 1`. -/
theorem crt_transport (G : PTm 2) (z : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (crtB G)) (m * N) (pairT (pairT m N) z) ≐ ap2 (sumF G) (m * N) z := by
  have hf : Γ ⊢[PRAAx] ap2 (sumF (crtB G)) (m * N) (pairT (pairT m N) z) ≐
      ap3 (sum2F (SumPhi.cB (sndS G) (fstS Multiplicative.crtS))) (m * N) (m * N) (pairT (pairT m N) z) :=
    SumPhi.sum_fiber (f := sndS G) (crt_range hm hN z) (m * N)
  have s₃ : Γ ⊢[PRAAx] ap3 (sum2F (SumPhi.cB (sndS G) (fstS Multiplicative.crtS))) (m * N) (m * N)
      (pairT (pairT m N) z) ≐ ap3 (sum2F (Syn.subst ![var 0, var 2] G)) (m * N) (m * N) z := by
    refine sum2_congr_bounded _ _ _ _ _ _ _ ?_
    simp only [shift_pairT, SumPhi.shift_mul']
    refine .allI (.impI ?_)
    rw [SumPhi.inst3_cB, inst3_drop, inst2_sndS]
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift m * Syn.shift N) :: Γ.map Fm.shift
    have hc' : Δ ⊢[PRAAx] Multiplicative.crtC (Syn.shift m) (Syn.shift N) (var 0) ≐ one :=
      Multiplicative.count_one (Common.pos_shift hm).wk (Common.pos_shift hN).wk
        (AnalyticNumberTheory.Euler.shift_cop hc).wk Prf.hyp0
    exact (congrMul (congrInst2 G (.eqRefl _) (snd_pair _ _)) ((crt_count _ _ _ _).eqTrans hc')).eqTrans
      (Common.mul_one_right _)
  exact hf.eqTrans (s₃.eqTrans (SumPhi.sum2_eq_sum G (m * N) (m * N) z))

end Transport

/-! ## Target 2: one residue class modulo `Q` -/

/-- `σ(j) = Q (j mod d) + j mod Q` gives `σ(j) mod Q = j mod Q` and `σ(j) div Q = j mod d`. -/
theorem crt_sig_rq {Q : PTm k} (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (j d : PTm k) :
    Γ ⊢[PRAAx] (rem (rem j Q + Q * rem j d) Q ≐ rem j Q) ⋏ (quo (rem j Q + Q * rem j d) Q ≐ rem j d) := by
  have hz : Γ ⊢[PRAAx] rem j Q + Q * rem j d ≐ Q * rem j d + rem j Q := add_comm _ _
  have hr : Γ ⊢[PRAAx] lt (rem j Q) Q := Multiplicative.rem_lt' hQ j
  exact .andI (Multiplicative.rem_eq' hQ hz hr) (Totient.quo_eq hQ hz hr)

/-- The twisted table `[n mod Q = g] · F(n mod d, y)`, over `0 = n`, `1 = ⟨⟨Q, d⟩, ⟨g, y⟩⟩`. -/
def twistB (F : PTm 2) : PTm 2 :=
  eqb (rem (var 0) (fstT (fstT (var 1)))) (fstT (sndT (var 1))) *
    Syn.subst ![rem (var 0) (sndT (fstT (var 1))), sndT (sndT (var 1))] F

theorem inst2_twistB (F : PTm 2) (i w : PTm k) :
    inst2 (twistB F) i w =
      eqb (rem i (fstT (fstT w))) (fstT (sndT w)) * inst2 F (rem i (sndT (fstT w))) (sndT (sndT w)) := by
  simp only [inst2, twistB, PTm.subst_mul, Syn.subst_subst]
  congr 1
  · simp
  · congr 1; funext l; fin_cases l <;> simp

theorem twistB_at (F : PTm 2) (i Q d g y : PTm k) :
    Γ ⊢[PRAAx] inst2 (twistB F) i (pairT (pairT Q d) (pairT g y)) ≐ eqb (rem i Q) g * inst2 F (rem i d) y := by
  rw [inst2_twistB]
  exact congrMul (Common.congrEqb (congrAp2 remF (.eqRefl i) (ct_ff Q d (pairT g y))) (ct_fs (pairT Q d) g y))
    (congrInst2 F (congrAp2 remF (.eqRefl i) (ct_sf Q d (pairT g y))) (ct_ss (pairT Q d) g y))

/-- `[j mod Q = g] · F(j div Q, y)`, over `0 = j`, `1 = ⟨⟨Q, g⟩, y⟩`. -/
def fibB (F : PTm 2) : PTm 2 :=
  eqb (rem (var 0) (fstT (fstT (var 1)))) (sndT (fstT (var 1))) *
    Syn.subst ![quo (var 0) (fstT (fstT (var 1))), sndT (var 1)] F

theorem inst2_fibB (F : PTm 2) (i w : PTm k) :
    inst2 (fibB F) i w =
      eqb (rem i (fstT (fstT w))) (sndT (fstT w)) * inst2 F (quo i (fstT (fstT w))) (sndT w) := by
  simp only [inst2, fibB, PTm.subst_mul, Syn.subst_subst]
  congr 1
  · simp
  · congr 1; funext l; fin_cases l <;> simp

theorem fibB_at (F : PTm 2) (i Q g y : PTm k) :
    Γ ⊢[PRAAx] inst2 (fibB F) i (pairT (pairT Q g) y) ≐ eqb (rem i Q) g * inst2 F (quo i Q) y := by
  rw [inst2_fibB]
  exact congrMul (Common.congrEqb (congrAp2 remF (.eqRefl i) (ct_ff Q g y)) (ct_sf Q g y))
    (congrInst2 F (congrAp2 quoF (.eqRefl i) (ct_ff Q g y)) (snd_pair (pairT Q g) y))

/-- `[fst x = r] · F(i, snd x)`, over `0 = i`, `1 = r`, `2 = x`. -/
def fibA (F : PTm 2) : PTm 3 := eqb (fstT (var 2)) (var 1) * Syn.subst ![var 0, sndT (var 2)] F

theorem inst3_fibA (F : PTm 2) (i r x : PTm k) :
    inst3 (fibA F) i r x = eqb (fstT x) r * inst2 F i (sndT x) := by
  simp only [inst3, inst2, fibA, PTm.subst_mul, Syn.subst_subst]
  congr 1
  · first
    | (simp; done)
    | (simp [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; done)
  · congr 1; funext l; fin_cases l <;> simp

theorem fibA_at (F : PTm 2) (i r g y : PTm k) :
    Γ ⊢[PRAAx] inst3 (fibA F) i r (pairT g y) ≐ eqb g r * inst2 F i y := by
  rw [inst3_fibA]
  exact congrMul (Common.congrEqb (fst_pair g y) (.eqRefl r)) (congrInst2 F (.eqRefl i) (snd_pair g y))

/-- `F(fst w, snd w)`, a body that ignores its index: over `0 = r`, `1 = w`. -/
def cstK (F : PTm 2) : PTm 2 := Syn.subst ![fstT (var 1), sndT (var 1)] F

theorem inst2_cstK (F : PTm 2) (r w : PTm k) : inst2 (cstK F) r w = inst2 F (fstT w) (sndT w) := by
  simp only [inst2, cstK, Syn.subst_subst]; congr 1; funext l; fin_cases l <;> simp

/-- The row of `i`: `Σ_{r<Q} [g = r] · F(i, y) = F(i, y)` for `g < Q`. -/
theorem fib_row (F : PTm 2) {Q g : PTm k} (i y : PTm k) (hg : Γ ⊢[PRAAx] lt g Q) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (fibA F))) Q (pairT i (pairT g y)) ≐ inst2 F i y := by
  refine ga_sum_delta_const (rowB (fibA F)) hg (.allI (.impI ?_))
  simp only [shift_pairT, ga_sh_inst2, inst2_rowB]
  exact (congrInst3 (fibA F) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans (fibA_at F _ _ _ _)

/-- `Σ_{j<Qd} [j mod Q = g] · F(j div Q, y) = Σ_{b<d} F(b, y)` for `Q ≥ 1`, `g < Q`. -/
theorem fib_collapse (F : PTm 2) {Q g : PTm k} (d y : PTm k) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hg : Γ ⊢[PRAAx] lt g Q) :
    Γ ⊢[PRAAx] ap2 (sumF (fibB F)) (Q * d) (pairT (pairT Q g) y) ≐ ap2 (sumF F) d y := by
  refine (congrAp2 (sumF (fibB F)) (mul_comm Q d) (.eqRefl _)).eqTrans ?_
  refine (sum_congr_bounded _ (BlockSum.flatB (fibA F)) _ (pairT Q (pairT g y)) _
    (.allI (.impI ?_))).eqTrans ?_
  · simp only [shift_pairT]
    refine (fibB_at F _ _ _ _).eqTrans ((congrMul (ct_eqb_comm _ _) (.eqRefl _)).eqTrans ?_)
    exact ((BlockSum.flat_at (fibA F) _ _ _).eqTrans (fibA_at F _ _ _ _)).eqSymm
  refine (BlockSum.flatten (fibA F) hQ).eqTrans (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  simp only [shift_pairT]
  exact (oB_at (fibA F) _ _ _).eqTrans (fib_row F _ _ (Order.shift_lt hg).wk)

/-- **Target 2**: `Σ_{n<Qd} [n mod Q = g] · F(n mod d, y) = Σ_{b<d} F(b, y)` for coprime `Q, d ≥ 1` and
`g < Q` (the table read through `twistB_at`). -/
theorem crt_fiber_sum (F : PTm 2) {Q d g : PTm k} (y : PTm k) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (hg : Γ ⊢[PRAAx] lt g Q) :
    Γ ⊢[PRAAx] ap2 (sumF (twistB F)) (Q * d) (pairT (pairT Q d) (pairT g y)) ≐ ap2 (sumF F) d y := by
  refine (sum_congr_bounded _ (crtB (fibB F)) _ (pairT (pairT Q d) (pairT (pairT Q g) y)) _
    (.allI (.impI ?_))).eqTrans
      ((crt_transport hQ hd hc (fibB F) (pairT (pairT Q g) y)).eqTrans (fib_collapse F d y hQ hg))
  simp only [shift_pairT]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift (Q * d)) :: Γ.map Fm.shift
  have hQ' : Δ ⊢[PRAAx] Syn.shift Q ≐ succ (pred (Syn.shift Q)) := (Common.pos_shift hQ).wk
  have rq := crt_sig_rq hQ' (var 0) (Syn.shift d)
  refine (twistB_at F _ _ _ _ _).eqTrans (.eqSymm ?_)
  refine (crtB_at (fibB F) _ _ _ _).eqTrans ((fibB_at F _ _ _ _).eqTrans ?_)
  exact congrMul (Common.congrEqb rq.andE₁ (.eqRefl _)) (congrInst2 F rq.andE₂ (.eqRefl _))

/-! ## Target 3: the twisted quadratic tables have mean zero -/

section Twist

variable {Q d g : PTm k} (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hp : Γ ⊢[PRAAx] Primes.prime d)
  (hodd : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (hg : Γ ⊢[PRAAx] lt g Q)
include hQ hp hodd hc hg

/-- `Σ_{n<Qd} [n mod Q = g] · χp(n mod d) = h` for an odd prime `d = 2h + 1` coprime to `Q`, `g < Q`. -/
theorem twist_mean_pos :
    Γ ⊢[PRAAx] ap2 (sumF (twistB quadP)) (Q * d) (pairT (pairT Q d) (pairT g d)) ≐ half d :=
  (crt_fiber_sum quadP d hQ (prime_eq_succ_pred hp) hc hg).eqTrans (quad_orth_pos hp hodd)

/-- `Σ_{n<Qd} [n mod Q = g] · χm(n mod d) = h`. -/
theorem twist_mean_neg :
    Γ ⊢[PRAAx] ap2 (sumF (twistB quadM)) (Q * d) (pairT (pairT Q d) (pairT g d)) ≐ half d :=
  (crt_fiber_sum quadM d hQ (prime_eq_succ_pred hp) hc hg).eqTrans (quad_orth_neg hp hodd)

/-- **Target 3**, the signed reading: over each residue class `g` modulo `Q`, the twisted character table
`n ↦ χ(n mod d)` has mean zero, i.e. its positive and negative parts have equal sums. -/
theorem twist_mean_zero :
    Γ ⊢[PRAAx] ap2 (sumF (twistB quadP)) (Q * d) (pairT (pairT Q d) (pairT g d)) ≐
      ap2 (sumF (twistB quadM)) (Q * d) (pairT (pairT Q d) (pairT g d)) :=
  (twist_mean_pos hQ hp hodd hc hg).eqTrans (twist_mean_neg hQ hp hodd hc hg).eqSymm

end Twist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
