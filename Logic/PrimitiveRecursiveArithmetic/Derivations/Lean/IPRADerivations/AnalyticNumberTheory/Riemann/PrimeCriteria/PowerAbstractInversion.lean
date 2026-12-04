import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerDivisorRow

/-!
# Möbius inversion from an abstract row identity (`riemann_ipra_prime_criteria_2026-11-20`, `thm:powerdivisor`)

Packet: `analytic-number-theory/riemann_ipra_prime_criteria_2026-11-20`, `new-growth.tex`, proof of Theorem
`thm:powerdivisor`: "substitute the first into the right side … and group pairs by `s = de`. The coefficient of
`A(⌊N/s^h⌋)` is `Σ_{d∣s} μ(d) = [s = 1]` … To verify inversion [for residues], a product `s = de` is a unit exactly when
both factors are units, and the residue selected in two steps is `b_s`. Thus every surviving coefficient reduces to the
same divisor sum as before."

The column argument of the finite inversion only uses the row identity
`sg(d) R(d) = Σ_{m≤N} [d ∣ m] sg(m) sg(d) G(m)`. This module proves the inversion from that identity, for
arbitrary bodies `R(d)` (the row values) and `G(m)` (the column terms) at the parameter `P = ⟨⟨N, h⟩, y⟩`;
`PowerDivisorInversion` (the rows `B_h(⌊N/d^h⌋)` of one coefficient body) and `PowerResidueInversion` are
instances. The parameter `Zp`, the weights `wP`, `wN` and their column sums (`kB_mu`) are stated first, in
the namespace `PowerDivisorInversion`:

* `RowHyp`: the row identity `R(d) = Σ_{m<N+1} [d ∣ m] sg(m) G(m)` for every `d ≥ 1`, in every context extending the
  shifted one (a schema, since it is used under the bound variable `d`);
* `rs_columns_g`: `Σ_{d<N+1} sg(d) w(d) R(d) = Σ_{m<N+1} sg(m) G(m) Σ_{d<N+1} sg(d)[d ∣ m] w(d)` (`Core/Fubini`);
* `inversion_g`: `Σ_{d≤N} μ⁺(d) R(d) = Σ_{d≤N} μ⁻(d) R(d) + T` whenever `G(1) = T` and `T = 0` at `N = 0`
  (`MobiusBounds.cancel_gen`).

The progression rows (`PowerResidueInversion`) instantiate `R(d) = [gcd(d^h, q) = 1] B_{h;q,b_{d^h}}(⌊N/d^h⌋)` and
`G(m) = [gcd(m^h, q) = 1] A_{q,b_{m^h}}(⌊N/m^h⌋)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorInversion

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds (GP GN G_at congrMu)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN congrEqb' congrSg)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (w : PTm 2)

/-! ## The parameter, the weights `μ^±` and their column sums -/

/-- The parameter `⟨⟨N, h⟩, y⟩`. -/
abbrev Zp (N h y : PTm n) : PTm n := pairT (pairT N h) y

/-- `sg(d)[d ∣ m] w(d)` over `0 = d`, `1 = ⟨m, ⟨⟨N, h⟩, y⟩⟩`. -/
def kB : PTm 2 := (sg (var 0) * eqb (rem (fstT (var 1)) (var 0)) zero) * Syn.subst ![var 0, sndT (var 1)] w

theorem inst2_kB (d P : PTm n) : inst2 (kB w) d P =
    (sg d * eqb (rem (fstT P) d) zero) * inst2 w d (sndT P) := by
  simp only [inst2, kB, PTm.subst_mul, subst_reindex2]
  simp

/-- `μ⁺_{N+1}(d)` over `0 = d`, `1 = ⟨⟨N, h⟩, y⟩`. -/
abbrev wP : PTm 2 := muP (succ (fstT (fstT (var 1)))) (var 0)
/-- `μ⁻_{N+1}(d)`. -/
abbrev wN : PTm 2 := muN (succ (fstT (fstT (var 1)))) (var 0)

theorem pB_at (b : PTm 3) (m M Z : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB b) m (pairT M Z) ≐ ap2 (sumF (colB b)) M (pairT m Z) :=
  LeanProofs.IPRA.pB_at b m M Z

/-- The column sums of `μ^±` are the divisor sums `Σ_{d ∣ m} μ^±(d)` of `MobiusBounds`. -/
theorem kB_mu (m N h y : PTm n) :
    Γ ⊢[PRAAx] (ap2 (sumF (kB wP)) (succ N) (pairT m (Zp N h y)) ≐ ap2 (sumF GP) (succ N) (pairT (succ N) m)) ⋏
      (ap2 (sumF (kB wN)) (succ N) (pairT m (Zp N h y)) ≐ ap2 (sumF GN) (succ N) (pairT (succ N) m)) := by
  have hz : ∀ (Δ : List (Fm PTm (n + 1))) (d : PTm (n + 1)),
      Δ ⊢[PRAAx] (inst2 (kB wP) d (pairT (Syn.shift m) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y))) ≐
          inst2 GP d (pairT (succ (Syn.shift N)) (Syn.shift m))) ⋏
        (inst2 (kB wN) d (pairT (Syn.shift m) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y))) ≐
          inst2 GN d (pairT (succ (Syn.shift N)) (Syn.shift m))) := by
    intro Δ d
    rw [inst2_kB, inst2_kB]
    have g := G_at (Γ := Δ) d (succ (Syn.shift N)) (Syn.shift m)
    have f1 : Δ ⊢[PRAAx] fstT (pairT (Syn.shift m) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y))) ≐ Syn.shift m :=
      fst_pair _ _
    have f2 : Δ ⊢[PRAAx] succ (fstT (fstT (sndT (pairT (Syn.shift m) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y)))))) ≐
        succ (Syn.shift N) :=
      congrSucc (Prf.fstE ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
    have c := congrMu (Γ := Δ) (d := d) f2
    have e : Δ ⊢[PRAAx] sg d * eqb (rem (fstT (pairT (Syn.shift m) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y)))) d) zero ≐
        sg d * eqb (rem (Syn.shift m) d) zero :=
      congrMul (.eqRefl _) (congrEqb' (congrAp2 remF f1 (.eqRefl _)) (.eqRefl _))
    refine .andI ?_ ?_
    · have hw : inst2 (wP : PTm 2) d (sndT (pairT (Syn.shift m) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y)))) =
          muP (succ (fstT (fstT (sndT (pairT (Syn.shift m) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y))))))) d := by
        simp [inst2]
      rw [hw]
      exact (congrMul e (Prf.andE₁ c)).eqTrans (Prf.andE₁ g).eqSymm
    · have hw : inst2 (wN : PTm 2) d (sndT (pairT (Syn.shift m) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y)))) =
          muN (succ (fstT (fstT (sndT (pairT (Syn.shift m) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y))))))) d := by
        simp [inst2]
      rw [hw]
      exact (congrMul e (Prf.andE₂ c)).eqTrans (Prf.andE₂ g).eqSymm
  have sh : Syn.shift (pairT m (Zp N h y)) = pairT (Syn.shift m) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y)) := by
    simp [Syn.shift]
  have sh2 : Syn.shift (pairT (succ N) m) = pairT (succ (Syn.shift N)) (Syn.shift m) := by simp [Syn.shift]
  refine .andI (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))) (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  · rw [sh, sh2]; exact Prf.andE₁ (hz _ _)
  · rw [sh, sh2]; exact Prf.andE₂ (hz _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorInversion

namespace LeanProofs.IPRA.AnalyticNumberTheory.PowerAbstractInversion

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorInversion (Zp kB inst2_kB wP wN pB_at kB_mu)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds (GP GN G_at cancel_gen congrMu)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN congrEqb' congrSg)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eqb_comm')
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (sum_add2)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorRow
  (reindex_positive_multiples inst2_scaledPositiveBody inst2_divisorIndicatorBody scaledPositive_at)
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

variable (G R w : PTm 2)

/-! ## The bodies -/

/-- `sg(d) w(d) R(d)` over `0 = d`, `1 = P`. -/
def rBg : PTm 2 := sg (var 0) * w * R

/-- `Σ_{d<N+1} sg(d) w(d) R(d)`. -/
abbrev RSg (N h y : PTm n) : PTm n := ap2 (sumF (rBg R w)) (succ N) (Zp N h y)

/-- `(sg(d) w(d)) ([d ∣ m] sg(m) G(m))` over `0 = d`, `1 = m`, `2 = P`. -/
def a3g : PTm 3 := (sg (var 0) * Syn.subst ![var 0, var 2] w) *
  (eqb (rem (var 1) (var 0)) zero * sg (var 1) * Syn.subst ![var 1, var 2] G)

/-- `[d ∣ m] sg(m) G(m)` over `0 = m`, `1 = ⟨d, P⟩`. -/
def dmBg : PTm 2 := eqb (rem (var 0) (fstT (var 1))) zero * sg (var 0) * Syn.subst ![var 0, sndT (var 1)] G

theorem inst2_rBg (d P : PTm n) : inst2 (rBg R w) d P = sg d * inst2 w d P * inst2 R d P := by
  simp [inst2, rBg]

theorem inst3_a3g (d m P : PTm n) : inst3 (a3g G w) d m P = (sg d * inst2 w d P) *
    (eqb (rem m d) zero * sg m * inst2 G m P) := by
  simp only [inst3, a3g, PTm.subst_mul, subst_reindex2]
  simp

theorem inst2_dmBg (m W : PTm n) :
    inst2 (dmBg G) m W = eqb (rem m (fstT W)) zero * sg m * inst2 G m (sndT W) :=
  inst2_divisorIndicatorBody G m W

/-- The row identity `R(d) = Σ_{m<N+1} [d ∣ m] sg(m) G(m)` for `d ≥ 1`, in every context `Δ ⊇ Θ`. -/
def RowHyp {k : ℕ} (Θ : List (Fm PTm k)) (N h y : PTm k) : Prop :=
  (Δ : List (Fm PTm k)) → (d : PTm k) → Θ ⊆ Δ → (Δ ⊢[PRAAx] d ≐ succ (pred d)) →
    (Δ ⊢[PRAAx] inst2 R d (Zp N h y) ≐ ap2 (sumF (dmBg G)) (succ N) (pairT d (Zp N h y)))

/-! ## Reindexing a row by the multiples of `d` -/

/-- `sg(k) G(dk)` over `0 = k`, `1 = ⟨d, P⟩`. -/
def hBg : PTm 2 := sg (var 0) * Syn.subst ![fstT (var 1) * var 0, sndT (var 1)] G

theorem inst2_hBg (k W : PTm n) : inst2 (hBg G) k W = sg k * inst2 G (fstT W * k) (sndT W) :=
  inst2_scaledPositiveBody G k W

theorem hBg_at (k d P : PTm n) : Γ ⊢[PRAAx] inst2 (hBg G) k (pairT d P) ≐ sg k * inst2 G (d * k) P :=
  scaledPositive_at G k d P

/-- `Σ_{e<N} sg(e+1) G(d(e+1)) = Σ_{m<N+1} [d ∣ m] sg(m) G(m)` for `d ≥ 1`, when `G(m) = 0` for `m > N`. -/
theorem multiples_g {d N h y : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hz : (Δ : List (Fm PTm (n + 1))) → (t : PTm (n + 1)) → Γ.map Fm.shift ⊆ Δ →
      (Δ ⊢[PRAAx] lt (Syn.shift N) t) → (Δ ⊢[PRAAx] inst2 G t (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y)) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF (shiftBody (hBg G))) N (pairT d (Zp N h y)) ≐
      ap2 (sumF (dmBg G)) (succ N) (pairT d (Zp N h y)) := by
  refine reindex_positive_multiples G N (Zp N h y) hd ?_
  simp only [Zp, shift_pairT]
  exact hz (Γ.map Fm.shift) _ (List.Subset.refl _) (le_add_right _ _)

/-! ## Rows -/

/-- Row `d`: `sg(d) w(d) R(d) = Σ_{m<N+1} a3(d, m)`. -/
theorem row_pt_g {N h y : PTm n} (hrow : RowHyp G R Γ N h y) (d : PTm n) :
    Γ ⊢[PRAAx] inst2 (rBg R w) d (Zp N h y) ≐ ap2 (sumF (rowB (a3g G w))) (succ N) (pairT d (Zp N h y)) := by
  rw [inst2_rBg]
  let P := Zp N h y
  let W := pairT d P
  let K := sg d * inst2 w d P
  have factored : Γ ⊢[PRAAx] ap2 (sumF (rowB (a3g G w))) (succ N) W ≐
      K * ap2 (sumF (dmBg G)) (succ N) W := by
    refine sum_scale_bounded _ _ _ _ W W (.allI (.impI ?_))
    have shiftK : Syn.shift K = sg (Syn.shift d) * inst2 w (Syn.shift d) (Syn.shift P) := by
      simp [K, Syn.shift]
    rw [show Syn.shift W = pairT (Syn.shift d) (Syn.shift P) from shift_pairT _ _, shiftK, inst2_rowB]
    let Δ := lt (var 0) (Syn.shift (succ N)) :: Γ.map Fm.shift
    have hd := fst_pair (Γ := Δ) (Syn.shift d) (Syn.shift P)
    have hp := snd_pair (Γ := Δ) (Syn.shift d) (Syn.shift P)
    refine (congrInst3 (a3g G w) hd (.eqRefl _) hp).eqTrans ?_
    rw [inst3_a3g, inst2_dmBg]
    exact congrMul (.eqRefl _) ((congrMul
      (congrMul (congrEqb' (congrAp2 remF (.eqRefl _) hd) (.eqRefl _)) (.eqRefl _))
      (congrInst2 G (.eqRefl _) hp)).eqSymm)
  refine (Prf.orE (lt_or_le zero d) ?_ ?_).eqTrans factored.eqSymm
  · exact congrMul (.eqRefl _) (hrow _ d (List.subset_cons_self _ _) (pos_of_one_le Prf.hyp0))
  · have hd : (le d zero :: Γ) ⊢[PRAAx] d ≐ zero := (monus_zero d).eqSymm.eqTrans Prf.hyp0
    have hK : (le d zero :: Γ) ⊢[PRAAx] K ≐ zero :=
      mul_eq_zero_of_left ((congrSg hd).eqTrans sg_zero)
    exact (mul_eq_zero_of_left hK).eqTrans (mul_eq_zero_of_left hK).eqSymm

/-! ## Columns -/

/-- Column `m`: `Σ_{d<N+1} a3(d, m) = sg(m) G(m) · Σ_{d<N+1} sg(d)[d ∣ m] w(d)`. -/
theorem col_pt_g (m N h y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (colB (a3g G w))) (succ N) (pairT m (Zp N h y)) ≐
      (sg m * inst2 G m (Zp N h y)) * ap2 (sumF (kB w)) (succ N) (pairT m (Zp N h y)) := by
  let P := Zp N h y
  let W := pairT m P
  refine sum_scale_bounded _ _ _ _ W W (.allI (.impI ?_))
  have shiftK : Syn.shift (sg m * inst2 G m P) =
      sg (Syn.shift m) * inst2 G (Syn.shift m) (Syn.shift P) := by simp [Syn.shift]
  rw [show Syn.shift W = pairT (Syn.shift m) (Syn.shift P) from shift_pairT _ _, shiftK, inst2_colB]
  let Δ := lt (var 0) (Syn.shift (succ N)) :: Γ.map Fm.shift
  have hm := fst_pair (Γ := Δ) (Syn.shift m) (Syn.shift P)
  have hp := snd_pair (Γ := Δ) (Syn.shift m) (Syn.shift P)
  have entry : Δ ⊢[PRAAx] inst2 (kB w) (var 0) (pairT (Syn.shift m) (Syn.shift P)) ≐
      (sg (var 0) * eqb (rem (Syn.shift m) (var 0)) zero) * inst2 w (var 0) (Syn.shift P) := by
    rw [inst2_kB]
    exact congrMul (congrMul (.eqRefl _) (congrEqb' (congrAp2 remF hm (.eqRefl _)) (.eqRefl _)))
      (congrInst2 w (.eqRefl _) hp)
  refine (congrInst3 (a3g G w) (.eqRefl _) hm hp).eqTrans (Prf.eqTrans ?_ (congrMul (.eqRefl _) entry).eqSymm)
  rw [inst3_a3g]
  ipra_ring

/-- `Σ_{d<N+1} sg(d) w(d) R(d) = Σ_{m<N+1} sg(m) G(m) · Σ_{d<N+1} sg(d)[d ∣ m] w(d)`. -/
theorem rs_columns_g {N h y : PTm n}
    (hrow : RowHyp G R (Γ.map Fm.shift) (Syn.shift N) (Syn.shift h) (Syn.shift y)) :
    Γ ⊢[PRAAx] RSg R w N h y ≐ ap2 (sumF (pB (a3g G w))) (succ N) (pairT (succ N) (Zp N h y)) := by
  have r : Γ ⊢[PRAAx] RSg R w N h y ≐ ap2 (sumF (oB (a3g G w))) (succ N) (pairT (succ N) (Zp N h y)) := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [show Syn.shift (Zp N h y) = Zp (Syn.shift N) (Syn.shift h) (Syn.shift y) by simp [Syn.shift],
      show Syn.shift (pairT (succ N) (Zp N h y)) = pairT (succ (Syn.shift N)) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y)) by
        simp [Syn.shift]]
    have hr' : RowHyp G R (lt (var 0) (Syn.shift (succ N)) :: Γ.map Fm.shift) (Syn.shift N) (Syn.shift h) (Syn.shift y) :=
      fun Δ d s hd => hrow Δ d (fun _ hx => s (List.mem_cons_of_mem _ hx)) hd
    exact (row_pt_g G R w hr' (var 0)).eqTrans (oB_at (a3g G w) _ _ _).eqSymm
  exact r.eqTrans (fubini (a3g G w) (succ N) (succ N) (Zp N h y))

/-! ## The inversion -/

/-- The delta term `sg(m) G(m)`. -/
abbrev sGBg : PTm 2 := sg (var 0) * G

theorem inst2_sGBg (m P : PTm n) : inst2 (sGBg G) m P = sg m * inst2 G m P := by simp [inst2]

/-- Column `m ≤ N` of the difference: `col⁺(m) = col⁻(m) + [m = 1] sg(m) G(m)`. -/
theorem col_cancel_g {m N h y : PTm n} (hm : Γ ⊢[PRAAx] lt m (succ N)) :
    Γ ⊢[PRAAx] inst2 (pB (a3g G wP)) m (pairT (succ N) (Zp N h y)) ≐
      inst2 (pB (a3g G wN)) m (pairT (succ N) (Zp N h y)) + inst2 (dB (sGBg G)) m (pairT one (Zp N h y)) := by
  have cp := (pB_at (Γ := Γ) (a3g G wP) m (succ N) (Zp N h y)).eqTrans
    ((col_pt_g G wP m N h y).eqTrans (congrMul (.eqRefl _) (Prf.andE₁ (kB_mu m N h y))))
  have cn := (pB_at (Γ := Γ) (a3g G wN) m (succ N) (Zp N h y)).eqTrans
    ((col_pt_g G wN m N h y).eqTrans (congrMul (.eqRefl _) (Prf.andE₂ (kB_mu m N h y))))
  have dl : Γ ⊢[PRAAx] inst2 (dB (sGBg G)) m (pairT one (Zp N h y)) ≐ eqb one m * (sg m * inst2 G m (Zp N h y)) := by
    rw [inst2_dB, inst2_sGBg]
    exact congrMul (congrEqb' (fst_pair _ _) (.eqRefl _))
      (congrMul (.eqRefl _) (congrInst2 G (.eqRefl _) (snd_pair _ _)))
  refine cp.eqTrans (Prf.eqTrans ?_ (congrAdd cn dl).eqSymm)
  refine .orE (lt_or_le zero m) ?_ ?_
  · let C : List (Fm PTm n) := lt zero m :: Γ
    have hk : C ⊢[PRAAx] m ≐ succ (pred m) := pos_of_one_le Prf.hyp0
    have cg := cancel_gen (Γ := C) hk (N := succ N) (K := succ N) hm.wk hm.wk
    refine (congrMul (.eqRefl _) cg).eqTrans ((mul_add _ _ _).eqTrans (congrAdd (.eqRefl _) ?_))
    exact (mul_comm _ _).eqTrans (congrMul (eqb_comm' m one) (.eqRefl _))
  · let C : List (Fm PTm n) := le m zero :: Γ
    have hz : C ⊢[PRAAx] m ≐ zero := (monus_zero m).eqSymm.eqTrans Prf.hyp0
    have hX : C ⊢[PRAAx] sg m * inst2 G m (Zp N h y) ≐ zero :=
      mul_eq_zero_of_left ((congrSg hz).eqTrans sg_zero)
    refine (mul_eq_zero_of_left hX).eqTrans ?_
    refine (Prf.eqTrans ?_ (congrAdd (mul_eq_zero_of_left hX)
      (mul_eq_zero_of_right hX)).eqSymm)
    exact (add_zero _).eqSymm

/-- Abstract finite inversion: `Σ_{d≤N} μ⁺(d) R(d) = Σ_{d≤N} μ⁻(d) R(d) + T` from the row identity, `G(1) = T` and
`T = 0` at `N = 0`. -/
theorem inversion_g {N h y T : PTm n}
    (hrow : RowHyp G R (Γ.map Fm.shift) (Syn.shift N) (Syn.shift h) (Syn.shift y))
    (hG1 : Γ ⊢[PRAAx] inst2 G one (Zp N h y) ≐ T) (hT0 : (le N zero :: Γ) ⊢[PRAAx] T ≐ zero) :
    Γ ⊢[PRAAx] RSg R wP N h y ≐ RSg R wN N h y + T := by
  refine (rs_columns_g G R wP hrow).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAdd (rs_columns_g G R wN hrow).eqSymm (.eqRefl _))
  have sp := sum_add2 (Γ := Γ) (pB (a3g G wN)) (dB (sGBg G)) (pB (a3g G wP)) (K := succ N)
    (x := pairT (succ N) (Zp N h y)) (x' := pairT one (Zp N h y)) (z := pairT (succ N) (Zp N h y))
    (.allI (.impI (by
      rw [show Syn.shift (pairT (succ N) (Zp N h y)) =
          pairT (succ (Syn.shift N)) (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y)) by simp [Syn.shift],
        show Syn.shift (pairT one (Zp N h y)) = pairT one (Zp (Syn.shift N) (Syn.shift h) (Syn.shift y)) by
          simp [Syn.shift]]
      have hm : (lt (var 0) (Syn.shift (succ N)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (succ (Syn.shift N)) := by
        have b := (Prf.hyp0 : (lt (var 0) (Syn.shift (succ N)) :: Γ.map Fm.shift) ⊢[PRAAx] _)
        simpa [Syn.shift] using b
      exact col_cancel_g G hm)))
  refine sp.eqTrans (congrAdd (.eqRefl _) ?_)
  refine .orE (lt_or_le zero N) ?_ ?_
  · have h1 : (lt zero N :: Γ) ⊢[PRAAx] lt one (succ N) := Order.lt_succ_of_le Prf.hyp0
    refine (sum_delta (sGBg G) h1).eqTrans ?_
    rw [inst2_sGBg]
    exact ((congrMul (sg_succ _) hG1.wk).eqTrans (one_mul _))
  · have h0 : (le N zero :: Γ) ⊢[PRAAx] le (succ N) one := Common.succ_le_succ Prf.hyp0
    exact (sum_delta_zero (sGBg G) h0).eqTrans hT0.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.PowerAbstractInversion
