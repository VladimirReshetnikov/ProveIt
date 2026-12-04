import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.SymmetrySum
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.ComparisonEnvelope

/-!
# From the additive logarithm to the harmonic logarithm (`pnt_ipra_constructive_2026-11-14`, towards `sb:symmetry-bound`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `pnt_ipra.tex` §"Rational logarithm intervals" and
`selberg.tex`, Lemma `sb:symmetry`. The exact Selberg identity (`SymmetrySum`) is stated for the completely additive
`L_w` of the harmonic weight `w(p) = λ_K(p)` (`HarmonicChebyshev.wt`), while the analytic estimates
(`HarmonicLogSquareSum`, `SelbergComparison`) are stated for the harmonic logarithm itself, `u_k = F λ_K(k)`.
The two agree up to `k/K` (`HarmonicChebyshev.harmonic_lw_bounds`):

  `L_w(k) ≤ u_k ≤ L_w(k) + k ⌊F/K⌋`.

This module transfers that to the square sums `B(m) = Σ_{k≤m} L_w(k)²` and `Q(m) = Σ_{k≤m} u_k²`:

* `sum_le_add_const`: a pointwise `f ≤ g + c` sums to `Σ f ≤ Σ g + N c`;
* `bridge_lo`: `B(m) ≤ Q(m)`;
* `bridge_hi`: `Q(m) ≤ B(m) + m · 2m ⌊F/K⌋ u_m` (`u² ≤ L² + 2 m q u_m` pointwise), i.e. an error `O(m² λ(m)/K)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.WeightBridge

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono wt harmonic_lw_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (U U_paired QB Qs inst2_QB)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory (bS inst2_bS Bs)
open LeanProofs.IPRA.AnalyticNumberTheory.SymmetrySum (bL inst2_bL)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lw)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## A sum with an additive constant -/

/-- `g(k, fst z) + snd z`. -/
def gcB (g : PTm 2) : PTm 2 := Syn.subst ![var 0, fstT (var 1)] g + sndT (var 1)
/-- `snd z`. -/
abbrev sndB : PTm 2 := sndT (var 1)

theorem inst2_gcB (g : PTm 2) (k z : PTm n) : inst2 (gcB g) k z = inst2 g k (fstT z) + sndT z := by
  have hg : Syn.subst ![k, z] (Syn.subst ![var 0, fstT (var 1)] g) = inst2 g k (fstT z) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext i; fin_cases i <;> simp
  simp only [inst2, gcB, PTm.subst_add, hg]
  simp
theorem inst2_sndB (k z : PTm n) : inst2 sndB k z = sndT z := by simp [inst2]

/-- A pointwise `f(k) ≤ g(k) + c` for `k < N` gives `Σ_{k<N} f ≤ Σ_{k<N} g + N c`. -/
theorem sum_le_add_const (f g : PTm 2) {x y c N : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y) + Syn.shift c))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N x) (ap2 (sumF g) N y + N * c) := by
  have hs := sum_scaled_le_weighted_pair f g (var 1) one one one x y c N (.allI (.impI (by
    rw [show Syn.shift (one : PTm n) = one by simp [Syn.shift],
      show inst2 (var 1 : PTm 2) (var 0) (Syn.shift c) = Syn.shift c by simp [inst2]]
    exact le_congr (one_mul _).eqSymm (congrAdd (one_mul _) (one_mul _)).eqSymm
      (Prf.impE h.allOpen.wk Prf.hyp0))))
  exact le_congr (one_mul _) (congrAdd (one_mul _) ((one_mul _).eqTrans (sum_const_param N c))) hs

theorem sum_ordered_error (f g : PTm 2) {x y c N : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (le (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)) ⋏
        le (inst2 g (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x) + Syn.shift c)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N x) (ap2 (sumF g) N y) ⋏
      le (ap2 (sumF g) N y) (ap2 (sumF f) N x + N * c) :=
  .andI (sum_le_params f g x y N (.allI (.impI (.andE₁ (.impE h.allOpen.wk Prf.hyp0)))))
    (sum_le_add_const g f (.allI (.impI (.andE₂ (.impE h.allOpen.wk Prf.hyp0)))))

theorem shift_weight_bounds {m K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hmL : Γ ⊢[PRAAx] le (K * m) L) :
    Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift K) ⋏ le (Syn.shift K * Syn.shift m) (Syn.shift L) :=
  .andI (by simpa [Fm.shift, Syn.shift] using hK.shift) (by simpa [Fm.shift, Syn.shift] using hmL.shift)

theorem harmonic_weight_mono {a b K : PTm n} (F : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (U a K F) (U b K F) :=
  Order.monus_le_of_le_add (le_trans (S_mono F (le_scale K h)) (Common.le_add_monus _ _))

/-! ## Pointwise comparison -/

theorem qb_at (k K F : PTm n) :
    Γ ⊢[PRAAx] inst2 QB k (pairT K F) ≐ U (succ k) K F * U (succ k) K F := by
  rw [inst2_QB]
  exact congrMul (U_paired (succ k) K F) (U_paired (succ k) K F)

/-- At a positive index, the harmonic logarithm and the weighted Mangoldt sum differ by at most `k ⌊F/K⌋`. -/
theorem lw_u_bounds {k K L : PTm n} (hk : Γ ⊢[PRAAx] le one k) (hK : Γ ⊢[PRAAx] le one K)
    (hkL : Γ ⊢[PRAAx] le (K * k) L) :
    Γ ⊢[PRAAx] le (Lw wt k (pairT K (fact L))) (U k K (fact L)) ⋏
      le (U k K (fact L)) (Lw wt k (pairT K (fact L)) + k * quo (fact L) K) := by
  have h := harmonic_lw_bounds hk hK hkL
  exact .andI (le_of_add_le_add_right
      (le_trans h.andE₁ (le_congr (.eqRefl _) (add_comm _ _) (Common.le_add_monus _ _))))
    (Order.monus_le_of_le_add (le_congr (.eqRefl _) (add_assoc _ _ _) h.andE₂))

/-- `L_w(k+1) ≤ u_{k+1}`. -/
theorem lw_le_u {k K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hkL : Γ ⊢[PRAAx] le (K * succ k) L) :
    Γ ⊢[PRAAx] le (Lw wt (succ k) (pairT K (fact L))) (U (succ k) K (fact L)) :=
  (lw_u_bounds (Common.one_le_succ k) hK hkL).andE₁

/-- `u_{k+1} ≤ L_w(k+1) + (k+1) ⌊F/K⌋`. -/
theorem u_le_lw {k K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hkL : Γ ⊢[PRAAx] le (K * succ k) L) :
    Γ ⊢[PRAAx] le (U (succ k) K (fact L)) (Lw wt (succ k) (pairT K (fact L)) + succ k * quo (fact L) K) :=
  (lw_u_bounds (Common.one_le_succ k) hK hkL).andE₂

/-- `L_w(k+1)² ≤ u_{k+1}²`. -/
theorem pt_lo {k K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hkL : Γ ⊢[PRAAx] le (K * succ k) L) :
    Γ ⊢[PRAAx] le (Lw wt (succ k) (pairT K (fact L)) * Lw wt (succ k) (pairT K (fact L)))
      (U (succ k) K (fact L) * U (succ k) K (fact L)) :=
  le_mul2 (lw_le_u hK hkL) (lw_le_u hK hkL)

/-- `u_{k+1}² ≤ L_w(k+1)² + 2 m ⌊F/K⌋ u_m` for `k + 1 ≤ m`, `Km ≤ L`. -/
theorem pt_hi {k K L m : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hkm : Γ ⊢[PRAAx] le (succ k) m)
    (hmL : Γ ⊢[PRAAx] le (K * m) L) :
    Γ ⊢[PRAAx] le (U (succ k) K (fact L) * U (succ k) K (fact L))
      (Lw wt (succ k) (pairT K (fact L)) * Lw wt (succ k) (pairT K (fact L)) +
        two * (m * (quo (fact L) K * U m K (fact L)))) := by
  have bounds := lw_u_bounds (Common.one_le_succ k) hK (le_trans (le_scale K hkm) hmL)
  have hu := harmonic_weight_mono (fact L) (K := K) hkm
  have hq := mul_le_mul_right (quo (fact L) K) hkm
  have hprod := le_mul2 hq (Common.add_le_add hu (le_trans bounds.andE₁ hu))
  ipra_le (𝔞 (U (succ k) K (fact L)) + 𝔞 (Lw wt (succ k) (pairT K (fact L)))) * sl bounds.andE₂ + sl hprod

/-! ## The square sums -/

private theorem bridge_bounds {m K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hmL : Γ ⊢[PRAAx] le (K * m) L) :
    Γ ⊢[PRAAx] le (Bs (bL wt) m (pairT K (fact L))) (Qs m K (fact L)) ⋏
      le (Qs m K (fact L))
        (Bs (bL wt) m (pairT K (fact L)) + m * (two * (m * (quo (fact L) K * U m K (fact L))))) := by
  have h := shift_weight_bounds hK hmL
  refine sum_ordered_error (bS (bL wt)) QB (.allI (.impI ?_))
  rw [shift_pairT, shift_fact', inst2_bS, inst2_bL,
    show Syn.shift (two * (m * (quo (fact L) K * U m K (fact L)))) =
      two * (Syn.shift m * (quo (fact (Syn.shift L)) (Syn.shift K) * U (Syn.shift m) (Syn.shift K) (fact (Syn.shift L))))
      by simp [Syn.shift]]
  have hidx : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ (var 0)) (Syn.shift m) := Prf.hyp0
  have low := pt_lo h.andE₁.wk (le_trans (le_scale _ hidx) h.andE₂.wk)
  have high := pt_hi h.andE₁.wk hidx h.andE₂.wk
  exact .andI (le_congr (.eqRefl _) (qb_at _ _ _).eqSymm low) (le_congr (qb_at _ _ _).eqSymm (.eqRefl _) high)

/-- `B(m) ≤ Q(m)` for `K ≥ 1`, `Km ≤ L`. -/
theorem bridge_lo {m K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hmL : Γ ⊢[PRAAx] le (K * m) L) :
    Γ ⊢[PRAAx] le (Bs (bL wt) m (pairT K (fact L))) (Qs m K (fact L)) :=
  Prf.andE₁ (bridge_bounds hK hmL)

/-- `Q(m) ≤ B(m) + m · 2m ⌊F/K⌋ u_m` for `K ≥ 1`, `Km ≤ L`. -/
theorem bridge_hi {m K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hmL : Γ ⊢[PRAAx] le (K * m) L) :
    Γ ⊢[PRAAx] le (Qs m K (fact L))
      (Bs (bL wt) m (pairT K (fact L)) + m * (two * (m * (quo (fact L) K * U m K (fact L))))) :=
  Prf.andE₂ (bridge_bounds hK hmL)

end LeanProofs.IPRA.AnalyticNumberTheory.WeightBridge

export_ipra AnalyticNumberTheory.WeightBridge (lw_le_u sum_le_add_const u_le_lw)
