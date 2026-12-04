import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Contraction.HeadDeficit

/-!
# Weighted block sums along a chain of blocks (`pnt_ipra_constructive_2026-11-14`, `con:one-step`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `contraction.tex`, proof of Lemma `con:one-step`:
"Place consecutive full blocks of length `H` starting at `s` … On all these blocks the weight `t − u` is at least
`t/2`." Discretely the weight is `u_d` (the harmonic logarithm of the divisor), and on a block `D₂ < d ≤ D₃` it is at
least `u_{D₂}`. For the weighted deficit sum `Σ [D₁ < d ≤ D₂] u_d g` (`HeadDeficit.hgB`):

* `bv_add`: `[D₁ < d ≤ D₃] = [D₁ < d ≤ D₂] + [D₂ < d ≤ D₃]` for `D₁ ≤ D₂ ≤ D₃`;
* `hg_split`: the weighted sum over `(D₁, D₃]` splits at `D₂`;
* `hg_weight`: `u_{D₂} Σ_{D₂<d≤D₃} g ≤ Σ_{D₂<d≤D₃} u_d g` (`u` is monotone, `HarmonicChebyshev.S_mono`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BlockFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (U)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockDeficit (gzB gz_at term_at bv bv_below tw Bs')
open LeanProofs.IPRA.AnalyticNumberTheory.PointDeficit (dg)
open LeanProofs.IPRA.AnalyticNumberTheory.HeadDeficit (hgB hg_at hg_factored)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `[D₁ < d ≤ D₃] = [D₁ < d ≤ D₂] + [D₂ < d ≤ D₃]`. -/
theorem bv_add {d D₁ D₂ D₃ : PTm n} (h12 : Γ ⊢[PRAAx] le D₁ D₂) (h23 : Γ ⊢[PRAAx] le D₂ D₃) :
    Γ ⊢[PRAAx] bv d D₁ D₃ ≐ bv d D₁ D₂ + bv d D₂ D₃ := by
  have first := natEq (BlockSums.bi_split (d := d) h12)
  have last := natEq (BlockSums.bi_split (d := d) h23)
  ipra_lc first + last - natEq (BlockSums.bi_split (d := d) (le_trans h12 h23))

theorem split_alg {s a b c u g : PTm n} (h : Γ ⊢[PRAAx] a ≐ b + c) :
    Γ ⊢[PRAAx] (s * (a * u)) * g ≐ (s * (b * u)) * g + (s * (c * u)) * g := by
  ipra_lc 𝔞 s * 𝔞 u * 𝔞 g * natEq h

abbrev Lay (x D₁ D₂ A Ds K L : PTm n) : PTm n := pairT x (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K (fact L)))

/-- `monus` is monotone in its first argument. -/
theorem monus_le_monus {a b c : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (monus a c) (monus b c) := by
  refine .orE (le_total a c) ?_ ?_
  · exact le_congr (Prf.hyp0 : ((le a c) :: Γ) ⊢[PRAAx] monus a c ≐ zero).eqSymm (.eqRefl _) (zero_le _)
  · have e1 := natEq (eq_add_of_le (Prf.hyp0 : ((le c a) :: Γ) ⊢[PRAAx] le c a))
    have e2 := natEq (eq_add_of_le (le_trans (Prf.hyp0 : ((le c a) :: Γ) ⊢[PRAAx] le c a) h.wk))
    have h' := h.wk (ψ := le c a)
    ipra_le sl h' with e2 - e1

/-- The weighted deficit sum over `(D₁, D₃]` splits at `D₂`. -/
theorem hg_split {x D₁ D₂ D₃ A Ds K L : PTm n} (h12 : Γ ⊢[PRAAx] le D₁ D₂) (h23 : Γ ⊢[PRAAx] le D₂ D₃) :
    Γ ⊢[PRAAx] ap2 (sumF hgB) (succ x) (Lay x D₁ D₃ A Ds K L) ≐
      ap2 (sumF hgB) (succ x) (Lay x D₁ D₂ A Ds K L) + ap2 (sumF hgB) (succ x) (Lay x D₂ D₃ A Ds K L) := by
  have h12' : (Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift D₁) (Syn.shift D₂) := by simpa [Fm.shift, Syn.shift] using h12.shift
  have h23' : (Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift D₂) (Syn.shift D₃) := by simpa [Fm.shift, Syn.shift] using h23.shift
  refine sum_add2 _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT, shift_fact']
  exact (hg_at _ _ _ _ _ _ _ _).eqTrans ((split_alg (bv_add h12'.wk h23'.wk)).eqTrans
    (congrAdd (hg_at _ _ _ _ _ _ _ _).eqSymm (hg_at _ _ _ _ _ _ _ _).eqSymm))

/-- `u_{D₂} Σ_{D₂<d≤D₃} g ≤ Σ_{D₂<d≤D₃} u_d g`, for `K D₃ ≤ L` irrelevant: `u` is monotone. -/
theorem hg_weight {x D₂ D₃ A Ds K L : PTm n} (h23 : Γ ⊢[PRAAx] le D₂ D₃) :
    Γ ⊢[PRAAx] le (U D₂ K (fact L) * Bs' gzB x D₂ D₃ A Ds K L)
      (one * ap2 (sumF hgB) (succ x) (Lay x D₂ D₃ A Ds K L)) := by
  have h23' : (Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift D₂) (Syn.shift D₃) := by simpa [Fm.shift, Syn.shift] using h23.shift
  refine sum_le_lin1 _ _ _ _ _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT, shift_fact', show Syn.shift (one : PTm n) = one by simp [Syn.shift],
    show Syn.shift (U D₂ K (fact L)) = U (Syn.shift D₂) (Syn.shift K) (fact (Syn.shift L)) by simp [Syn.shift]]
  let Δ := lt (var 0) (Syn.shift (succ x)) :: Γ.map Fm.shift
  let d : PTm (n + 1) := var 0
  let a := Syn.shift D₂
  let b := Syn.shift D₃
  let k := Syn.shift K
  let F := fact (Syn.shift L)
  let q := quo (Syn.shift x) d
  let y := pairT (Syn.shift A) (Syn.shift Ds)
  let g := dg (Syn.shift A) (Syn.shift Ds) (Psi wt q (pairT k F)) (F * q)
  let masked := tw d a b * g
  have input := (term_at (Γ := Δ) gzB d (Syn.shift x) a b y (pairT k F)).eqTrans
    (congrMul (.eqRefl _) (gz_at _ _ _ _ _ _ _))
  have output := hg_factored (Γ := Δ) d (Syn.shift x) a b (Syn.shift A) (Syn.shift Ds) k F
  refine le_congr (a := masked * U a k F) (b := masked * U d k F)
    (.eqTrans (by dsimp only [masked]; ipra_ring) (congrMul (.eqRefl _) input).eqSymm)
    (.eqTrans (by dsimp only [masked]; ipra_ring) (congrMul (.eqRefl _) output).eqSymm) ?_
  refine .orE (lt_or_le a d) ?_ ?_
  · have inside : (lt a d :: Δ) ⊢[PRAAx] lt a d := Prf.hyp0
    exact le_scale masked (monus_le_monus (S_mono F (le_scale k (le_of_lt inside))))
  · have outside : (le d a :: Δ) ⊢[PRAAx] le d a := Prf.hyp0
    have mask := bv_below h23'.wk.wk outside
    have maskedZero : (le d a :: Δ) ⊢[PRAAx] masked ≐ zero :=
      mul_eq_zero_of_left (mul_eq_zero_of_right mask)
    exact Common.le_of_eq_zero (mul_eq_zero_of_left maskedZero)


end LeanProofs.IPRA.AnalyticNumberTheory.BlockFamily

export_ipra AnalyticNumberTheory.BlockFamily (Lay)
