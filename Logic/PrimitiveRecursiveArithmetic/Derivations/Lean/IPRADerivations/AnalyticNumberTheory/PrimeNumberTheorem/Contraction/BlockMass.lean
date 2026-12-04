import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Contraction.BlockSums

/-!
# The mass of a block of divisors (`pnt_ipra_constructive_2026-11-14`, `con:deficit`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `contraction.tex`, Lemma `con:deficit`: the
deficit on a block is compared with its length, `∫_s^{s+H} a dt = aH`. Discretely the length is the mass
`Σ_{D₁<d≤D₂} F⌊x/d⌋ ≈ x F (H_{D₂} − H_{D₁}) = x (S(D₂) − S(D₁))` (`F = L!`):

* `t_f_prefix`: the prefix sum `T_F(D) = Σ_{1≤d≤x} [d ≤ D] F⌊x/d⌋` is `Σ_{n≤D} F⌊x/n⌋` for `D ≤ x`;
* `mass_lower`, `mass_upper`: `x(S(D₂) − S(D₁)) − F D₂ ≤ Σ_{D₁<d≤D₂} F⌊x/d⌋ ≤ x(S(D₂) − S(D₁)) + F D₁`
  for `D₁ ≤ D₂ ≤ x`, `D₂ ≤ L` (`BlockFloor.f_sum` at both ends, `BlockSums.block_f`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BlockMass

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.SummatoryCompose (hRB)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory (RB RB_at)
open LeanProofs.IPRA.AnalyticNumberTheory.ChebyshevBlock (iB gB gB_at)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockFloor (fB fB_at f_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockMean (T)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockSums (biB fzB ia_at ind0 ind1 bs_f block_f)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Signum (sg)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias hyp_shift_succ := BlockFloor.hyp_succ

/-- `T_F(D) = Σ_{n≤D} F⌊x/n⌋` for `D ≤ x`. -/
theorem t_f_prefix {x D K F : PTm n} (hD : Γ ⊢[PRAAx] le D x) :
    Γ ⊢[PRAAx] T fB x D (pairT K F) ≐ ap2 (sumF (gB fB)) (succ D) (pairT x (pairT D (pairT K F))) := by
  have hS : Γ ⊢[PRAAx] le (succ D) (succ x) := Order.succ_le_succ hD
  refine (sum_trunc (RB iB fB) hS (.allI (.impI (.impI ?_)))).eqTrans ?_
  · simp only [shift_pairT]
    let Δ := le (Syn.shift (succ D)) (var 0) :: lt (var 0) (Syn.shift (succ x)) :: Γ.map Fm.shift
    have outside : Δ ⊢[PRAAx] lt (Syn.shift D) (var 0) := by
      simpa [Δ, lt, Syn.shift] using (Prf.hyp0 : Δ ⊢[PRAAx] le (Syn.shift (succ D)) (var 0))
    have indicator := (ia_at (Γ := Δ) (var 0) (Syn.shift D) (pairT (Syn.shift K) (Syn.shift F))).eqTrans
      (ind0 outside)
    refine (RB_at _ _ _ _ _).eqTrans ((congrMul (congrMul (.eqRefl _) indicator) (.eqRefl _)).eqTrans ?_)
    ipra_ring
  · refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [shift_pairT]
    let Δ := lt (var 0) (Syn.shift (succ D)) :: Γ.map Fm.shift
    have inside : Δ ⊢[PRAAx] le (var 0) (Syn.shift D) := Order.le_of_lt_succ hyp_shift_succ
    have indicator := (ia_at (Γ := Δ) (var 0) (Syn.shift D) (pairT (Syn.shift K) (Syn.shift F))).eqTrans
      (ind1 inside)
    have count := bs_f (Γ := Δ) (quo (Syn.shift x) (var 0)) (Syn.shift D) (Syn.shift K) (Syn.shift F)
    have divisor := fB_at (Γ := Δ) (var 0) (Syn.shift D) (Syn.shift K) (Syn.shift F)
    refine (RB_at _ _ _ _ _).eqTrans (.eqTrans ?_ (gB_at _ _ _ _).eqSymm)
    refine (congrMul (congrMul (.eqRefl _) indicator) count).eqTrans ?_
    refine .eqTrans ?_ (congrMul (congrMul (.eqRefl _) divisor.eqSymm) (.eqRefl _))
    ipra_ring

/-- `x S(D) − F D ≤ Σ_{n≤D} F⌊x/n⌋ ≤ x S(D)`, from `BlockFloor.f_sum` (any level in the parameter). -/
theorem prefix_bounds {x D D' K L : PTm n} (hDL : Γ ⊢[PRAAx] le D L) :
    Γ ⊢[PRAAx] le (ap2 (sumF (gB fB)) (succ D) (pairT x (pairT D' (pairT K (fact L))))) (x * S D (fact L)) ⋏
      le (x * S D (fact L)) (ap2 (sumF (gB fB)) (succ D) (pairT x (pairT D' (pairT K (fact L)))) + fact L * D) :=
  f_sum hDL

section Mass

variable {x D₁ D₂ K L w : PTm n} (h12 : Γ ⊢[PRAAx] le D₁ D₂) (h2x : Γ ⊢[PRAAx] le D₂ x)
  (h2L : Γ ⊢[PRAAx] le D₂ L)

include h12 h2x h2L

local notation "H" D:max => x * S D (fact L)
local notation "mass" => ap2 (sumF (hRB fzB biB)) (succ x) (pairT x (BlockSums.Y D₁ D₂ w (pairT K (fact L))))

private theorem mass_bounds : Γ ⊢[PRAAx]
    le (H D₂ + zero) (mass + H D₁ + fact L * D₂) ⋏ le (mass + H D₁) (H D₂ + fact L * D₁) := by
  have split := natEq (block_f (Γ := Γ) (x := x) (w := w) (K := K) (F := fact L) h12)
  have first := natEq (t_f_prefix (Γ := Γ) (K := K) (F := fact L) (le_trans h12 h2x))
  have last := natEq (t_f_prefix (Γ := Γ) (K := K) (F := fact L) h2x)
  have lower := prefix_bounds (Γ := Γ) (x := x) (D' := D₁) (K := K) (le_trans h12 h2L)
  have upper := prefix_bounds (Γ := Γ) (x := x) (D' := D₂) (K := K) h2L
  refine .andI ?_ ?_
  · ipra_le sl lower.andE₁ + sl upper.andE₂ with split - last + first
  · ipra_le sl lower.andE₂ + sl upper.andE₁ with split - last + first

/-- `x(S(D₂) − S(D₁)) ≤ Σ_{D₁<d≤D₂} F⌊x/d⌋ + F D₂`. -/
theorem mass_lower : Γ ⊢[PRAAx] le (H D₂ + zero) (mass + H D₁ + fact L * D₂) :=
  (mass_bounds h12 h2x h2L).andE₁

/-- `Σ_{D₁<d≤D₂} F⌊x/d⌋ + x S(D₁) ≤ x S(D₂) + F D₁`. -/
theorem mass_upper : Γ ⊢[PRAAx] le (mass + H D₁) (H D₂ + fact L * D₁) :=
  (mass_bounds h12 h2x h2L).andE₂

end Mass

end LeanProofs.IPRA.AnalyticNumberTheory.BlockMass
