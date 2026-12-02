import IPRADerivations.AnalyticNumberTheory.BlockTrunc

/-!
# The signed mean of the excess sums (`pnt_ipra_constructive_2026-11-14`, `con:signed`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, `sb:signed-integral`
(`|∫_a^b R(u)/u² du| ≤ 20`), which is `con:signed`. For the excess sums of `ChebyshevBlock.block_id`,
`E_Λ(D) = Σ_n Λ(n)(⌊x/n⌋ ∸ D)` and `E_F(D) = Σ_n F(⌊x/n⌋ ∸ D)` (`F = L!`, harmonic mesh `K`),

  `|E_Λ(D) − E_F(D)| ≤ 12 F x`  for `1 ≤ D ≤ x`, `P = ⌊x/D⌋ ≤ K`.

Since a block sum over divisors is `Σ_{D₁<d≤D₂} R(⌊x/d⌋) = (E_Λ(D₁) − E_F(D₁)) − (E_Λ(D₂) − E_F(D₂))`, every block
sum is at most `24 F x` in absolute value: the finite `con:signed`. The proof combines

* `BlockTrunc`: `Σ_{n≤P} Λ(n)⌊x/n⌋ = E_Λ(D) + D ψ(P)`, `Σ_{n≤P} F⌊x/n⌋ = E_F(D) + D F P` (`e_lam`, `e_f`);
* `BlockFloor`: those sums against `x A_1(P)` and `x F H_P` (`P!`-scaled);
* `HarmonicSignedMean.signed_upper`/`signed_lower` at `N = P`: `−6 ≤ A_1(P) − ψ(P)/P − λ_K(P) ≤ 5`;
* `log_pair` (`LogRefinement.log_refine` at `c₁ = 0`): `H_P − 1 ≤ λ_K(P) ≤ H_P`, i.e.
  `S(P) + S(K) ≤ S(KP) + F` and `S(KP) ≤ S(K) + S(P)`;
* `ChebyshevAbel.psi_k`: `ψ(P) ≤ 4PF`, and `x = DP + r`, `r < D`.

The two final certificates (`excess_upper`, `excess_lower`) were found by eliminating the equations in the order
`E_Λ, E_F, x, D` (exact rational elimination; residual zero).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BlockSigned

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicSignedMean (signed_upper signed_lower)
open LeanProofs.IPRA.AnalyticNumberTheory.ChebyshevBlock (eB gB)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockFloor (lB fB lam_sum_lo lam_sum_hi f_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockTrunc (dB e_trunc e_split d_lam d_f)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (cancel_pos pos_of_one_le)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `H_P − 1 ≤ λ_K(P) ≤ H_P`: `S(KP) ≤ S(K) + S(P)` and `S(P) + S(K) ≤ S(KP) + F`, `F = L!`. -/
theorem log_pair {P K L : PTm n} (hP1 : Γ ⊢[PRAAx] le one P) (hK1 : Γ ⊢[PRAAx] le one K)
    (hKP : Γ ⊢[PRAAx] le (K * P) L) :
    Γ ⊢[PRAAx] le (S (K * P) (fact L)) (S K (fact L) + S P (fact L)) ⋏
      le (S P (fact L) + S K (fact L)) (S (K * P) (fact L) + fact L) := by
  have hP' : Γ ⊢[PRAAx] P ≐ succ zero + pred P :=
    (pos_of_one_le hP1).eqTrans (by ipra_ring)
  have lr := log_refine (c₁ := zero) (T := pred P) (pos_of_one_le hK1)
    (le_congr (congrMul (.eqRefl K) hP') (.eqRefl L) hKP)
  have cP := natEq (congrAp2 (Γ := Γ) (sumF hB) hP'.eqSymm (.eqRefl (fact L)))
  have cKP := natEq (congrAp2 (Γ := Γ) (sumF hB) (congrMul (.eqRefl K) hP'.eqSymm) (.eqRefl (fact L)))
  have k1 : Γ ⊢[PRAAx] K * succ zero ≐ K := by ipra_ring
  have cK := natEq (congrAp2 (Γ := Γ) (sumF hB) k1 (.eqRefl (fact L)))
  have c1 := natEq (Harmonic.S_at_one (Γ := Γ) (fact L))
  have c0 := natEq (sum_zero (Γ := Γ) hB (fact L))
  have m := S_mono (Γ := Γ) (fact L) (le_of_eq_add (d := one) (b := P) (a := zero + pred P)
    (by ipra_lc natEq hP'))
  refine .andI ?_ ?_
  · ipra_le sl (Prf.andE₂ lr) + sl m with cKP + c0 - cK
  · ipra_le sl (Prf.andE₁ lr) with cP + cK - cKP - c1

section Excess

variable {x D K L : PTm n} (hD1 : Γ ⊢[PRAAx] le one D) (hDx : Γ ⊢[PRAAx] le D x) (hK1 : Γ ⊢[PRAAx] le one K)
  (hPK : Γ ⊢[PRAAx] le (quo x D) K) (hNN : Γ ⊢[PRAAx] le (K * pw (quo x D) (quo x D)) L)
  (hKx : Γ ⊢[PRAAx] le (K * x) L) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L)

/-- `Σ_{n≤P} Λ(n)⌊x/n⌋ = E_Λ(D) + D ψ(P)`. -/
theorem e_lam (z : PTm n) (hD1 : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ap2 (sumF (gB lB)) (succ (quo x D)) (pairT x (pairT D z)) ≐
      ap2 (sumF (eB lB)) (succ x) (pairT x (pairT D z)) + D * Psi wt (quo x D) z :=
  (e_split lB x D z).eqTrans (congrAdd (e_trunc lB hD1).eqSymm (d_lam _ _ _ _))

/-- `Σ_{n≤P} F⌊x/n⌋ = E_F(D) + D F P`. -/
theorem e_f (hD1 : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ap2 (sumF (gB fB)) (succ (quo x D)) (pairT x (pairT D (pairT K (fact L)))) ≐
      ap2 (sumF (eB fB)) (succ x) (pairT x (pairT D (pairT K (fact L)))) + D * (fact L * quo x D) :=
  (e_split fB x D _).eqTrans (congrAdd (e_trunc fB hD1).eqSymm (d_f _ _ _ _ _))

include hD1 hDx in
theorem p_pos : Γ ⊢[PRAAx] le one (quo x D) :=
  le_quo_of_mul_le (pos_of_one_le hD1) (le_congr (by ipra_ring) (.eqRefl _) hDx)

include hD1 in
theorem p_le_x : Γ ⊢[PRAAx] le (quo x D) x :=
  Division.quo_le_self (pos_of_one_le hD1)

include hD1 hDx hK1 hPK hNN hKx hP

local notation "P" => quo x D
local notation "F" => fact L
local notation "Q" => fact P
local notation "r" => rem x D
local notation "Ψ" => Psi wt P (pairT K F)
local notation "E" b:max => ap2 (sumF (eB b)) (succ x) (pairT x (pairT D (pairT K F)))

private theorem excess_bounds : Γ ⊢[PRAAx]
    le (E lB) (E fB + num 12 * (F * x)) ⋏ le (E fB) (E lB + num 12 * (F * x)) := by
  have hP1 := p_pos hD1 hDx
  have hPx := p_le_x (x := x) hD1
  have hKP := le_trans (le_scale K hPx) hKx
  have hPL := le_trans (le_congr (one_mul P) (.eqRefl _) (le_mul_mono hK1 (le_refl P))) hKP
  have h2 := le_trans (le_scale K (pw_exp_le (le_scale two (le_scale two hPx)))) hP
  have eΛ := natEq (e_lam (Γ := Γ) (x := x) (pairT K F) hD1)
  have eF := natEq (e_f (Γ := Γ) (x := x) (K := K) (L := L) hD1)
  have div := natEq (Prf.andE₁ (div_mod_at (Γ := Γ) (x := x) (pos_of_one_le hD1)))
  have level := natEq (eq_add_of_le hD1)
  have harmonic := f_sum (Γ := Γ) (x := x) (D := D) (K := K) hPL
  have log := log_pair hP1 hK1 hKP
  have psi := psi_k hK1 hP hPx
  have scale := le_congr (one_mul one) (.eqRefl _)
    (le_mul_mono hP1 (Common.one_le_of_pos (Primes.fact_pos P)))
  refine .andI (cancel_pos scale ?_) (cancel_pos scale ?_)
  · have floor := lam_sum_lo (Γ := Γ) x P D (pairT K F)
    have signed := signed_upper hP1 hK1 hNN h2
    ipra_le 𝔞 P * sl floor + 𝔞 x * sl signed + 𝔞 P * 𝔞 Q * sl (harmonic.andE₂) +
        𝔞 x * 𝔞 P * 𝔞 Q * sl (log.andE₁) + 𝔞 Q * 𝔞 r * sl psi +
        𝔞 P * 𝔞 Q * 𝔞 F * (6 * 𝔞 P * 𝔞 (monus D one) + 5 * 𝔞 P + 3 * 𝔞 r) with
      𝔞 Q * 𝔞 P * (eΛ - eF) + 𝔞 Q * (7 * 𝔞 F * 𝔞 P - 𝔞 Ψ) * div +
        6 * 𝔞 F * 𝔞 Q * 𝔞 P * 𝔞 P * level
  · have floor := lam_sum_hi (Γ := Γ) x P D (pairT K F)
    have signed := signed_lower hP1 hK1 hPK hKP h2
    ipra_le 𝔞 P * sl floor + 𝔞 x * sl signed + 𝔞 P * 𝔞 Q * sl (harmonic.andE₁) +
        𝔞 x * 𝔞 P * 𝔞 Q * sl (log.andE₂) + 𝔞 P * 𝔞 Q * sl psi +
        𝔞 Q * 𝔞 Ψ * 𝔞 r + 𝔞 P * 𝔞 Q * 𝔞 D * 𝔞 F * 𝔞 P +
        𝔞 P * 𝔞 Q * 𝔞 F * (5 * 𝔞 P * 𝔞 (monus D one) + 𝔞 P + 5 * 𝔞 r) with
      𝔞 Q * 𝔞 P * (eF - eΛ) + 𝔞 Q * (5 * 𝔞 F * 𝔞 P + 𝔞 Ψ) * div +
        5 * 𝔞 F * 𝔞 Q * 𝔞 P * 𝔞 P * level

/-- `E_Λ(D) ≤ E_F(D) + 12 F x`. -/
theorem excess_upper :
    Γ ⊢[PRAAx] le (ap2 (sumF (eB lB)) (succ x) (pairT x (pairT D (pairT K (fact L)))))
      (ap2 (sumF (eB fB)) (succ x) (pairT x (pairT D (pairT K (fact L)))) + num 12 * (fact L * x)) :=
  (excess_bounds hD1 hDx hK1 hPK hNN hKx hP).andE₁

/-- `E_F(D) ≤ E_Λ(D) + 12 F x`. -/
theorem excess_lower :
    Γ ⊢[PRAAx] le (ap2 (sumF (eB fB)) (succ x) (pairT x (pairT D (pairT K (fact L)))))
      (ap2 (sumF (eB lB)) (succ x) (pairT x (pairT D (pairT K (fact L)))) + num 12 * (fact L * x)) :=
  (excess_bounds hD1 hDx hK1 hPK hNN hKx hP).andE₂

end Excess

end LeanProofs.IPRA.AnalyticNumberTheory.BlockSigned
