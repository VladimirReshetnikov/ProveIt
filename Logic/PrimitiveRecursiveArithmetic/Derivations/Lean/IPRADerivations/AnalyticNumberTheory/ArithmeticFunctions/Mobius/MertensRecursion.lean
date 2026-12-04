import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusFloor

/-!
# The recursion of the Mertens function

Packet: `analytic-number-theory/mertens-ipra`, `identities.tex`, `thm:floor-recurrence`, second identity:
`M(N) = 1 − ∑_{a=2}^{N} M(⌊N/a⌋)` for `N ≥ 1`.

With `M = M⁺ − M⁻` (`MobiusFloor.MP`, `MN`) and the sums over `2 ≤ a ≤ N` written as offset sums
(`Core/SumSplit.offB`, index `a = 2 + j`, `j < N − 1`), the identity is

    M⁺(N) + ∑_{2 ≤ a ≤ N} M⁺(⌊N/a⌋) = 1 + M⁻(N) + ∑_{2 ≤ a ≤ N} M⁻(⌊N/a⌋).

* `head2`: `∑_{a<2} G(a) = G(0) + G(1)`;
* `gP_zero`, `gP_one`, `gN_zero`, `gN_one`: the terms `a = 0` (zero) and `a = 1` (`M^±(N)`) of the floor sums;
* `peel`: `∑_{a ≤ N} G(a) = (G(0) + G(1)) + ∑_{2 ≤ a ≤ N} G(a)` for `N ≥ 1`;
* **`mertens_recursion`**: the identity above, from `MobiusFloor.mertens_floor`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.MertensRecursion

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusFloor (MP MN GB GPB GNB inst2_GB mertens_floor)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory (Bs)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `∑_{a<2} G(a) = G(0) + G(1)`. -/
theorem head2 (G : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] ap2 (sumF G) two x ≐ inst2 G zero x + inst2 G one x :=
  sum_two_terms G x

private theorem g_zero (b : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] inst2 (GB b) zero x ≐ zero := by
  rw [inst2_GB]
  exact zero_mul_l sg_zero _

private theorem g_one (b : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] inst2 (GB b) one x ≐ Bs b x zero := by
  rw [inst2_GB]
  exact (congrMul (sg_succ zero) (congrAp2 _ (RSA.quo_one x) (.eqRefl _))).eqTrans (one_mul _)

theorem gP_zero (x : PTm n) : Γ ⊢[PRAAx] inst2 GPB zero x ≐ zero := g_zero aPB x

theorem gN_zero (x : PTm n) : Γ ⊢[PRAAx] inst2 GNB zero x ≐ zero := g_zero aNB x

theorem gP_one (x : PTm n) : Γ ⊢[PRAAx] inst2 GPB one x ≐ MP x := g_one aPB x

theorem gN_one (x : PTm n) : Γ ⊢[PRAAx] inst2 GNB one x ≐ MN x := g_one aNB x

theorem succ_split {x : PTm n} (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) : Γ ⊢[PRAAx] succ x ≐ two + pred x := by
  ipra_lc natEq hx

/-- Split off the terms at indices zero and one from a sum through `t ≥ 1`. -/
theorem peel_head (f : PTm 2) {t x : PTm n} (ht : Γ ⊢[PRAAx] t ≐ succ (pred t)) :
    Γ ⊢[PRAAx] ap2 (sumF f) (succ t) x ≐
      (inst2 f zero x + inst2 f one x) + ap2 (sumF (offB f)) (pred t) (pairT two x) :=
  (congrAp2 _ (succ_split ht) (.eqRefl _)).eqTrans
    ((sum_split f two (pred t) x).eqTrans (congrAdd (head2 f x) (.eqRefl _)))

/-- `∑_{a ≤ x} G(a) = (G(0) + G(1)) + ∑_{2 ≤ a ≤ x} G(a)` for `x ≥ 1`. -/
theorem peel (G : PTm 2) {x : PTm n} (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) :
    Γ ⊢[PRAAx] ap2 (sumF G) (succ x) x ≐
      (inst2 G zero x + inst2 G one x) + ap2 (sumF (offB G)) (pred x) (pairT two x) :=
  peel_head G hx

private theorem peel_G (b : PTm 2) {x : PTm n} (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) :
    Γ ⊢[PRAAx] ap2 (sumF (GB b)) (succ x) x ≐
      Bs b x zero + ap2 (sumF (offB (GB b))) (pred x) (pairT two x) :=
  (peel_head (GB b) hx).eqTrans (congrAdd ((congrAdd (g_zero b x) (g_one b x)).eqTrans (zero_add _)) (.eqRefl _))

/-- **`thm:floor-recurrence`, second identity**: for `x ≥ 1`,
`M⁺(x) + ∑_{2 ≤ a ≤ x} M⁺(⌊x/a⌋) = 1 + (M⁻(x) + ∑_{2 ≤ a ≤ x} M⁻(⌊x/a⌋))`. -/
theorem mertens_recursion {x : PTm n} (hx : Γ ⊢[PRAAx] x ≐ succ (pred x)) :
    Γ ⊢[PRAAx] MP x + ap2 (sumF (offB GPB)) (pred x) (pairT two x) ≐
      one + (MN x + ap2 (sumF (offB GNB)) (pred x) (pairT two x)) :=
  (peel_G aPB hx).eqSymm.eqTrans ((mertens_floor x).eqTrans (congrAdd (sg_pos hx) (peel_G aNB hx)))

end LeanProofs.IPRA.AnalyticNumberTheory.MertensRecursion
