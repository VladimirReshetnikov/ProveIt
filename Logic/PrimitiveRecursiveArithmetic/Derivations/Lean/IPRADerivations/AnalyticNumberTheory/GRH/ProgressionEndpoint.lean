import IPRADerivations.AnalyticNumberTheory.GRH.ProductPhi
import IPRADerivations.AnalyticNumberTheory.GRH.HigherBound
import IPRADerivations.AnalyticNumberTheory.GRH.FactorBudget
import IPRADerivations.AnalyticNumberTheory.GRH.RatioEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.WideRange

/-!
# GRH in iPRA, step 51: GRH from bounds on primes in progressions

`GRH/FactorBudget.grh_of_ratio_bounds_wide` derives the closed judgment from the two ratio bounds of
`GRH/RatioEndpoint` for `n > K(m)²` (`m = d₀ + 1`, `n = t + 100`):

    ratioForward:   2·A_m(2n) ≤ A_m(n)² · 2^{hA}
    ratioBackward:  A_m(n)²   ≤ A_m(2n) · 2^{hA}.

By `GRH/ProductPhi.prime_product_phi` the compiled product is `A_m(y) = F_m(y) · H_m(y)` with

    F_m(y) = Π_{r ∣ m} P(y; r)^{φ(r)},

where `P(y; r)` is the product of the primes `p ≤ y` with `p ≡ 1 (mod r)`, and `H_m(y)` collects the
prime powers `p^k ≤ y`, `k ≥ 2`. By `GRH/HigherBound.higher_layers_le` the higher layers are at most
the explicit error `E_m(y) = ((y^m)^{b(y)})^{isqrt(y)+1}`, and they are at least `1`
(`higher_layers_pos`). So the two ratio bounds follow from

    progForward:    2·F_m(2n)·E_m(2n)        ≤ F_m(n)² · 2^{hA}
    progBackward:   F_m(n)²·E_m(n)²           ≤ F_m(2n) · 2^{hA}

(`ratio_forward_of_prog`, `ratio_backward_of_prog`), and the closed judgment follows from these two
for `n > K(m)²` alone (`grh_of_progression_bounds`, with the classical form
`grh_of_classical_progression_bounds`).

The remaining premises are thus inequalities about the products `P(y; r)` of the primes `≡ 1 (mod r)`,
`r ∣ m`, at `y = n` and `y = 2n`, with the higher prime powers moved into the explicit error `E_m`.
This is the form that GRH for the Dirichlet characters modulo `r` controls (the logarithm of
`P(y; r)` is `θ(y; r, 1)`). The two premises `progForward` and `progBackward` remain open.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## The higher layers are at least `1` -/

/-- A selection term whose two branches are at least `1` is at least `1`. -/
theorem one_le_ite {s X Y : PTm k} (hX : Γ ⊢[PRAAx] le (succ zero) X) (hY : Γ ⊢[PRAAx] le (succ zero) Y) :
    Γ ⊢[PRAAx] le (succ zero) (sg s * X + monus (succ zero) s * Y) := by
  refine .orE (zero_or_succ s) ?_ ?_
  · exact le_congr (.eqRefl _) (ite_of_zero Prf.hyp0).eqSymm hY.wk
  · exact le_congr (.eqRefl _) (ite_of_succ Prf.hyp0).eqSymm hX.wk

/-- A compiled product over `N` indices whose factors are at least `1` is at least `1`. -/
theorem agg_prod_one_le {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) (N : PTm k)
    (hf : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (bodyAt body (var 0) (fun i => Syn.shift (w i)))) :
    Γ ⊢[PRAAx] le (succ zero) (aggAt .product body N w) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let P : Fm PTm (k + 1) := le (succ zero) (aggAt .product body (var 0) ws)
  have hP : P.QF := le_QF _ _
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, subst_le, subst_cases_app, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact le_congr (.eqRefl _) (agg_zero_product body w).eqSymm (le_refl (succ zero))
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift N) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, subst_le, subst_cases_app, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        le (succ zero) (aggAt .product body (var 0) ws) := Prf.hyp1
    have hb : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        le (succ zero) (bodyAt body (var 0) ws) :=
      hf.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))
    exact le_congr (.eqRefl _) (agg_prod_succ body (var 0) ws).eqSymm (Common.one_le_mul _ _ ih hb)
  have h := qfIndAtMost (P := P) (le_refl N) hP base step
  simp only [P, ws, aggAt, subst_le, subst_cases_app, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-- Variables of `e = (p, m, 0, 0, 1, x)`: for `p ≥ 1` the higher factor at `j` is at least `1`. -/
theorem inner_hi_pos (i : PTm k) (e : Fin 6 → PTm k) (hp1 : Γ ⊢[PRAAx] le (succ zero) (e 0)) :
    Γ ⊢[PRAAx] le (succ zero) (bodyAt innerHi i e) :=
  le_congr (.eqRefl _) (readInnerHi i e).eqSymm
    (one_le_ite (le_congr (.eqRefl _) (readInner i e).eqSymm (one_le_ite (pw_one_le hp1 _) (le_refl (succ zero))))
      (le_refl (succ zero)))

/-- The higher factor of every `p` is at least `1` (at a prime `p ≥ 2`; otherwise it is `1`). -/
theorem outer_hi_pos (p : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] le (succ zero) (bodyAt outerHi p w) := by
  refine le_congr (.eqRefl _) (readOuterHi p w).eqSymm ?_
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · -- `p` fails the prime test: the factor is `1`.
    exact le_congr (.eqRefl _) (ite_of_zero Prf.hyp0).eqSymm (le_refl (succ zero))
  -- `p` passes the prime test, so `p ≥ 2`, and every higher factor of `p` is at least `1`.
  let Δ : List (Fm PTm k) := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
  have hq : Δ ⊢[PRAAx] ap1 primeCode p ≐ succ (pred (ap1 primeCode p)) := Prf.hyp0
  have hpc : Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode p) :=
    le_congr (.eqRefl _) hq.eqSymm (Order.succ_le_succ (zero_le _))
  have hp1 : Δ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two (Prf.andE₁ (test_facts hpc))
  have hf : (lt (var 0) (Syn.shift (blog (w 4))) :: Δ.map Fm.shift) ⊢[PRAAx]
      le (succ zero) (bodyAt innerHi (var 0) (fun i => Syn.shift ((Fin.cases p w : Fin 6 → PTm k) i))) :=
    (inner_hi_pos (var 0) (fun i => Syn.shift ((Fin.cases p w : Fin 6 → PTm k) i))
      (Order.shift_one_le hp1)).wk
  have hin : Δ ⊢[PRAAx] le (succ zero) (aggAt .product innerHi (blog (w 4)) (Fin.cases p w)) :=
    agg_prod_one_le (Γ := Δ) innerHi (Fin.cases p w) (blog (w 4)) hf
  exact le_congr (.eqRefl _) (ite_of_succ hq).eqSymm hin

/-- `H_m(x) ≥ 1`: every factor of the packet product of the higher layers is at least `1`. -/
theorem higher_layers_pos (m x : PTm k) : Γ ⊢[PRAAx] le (succ zero) (higherLayers m x) :=
  agg_prod_one_le outerHi (five m zero zero (succ zero) x) (succ x)
    (outer_hi_pos (var 0) (fun i => Syn.shift (five m zero zero (succ zero) x i)))

/-! ## Small facts about the literal terms -/

/-- `a = b·c` with `c ≥ 1` gives `b ≤ a`. -/
theorem le_of_eq_mul_one_le {a b c : PTm k} (e : Γ ⊢[PRAAx] a ≐ b * c)
    (hc : Γ ⊢[PRAAx] le (succ zero) c) : Γ ⊢[PRAAx] le b a :=
  le_congr (Common.mul_one_right b) e.eqSymm (Common.mul_le_mul (le_refl b) hc)

/-- `m = d₀ + 1 ≥ 1`. -/
theorem degree_one_le (d : PTm k) : Γ ⊢[PRAAx] le (succ zero) (degreeTm d) := by
  ipra_le 𝔞 d

/-- `n = t + 100 ≥ 2`. -/
theorem cutoff_two_le (t : PTm k) : Γ ⊢[PRAAx] le (num 2) (cutoffTm t) := by
  ipra_le 𝔞 t + 98

/-- `2n ≥ 2`. -/
theorem double_cutoff_two_le (t : PTm k) : Γ ⊢[PRAAx] le (num 2) (num 2 * cutoffTm t) := by
  ipra_le 2 * 𝔞 t + 198

/-! ## The products over progressions under the two binders -/

/-- `F_m(X) = Π_{r ∣ m} P(X; r)^{φ(r)}` with `m = d₀ + 1`. -/
abbrev phiAt (X : PTm 2) : PTm 2 := phiProd (degreeTm (Syn.var 1)) X
/-- `F_m(n)`. -/
abbrev phiLo : PTm 2 := phiAt (cutoffTm (Syn.var 0))
/-- `F_m(2n)`. -/
abbrev phiHi : PTm 2 := phiAt (num 2 * cutoffTm (Syn.var 0))
/-- The error `E_m(X) = ((X^m)^{b(X)})^{isqrt(X)+1}` for the higher prime powers. -/
abbrev errAt (X : PTm 2) : PTm 2 :=
  pw (pw (pw X (degreeTm (Syn.var 1))) (blog X)) (succ (isqrt X))
/-- `H_m(n)`. -/
abbrev layersLo : PTm 2 := higherLayers (degreeTm (Syn.var 1)) (cutoffTm (Syn.var 0))
/-- `H_m(2n)`. -/
abbrev layersHi : PTm 2 := higherLayers (degreeTm (Syn.var 1)) (num 2 * cutoffTm (Syn.var 0))

/-- Sufficient forward condition on the progression products: `2·F_m(2n)·E_m(2n) ≤ F_m(n)²·2^{hA}`. -/
abbrev progForward : Fm PTm 2 :=
  le (num 2 * phiHi * errAt (num 2 * cutoffTm (Syn.var 0))) ((phiLo * phiLo) * pw (num 2) priceAt)
/-- Sufficient backward condition: `F_m(n)²·E_m(n)² ≤ F_m(2n)·2^{hA}`. -/
abbrev progBackward : Fm PTm 2 :=
  le ((phiLo * phiLo) * (errAt (cutoffTm (Syn.var 0)) * errAt (cutoffTm (Syn.var 0)))) (phiHi * pw (num 2) priceAt)

/-! ## The ratio bounds from the progression bounds -/

/-- `2·A_m(2n) = 2·F_m(2n)·H_m(2n) ≤ 2·F_m(2n)·E_m(2n) ≤ F_m(n)²·2^{hA} ≤ A_m(n)²·2^{hA}`. -/
theorem ratio_forward_of_prog {Δ : List (Fm PTm 2)} (h : Δ ⊢[PRAAx] progForward) :
    Δ ⊢[PRAAx] ratioForward := by
  have hm : Δ ⊢[PRAAx] le (succ zero) (degreeTm (Syn.var 1)) := degree_one_le _
  have eLo : Δ ⊢[PRAAx] prodLo ≐ phiLo * layersLo :=
    prime_product_phi (degreeTm (Syn.var 1)) (cutoffTm (Syn.var 0)) hm (cutoff_two_le _)
  have eHi : Δ ⊢[PRAAx] prodHi ≐ phiHi * layersHi :=
    prime_product_phi (degreeTm (Syn.var 1)) (num 2 * cutoffTm (Syn.var 0)) hm (double_cutoff_two_le _)
  have hHi : Δ ⊢[PRAAx] le layersHi (errAt (num 2 * cutoffTm (Syn.var 0))) :=
    higher_layers_le (degreeTm (Syn.var 1)) (num 2 * cutoffTm (Syn.var 0)) hm (double_cutoff_two_le _)
  have e1 : Δ ⊢[PRAAx] num 2 * prodHi ≐ num 2 * phiHi * layersHi :=
    (congrMul (.eqRefl (num 2)) eHi).eqTrans (mul_assoc (num 2) phiHi layersHi).eqSymm
  have s1 : Δ ⊢[PRAAx] le (num 2 * prodHi) (num 2 * phiHi * errAt (num 2 * cutoffTm (Syn.var 0))) :=
    le_congr e1.eqSymm (.eqRefl _) (Common.mul_le_mul (le_refl (num 2 * phiHi)) hHi)
  have hLo : Δ ⊢[PRAAx] le phiLo prodLo :=
    le_of_eq_mul_one_le eLo (higher_layers_pos (degreeTm (Syn.var 1)) (cutoffTm (Syn.var 0)))
  exact le_trans (le_trans s1 h) (Common.mul_le_mul (Common.mul_le_mul hLo hLo) (le_refl (pw (num 2) priceAt)))

/-- `A_m(n)² = F_m(n)²·H_m(n)² ≤ F_m(n)²·E_m(n)² ≤ F_m(2n)·2^{hA} ≤ A_m(2n)·2^{hA}`. -/
theorem ratio_backward_of_prog {Δ : List (Fm PTm 2)} (h : Δ ⊢[PRAAx] progBackward) :
    Δ ⊢[PRAAx] ratioBackward := by
  have hm : Δ ⊢[PRAAx] le (succ zero) (degreeTm (Syn.var 1)) := degree_one_le _
  have eLo : Δ ⊢[PRAAx] prodLo ≐ phiLo * layersLo :=
    prime_product_phi (degreeTm (Syn.var 1)) (cutoffTm (Syn.var 0)) hm (cutoff_two_le _)
  have eHi : Δ ⊢[PRAAx] prodHi ≐ phiHi * layersHi :=
    prime_product_phi (degreeTm (Syn.var 1)) (num 2 * cutoffTm (Syn.var 0)) hm (double_cutoff_two_le _)
  have hLo : Δ ⊢[PRAAx] le layersLo (errAt (cutoffTm (Syn.var 0))) :=
    higher_layers_le (degreeTm (Syn.var 1)) (cutoffTm (Syn.var 0)) hm (cutoff_two_le _)
  have e1 : Δ ⊢[PRAAx] prodLo * prodLo ≐ phiLo * phiLo * (layersLo * layersLo) :=
    (congrMul eLo eLo).eqTrans (mul_mul_swap_mid phiLo layersLo phiLo layersLo)
  have s1 : Δ ⊢[PRAAx] le (prodLo * prodLo)
      ((phiLo * phiLo) * (errAt (cutoffTm (Syn.var 0)) * errAt (cutoffTm (Syn.var 0)))) :=
    le_congr e1.eqSymm (.eqRefl _) (Common.mul_le_mul (le_refl (phiLo * phiLo)) (Common.mul_le_mul hLo hLo))
  have hHi : Δ ⊢[PRAAx] le phiHi prodHi :=
    le_of_eq_mul_one_le eHi (higher_layers_pos (degreeTm (Syn.var 1)) (num 2 * cutoffTm (Syn.var 0)))
  exact le_trans (le_trans s1 h) (Common.mul_le_mul hHi (le_refl (pw (num 2) priceAt)))

/-! ## The endpoint -/

/-- The closed judgment from the two bounds on the progression products for `n > K(m)²`. -/
theorem grh_of_progression_bounds
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ progForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ progBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_ratio_bounds_wide (.impI (ratio_forward_of_prog (.impE forward.wk Prf.hyp0)))
    (.impI (ratio_backward_of_prog (.impE backward.wk Prf.hyp0)))

/-- The same from classical-PRA derivations of the two quantifier-free progression bounds. -/
theorem grh_of_classical_progression_bounds
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ progForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ progBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_progression_bounds (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ forward)
    (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
