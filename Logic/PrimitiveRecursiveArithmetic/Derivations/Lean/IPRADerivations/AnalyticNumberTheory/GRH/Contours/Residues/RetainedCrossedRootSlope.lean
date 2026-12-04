import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootAmplitude

/-! A rational slope bound for the original rounded radial part of the crossed-root power. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootSlope

open_ipra
open LeanProofs.IPRA.Analysis
open RetainedCrossedRootAmplitude (amplitude amplitude_le_of_scaled_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def mulPower (a : PTm n) : Nat → PTm n
  | 0 => one
  | k+1 => mulPower a k*a

private theorem mul_power (a : PTm n) (k : Nat) : Γ ⊢[PRAAx] pw a (num k) ≐ mulPower a k := by
  induction k with
  | zero => exact pw_zero a
  | succ k h => exact (pw_succ a (num k)).eqTrans (congrMul h (.eqRefl a))

private theorem base_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (k : PTm n) :
    Γ ⊢[PRAAx] pw a k ≐ pw b k := congrAp2 powF (.eqRefl _) h

private theorem expanded_slope (h c : PTm n) :
    Γ ⊢[PRAAx] le (num 243*pw ((num 8*h+c)+h) (num 8))
      (pw (num 3*(num 8*h+c)+num 5*h) (num 5)*pw (num 8*h+c) (num 3)) := by
  let w := num 3*(num 8*h+c)
  let z := w+num 5*h
  let M := num 8*h+c+h
  let N := num 8*h+c
  let slack := h*(num 81*mulPower c 7+h*(num 4482*mulPower c 6+h*(num 103914*mulPower c 5+
    h*(num 1297725*mulPower c 4+h*(num 9295277*mulPower c 3+
      h*(num 37157412*mulPower c 2+h*(num 71966952*c+h*num 41355085)))))))
  have left := congrMul (.eqRefl (num 243)) (mul_power (Γ := Γ) M 8)
  have right := congrMul (mul_power (Γ := Γ) z 5) (mul_power N 3)
  have calcEq : Γ ⊢[PRAAx] mulPower z 5*mulPower N 3 ≐ num 243*mulPower M 8+slack := by
    dsimp only [w,z,M,N,slack,mulPower]
    ipra_ring
  exact le_of_eq_add (d := slack) (right.eqTrans (calcEq.eqTrans (congrAdd left.eqSymm (.eqRefl _))))

/-- The exponent bound 8/5 gives the slope 5/3 over the original short smoothing interval. -/
theorem slope_power_comparison (y h : PTm n) (short : Γ ⊢[PRAAx] le (num 8*h) y) :
    Γ ⊢[PRAAx] le (pw (num 3*y) (num 5)*pw (y+h) (num 8))
      (pw (num 3*y+num 5*h) (num 5)*pw y (num 8)) := by
  let c := monus y (num 8*h)
  have atY : Γ ⊢[PRAAx] num 8*h+c ≐ y := (eq_add_of_le short).eqSymm
  let W := num 3*y
  let Z := W+num 5*h
  let M := y+h
  have slope : Γ ⊢[PRAAx] le (num 243*pw M (num 8)) (pw Z (num 5)*pw y (num 3)) :=
    le_congr (congrMul (.eqRefl _) (base_congr (congrAdd atY (.eqRefl _)) _))
      (congrMul (base_congr (congrAdd (congrMul (.eqRefl _) atY) (.eqRefl _)) _) (base_congr atY _))
      (expanded_slope h c)
  have left : Γ ⊢[PRAAx] (num 243*pw M (num 8))*pw y (num 5) ≐ pw W (num 5)*pw M (num 8) :=
    (by ipra_ring : Γ ⊢[PRAAx] (num 243*pw M (num 8))*pw y (num 5) ≐
      (num 243*pw y (num 5))*pw M (num 8)).eqTrans
      (congrMul ((congrMul (pw_numeral 3 5).eqSymm (.eqRefl _)).eqTrans (pw_mul_bases (num 3) y (num 5)).eqSymm) (.eqRefl _))
  have right : Γ ⊢[PRAAx] (pw Z (num 5)*pw y (num 3))*pw y (num 5) ≐ pw Z (num 5)*pw y (num 8) :=
    (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) ((pw_add y (num 3) (num 5)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl y))))
  exact le_congr left right (mul_le_mul_right (pw y (num 5)) slope)

/-- On the original rational abscissa, the literal radial amplitude rises
by at most the short-interval slope and its earlier rounding unit. -/
theorem root_amplitude_slope (p x d y h : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hy : Γ ⊢[PRAAx] le one y) (short : Γ ⊢[PRAAx] le (num 8*h) y)
    (hx : Γ ⊢[PRAAx] le (num 16*x) (num 9*d)) (ht : Γ ⊢[PRAAx] le x (two*d)) :
    let a := monus (two*d) x
    Γ ⊢[PRAAx] le ((num 3*y)*amplitude p a d (y+h))
      ((num 3*y+num 5*h)*(amplitude p a d y+pw y (num 3))) := by
  intro a
  let c := monus (num 3*d) a
  have sum : Γ ⊢[PRAAx] x+a ≐ two*d := (eq_add_of_le ht).eqSymm
  have ha : Γ ⊢[PRAAx] le a (num 3*d) := le_of_eq_add (d := d+x) (by
    apply deriveNat
    have hs := natEq sum
    ipra_simps
    linear_combination -hs)
  have cr : Γ ⊢[PRAAx] c ≐ d+x := by
    have gap : Γ ⊢[PRAAx] num 3*d ≐ a+c := eq_add_of_le ha
    apply deriveNat
    have hs := natEq sum
    have hg := natEq gap
    ipra_simps
    linear_combination -hs-hg
  have bump : Γ ⊢[PRAAx] le (num 5*(num 9*d)) (num 16*(num 3*d)) :=
    le_of_eq_add (d := num 3*d) (by ipra_ring)
  have top : Γ ⊢[PRAAx] le (num 5*x) (num 3*d) :=
    Common.mul_cancel_le (Common.one_le_succ (num 15))
      (le_congr (by ipra_ring) (.eqRefl _) (le_trans (mul_le_mul_left (num 5) hx) bump))
  have exponent : Γ ⊢[PRAAx] le (num 5*c) (num 8*d) :=
    le_congr ((congrMul (.eqRefl (num 5)) cr).eqTrans (by ipra_ring)).eqSymm (by ipra_ring)
      (add_le_add_left (num 5*d) top)
  exact amplitude_le_of_scaled_power p a d y (y+h) (num 3*y) (num 3*y+num 5*h) (num 5) (num 8)
    hd (Common.one_le_succ (num 4)) hy (le_add_right y h) ha exponent (slope_power_comparison y h short)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootSlope
