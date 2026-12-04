import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootBin
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseMagnitude
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared

/-! A cleared power bound on the actual kernel sample at the original crossed-root cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootPowerCap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left)
open GaussianNamedNaturalScale (natural_point_bound)
open ComplexQuarticVariation (weight weightedPhase weight_bound)
open RetainedHorizontalContourKernel (powerSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem power_eq {a b v w : PTm n} (h₁ : Γ ⊢[PRAAx] a ≐ b) (h₂ : Γ ⊢[PRAAx] v ≐ w) :
    Γ ⊢[PRAAx] pw a v ≐ pw b w := congrAp2 powF h₂ h₁

private theorem nine_eighths_power : Γ ⊢[PRAAx] le (pw (num 8) (num 16)*num 4) (pw (num 9) (num 16)) :=
  le_congr (congrMul (pw_numeral 8 16).eqSymm (.eqRefl _)) (pw_numeral 9 16).eqSymm
    (le_of_eq_add (d := num 727120282009217) (by ipra_ring))

private theorem unit_le_double (L : PTm n) : Γ ⊢[PRAAx] le (unit L) (unit (two*L)) :=
  pw_le_pw_exp (Common.one_le_succ one)
    (le_congr (.eqRefl _) (by ipra_ring) (le_add_right L L))

/-- The actual program for the rounded inverse power, under the original
real cutoff, gives the cleared `(9/8)·sqrt(N)` envelope. -/
theorem root_weight_at_double_cut (p N x d L B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L)
    (hx : Γ ⊢[PRAAx] le x (two*d))
    (cut : Γ ⊢[PRAAx] le ((num 16*L)*x) ((num 8*L+one)*d))
    (hdyadic : Γ ⊢[PRAAx] le N (unit (two*L))) (hsquare : Γ ⊢[PRAAx] le N (B*B)) :
    Γ ⊢[PRAAx] le (num 8*(N*N)*rootWeight p (monus (two*d) x) d N) ((num 9*B)*unit p) := by
  let a := monus (two*d) x
  let w := rootWeight p a d N
  let U := unit p
  let k := num 16*L
  let m := L*d
  let e := d*k
  let W := (N*N)*w
  let Z := B*U
  have hsplit : Γ ⊢[PRAAx] x+a ≐ two*d := (eq_add_of_le hx).eqSymm
  have baseEq : Γ ⊢[PRAAx] pw w d*pw N a*pw N x ≐ pw W d := by
    have exponent : Γ ⊢[PRAAx] a+x ≐ two*d := (add_comm a x).eqTrans hsplit
    have scale : Γ ⊢[PRAAx] pw N a*pw N x ≐ pw (N*N) d :=
      (pw_add N a x).eqSymm.eqTrans ((power_eq (.eqRefl _) exponent).eqTrans
        ((pw_pow N two d).eqSymm.eqTrans (power_eq (Common.pw_two N) (.eqRefl _))))
    exact (mul_assoc _ _ _).eqTrans ((congrMul (.eqRefl _) scale).eqTrans
      ((mul_comm _ _).eqTrans (pw_mul_bases (N*N) w d).eqSymm))
  have base : Γ ⊢[PRAAx] le (pw W d) (pw U d*pw N x) :=
    le_congr baseEq (congrMul (pw_pow two p d).eqSymm (.eqRefl _))
      (mul_le_mul_right (pw N x) (rw_spec_le p a d N hd))
  have power : Γ ⊢[PRAAx] le (pw W e) (pw U e*pw N (x*k)) :=
    le_congr (pw_pow W d k) ((pw_mul_bases (pw U d) (pw N x) k).eqTrans
      (congrMul (pw_pow U d k) (pw_pow N x k))) (pw_le_pw k base)
  have hxk : Γ ⊢[PRAAx] le (x*k) ((num 8*L+one)*d) := le_congr (mul_comm _ _) (.eqRefl _) cut
  have rooted : Γ ⊢[PRAAx] le (pw N (num 8*L)) (pw B k) :=
    le_congr (.eqRefl _) ((power_eq (Common.pw_two B).eqSymm (.eqRefl _)).eqTrans
      ((pw_pow B two (num 8*L)).eqTrans (power_eq (.eqRefl _) (by dsimp only [k]; ipra_ring))))
      (pw_le_pw (num 8*L) hsquare)
  have limit : Γ ⊢[PRAAx] le (pw N (x*k)) (pw B e*unit (two*m)) := by
    have first : Γ ⊢[PRAAx] le (pw N (x*k)) (pw N ((num 8*L+one)*d)) := pw_le_pw_exp hN hxk
    have exponentEq : Γ ⊢[PRAAx] num 8*L+one ≐ succ (num 8*L) := by ipra_ring
    have left : Γ ⊢[PRAAx] pw N ((num 8*L+one)*d) ≐ pw (pw N (num 8*L)*N) d :=
      (pw_pow N (num 8*L+one) d).eqSymm.eqTrans
        (power_eq ((power_eq (.eqRefl _) exponentEq).eqTrans (pw_succ N (num 8*L))) (.eqRefl _))
    have right : Γ ⊢[PRAAx] pw (pw B k*unit (two*L)) d ≐ pw B e*unit (two*m) :=
      (pw_mul_bases (pw B k) (unit (two*L)) d).eqTrans
        (congrMul ((pw_pow B k d).eqTrans (power_eq (.eqRefl _) (mul_comm _ _))) ((pw_pow two (two*L) d).eqTrans (power_eq (.eqRefl _) (by dsimp only [m]; ipra_ring))))
    exact le_trans first (le_congr left.eqSymm right (pw_le_pw d (Common.mul_le_mul rooted hdyadic)))
  have weighted : Γ ⊢[PRAAx] le (pw W e) (pw Z e*unit (two*m)) :=
    le_trans power (le_congr (.eqRefl _)
      ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul
        ((mul_comm _ _).eqTrans (pw_mul_bases B U e).eqSymm) (.eqRefl _)))
      (mul_le_mul_left (pw U e) limit))
  have eEq : Γ ⊢[PRAAx] num 16*m ≐ e := by dsimp only [e,k,m]; ipra_ring
  have eight : Γ ⊢[PRAAx] pw (pw (num 8) (num 16)*num 4) m ≐ pw (num 8) e*unit (two*m) :=
    (pw_mul_bases (pw (num 8) (num 16)) (num 4) m).eqTrans
      (congrMul ((pw_pow (num 8) (num 16) m).eqTrans (power_eq (.eqRefl _) eEq))
        ((power_eq (pw_numeral 2 2).eqSymm (.eqRefl _)).eqTrans (pw_pow two two m)))
  have nine : Γ ⊢[PRAAx] pw (pw (num 9) (num 16)) m ≐ pw (num 9) e :=
    (pw_pow (num 9) (num 16) m).eqTrans (power_eq (.eqRefl _) eEq)
  have budget : Γ ⊢[PRAAx] le (pw (num 8) e*unit (two*m)) (pw (num 9) e) :=
    le_congr eight nine (pw_le_pw m nine_eighths_power)
  have ladder : Γ ⊢[PRAAx] le (pw (num 8*W) e) (pw (num 9*Z) e) := by
    apply le_trans (le_congr (pw_mul_bases (num 8) W e).eqSymm (.eqRefl _) (mul_le_mul_left (pw (num 8) e) weighted))
    exact le_congr (by ipra_ring) (pw_mul_bases (num 9) Z e).eqSymm (mul_le_mul_right (pw Z e) budget)
  have he : Γ ⊢[PRAAx] le one e := positive_product _ _ hd (positive_product _ _ (Common.one_le_succ (num 15)) hL)
  have step := Common.pos_of_one_le he
  have cancel := AnalyticNumberTheory.PowerCleared.pw_le_cancel
    (le_congr (power_eq (.eqRefl _) step) (power_eq (.eqRefl _) step) ladder)
  exact le_congr (by dsimp only [W]; ipra_ring) (by dsimp only [Z]; ipra_ring) cancel

/-- The original single dyadic cutoff is a special case of the doubled bound. -/
theorem root_weight_at_cut (p N x d L B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L)
    (hx : Γ ⊢[PRAAx] le x (two*d))
    (cut : Γ ⊢[PRAAx] le ((num 16*L)*x) ((num 8*L+one)*d))
    (hdyadic : Γ ⊢[PRAAx] le N (unit L)) (hsquare : Γ ⊢[PRAAx] le N (B*B)) :
    Γ ⊢[PRAAx] le (num 8*(N*N)*rootWeight p (monus (two*d) x) d N) ((num 9*B)*unit p) :=
  root_weight_at_double_cut p N x d L B hN hd hL hx cut (le_trans hdyadic (unit_le_double L)) hsquare

/-- The literal horizontal-style source sample has the crossed-root power
cap, with the explicit `1+2/2^p` cost of its actual phase sample. -/
theorem power_sample_at_double_cut (p N x d a b L B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L)
    (hx : Γ ⊢[PRAAx] le x (two*d))
    (cut : Γ ⊢[PRAAx] le ((num 16*L)*x) ((num 8*L+one)*d))
    (hdyadic : Γ ⊢[PRAAx] le N (unit (two*L))) (hsquare : Γ ⊢[PRAAx] le N (B*B)) :
    Γ ⊢[PRAAx] bounded (powerSample p N x d a b) (num 9*N*B*(unit p+two)) (num 8*unit p) := by
  let w := rootWeight p (monus (two*d) x) d N
  let U := unit p
  let A := pw N (num 3)
  let ph := ComplexPhase.sample p N b a d
  let v := weight p (monus (two*d) x) d N
  have hU := unit_positive (Γ := Γ) p
  have hUU := positive_product U U hU hU
  have h8U := positive_product (num 8) U (Common.one_le_succ (num 7)) hU
  have vcap := weight_bound (Γ := Γ) p (monus (two*d) x) d N
  have phcap := ComplexPhaseMagnitude.sample_bound (Γ := Γ) p N b a d (.andI hN hd)
  have weightCap : Γ ⊢[PRAAx] bounded (qmul v ph) (w*(U+two)) (U*U) :=
    bounded_product _ _ _ _ _ _ hU hU vcap phcap
  have product : Γ ⊢[PRAAx] bounded (powerSample p N x d a b) (A*(w*(U+two))) (U*U) :=
    bound_congr (natScale_as_product A (qmul v ph)).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one_left hUU (natural_point_bound A) weightCap)
  have root := root_weight_at_double_cut p N x d L B hN hd hL hx cut hdyadic hsquare
  have cube : Γ ⊢[PRAAx] A ≐ (N*N)*N :=
    (pw_succ N two).eqTrans (congrMul (Common.pw_two N) (.eqRefl _))
  let c := N*(U+two)*U
  have src : Γ ⊢[PRAAx] (A*(w*(U+two)))*(num 8*U) ≐ c*(num 8*(N*N)*w) :=
    (congrMul (congrMul cube (.eqRefl (w*(U+two)))) (.eqRefl (num 8*U))).eqTrans
      (by dsimp only [c]; ipra_ring)
  have dst : Γ ⊢[PRAAx] c*((num 9*B)*U) ≐ (num 9*N*B*(U+two))*(U*U) :=
    by dsimp only [c]; ipra_ring
  have cleared : Γ ⊢[PRAAx] le ((A*(w*(U+two)))*(num 8*U)) ((num 9*N*B*(U+two))*(U*U)) :=
    le_congr src.eqSymm dst (mul_le_mul_left c root)
  exact bounded_radius_mono _ _ _ _ _ hUU h8U cleared product

/-- The original single dyadic cutoff needs no change at its callers. -/
theorem power_sample_at_cut (p N x d a b L B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d) (hL : Γ ⊢[PRAAx] le one L)
    (hx : Γ ⊢[PRAAx] le x (two*d))
    (cut : Γ ⊢[PRAAx] le ((num 16*L)*x) ((num 8*L+one)*d))
    (hdyadic : Γ ⊢[PRAAx] le N (unit L)) (hsquare : Γ ⊢[PRAAx] le N (B*B)) :
    Γ ⊢[PRAAx] bounded (powerSample p N x d a b) (num 9*N*B*(unit p+two)) (num 8*unit p) :=
  power_sample_at_double_cut p N x d a b L B hN hd hL hx cut (le_trans hdyadic (unit_le_double L)) hsquare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootPowerCap
