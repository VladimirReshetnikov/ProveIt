import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootPowerCap

/-! Control of the original rounded radial samples when the cutoff grows. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootAmplitude

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (positive_product)
open RetainedCrossedRootPowerCap (root_weight_at_cut)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amplitude (p a d N : PTm n) : PTm n := pw N (num 3)*rootWeight p a d N

private theorem power_eq {a b v w : PTm n} (ha : Γ ⊢[PRAAx] a ≐ b) (hv : Γ ⊢[PRAAx] v ≐ w) :
    Γ ⊢[PRAAx] pw a v ≐ pw b w := congrAp2 powF hv ha

private theorem root_test_above (p a d N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (pw (unit p) d) (pw (succ (rootWeight p a d N)) d*pw N a) := by
  apply Prf.orE (lt_or_le (rootWeight p a d N) (unit p))
  · exact le_congr (pw_pow two p d).eqSymm (.eqRefl _) (le_of_lt (rw_spec_gt p a d N Prf.hyp0))
  · have w := pw_le_pw d (le_trans (Prf.hyp0 : (le (unit p) (rootWeight p a d N) :: Γ) ⊢[PRAAx] le (unit p) (rootWeight p a d N)) (le_succ_self _))
    exact le_trans w (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left _ (pw_one_le hN.wk a)))

/-- Multiplying by the cubic scale makes the radial power nondecreasing,
up to one rounding unit of the later cubic sample. -/
theorem amplitude_le_later_add_rounding (p a d N M : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (ha : Γ ⊢[PRAAx] le a (num 3*d)) :
    Γ ⊢[PRAAx] le (amplitude p a d N) (amplitude p a d M+pw M (num 3)) := by
  let U := unit p
  let u := rootWeight p a d N
  let v := rootWeight p a d M
  let c := monus (num 3*d) a
  let A := amplitude p a d N
  let B := pw M (num 3)*succ v
  have hM := le_trans hN hNM
  have gap : Γ ⊢[PRAAx] a+c ≐ num 3*d := (eq_add_of_le ha).eqSymm
  have cube (K : PTm n) : Γ ⊢[PRAAx] pw (pw K (num 3)) d ≐ pw K a*pw K c :=
    (pw_pow K (num 3) d).eqTrans ((power_eq (.eqRefl _) gap.eqSymm).eqTrans (pw_add K a c))
  have atN : Γ ⊢[PRAAx] le (pw A d) (pw U d*pw N c) := by
    have left : Γ ⊢[PRAAx] pw A d ≐ pw N c*(pw u d*pw N a) :=
      (pw_mul_bases (pw N (num 3)) u d).eqTrans ((congrMul (cube N) (.eqRefl _)).eqTrans (by ipra_ring))
    exact le_congr left.eqSymm (mul_comm _ _) (mul_le_mul_left (pw N c)
      (le_congr (.eqRefl _) (pw_pow two p d).eqSymm (rw_spec_le p a d N hd)))
  have atM : Γ ⊢[PRAAx] le (pw U d*pw M c) (pw B d) := by
    have right : Γ ⊢[PRAAx] pw B d ≐ pw M c*(pw (succ v) d*pw M a) :=
      (pw_mul_bases (pw M (num 3)) (succ v) d).eqTrans ((congrMul (cube M) (.eqRefl _)).eqTrans (by ipra_ring))
    exact le_congr (mul_comm _ _) right.eqSymm (mul_le_mul_left (pw M c) (root_test_above p a d M hM))
  have order := le_trans atN (le_trans (mul_le_mul_left (pw U d) (pw_le_pw c hNM)) atM)
  have ds := Common.pos_of_one_le hd
  have final := AnalyticNumberTheory.PowerCleared.pw_le_cancel
    (le_congr (power_eq (.eqRefl _) ds) (power_eq (.eqRefl _) ds) order)
  exact le_congr (.eqRefl _) (mul_succ (pw M (num 3)) v) final

/-- The rounded radial amplitude rises by at most the increment of the
cubic scale times the earlier reciprocal-power numerator. -/
theorem amplitude_increment_le (p a d N M : PTm n) (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le (amplitude p a d M)
      (amplitude p a d N+monus (pw M (num 3)) (pw N (num 3))*rootWeight p a d N) := by
  have mono := rw_anti p a d hNM
  have diff := eq_add_of_le (pw_le_pw (num 3) hNM)
  exact le_congr (.eqRefl _) ((congrMul diff (.eqRefl (rootWeight p a d N))).eqTrans
    (by unfold amplitude; ipra_ring)) (mul_le_mul_left (pw M (num 3)) mono)

/-- The rounded radial factor, multiplied by its base once, is
nonincreasing up to one rounding unit when the inverse exponent is at least one. -/
theorem weight_times_base_le_earlier_add_rounding (p a d N M : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (ha : Γ ⊢[PRAAx] le d a) :
    Γ ⊢[PRAAx] le (M*rootWeight p a d M) (N*rootWeight p a d N+N) := by
  let U := unit p
  let u := rootWeight p a d M
  let v := rootWeight p a d N
  let c := monus a d
  let A := M*u
  let B := N*succ v
  have gap : Γ ⊢[PRAAx] d+c ≐ a := (eq_add_of_le ha).eqSymm
  have cleared (K w : PTm n) : Γ ⊢[PRAAx] pw (K*w) d*pw K c ≐ pw w d*pw K a :=
    (congrMul (pw_mul_bases K w d) (.eqRefl _)).eqTrans ((by ipra_ring : Γ ⊢[PRAAx]
      (pw K d*pw w d)*pw K c ≐ pw w d*(pw K d*pw K c)).eqTrans
      (congrMul (.eqRefl _) ((pw_add K d c).eqSymm.eqTrans (power_eq (.eqRefl _) gap))))
  have atM : Γ ⊢[PRAAx] le (pw A d*pw M c) (pw U d) :=
    le_congr (cleared M u).eqSymm (pw_pow two p d).eqSymm (rw_spec_le p a d M hd)
  have atN : Γ ⊢[PRAAx] le (pw U d) (pw B d*pw N c) :=
    le_congr (.eqRefl _) (cleared N (succ v)).eqSymm (root_test_above p a d N hN)
  have order := le_trans (mul_le_mul_left (pw A d) (pw_le_pw c hNM)) (le_trans atM atN)
  have powers := Common.mul_cancel_le (pw_one_le hN c) (le_congr (mul_comm _ _) (mul_comm _ _) order)
  have ds := Common.pos_of_one_le hd
  have result := AnalyticNumberTheory.PowerCleared.pw_le_cancel
    (le_congr (power_eq (.eqRefl _) ds) (power_eq (.eqRefl _) ds) powers)
  exact le_congr (.eqRefl _) (mul_succ N v) result

/-- The change of the actual amplitude is controlled by the quadratic
increment, at the earlier radial factor and its actual rounding scale. -/
theorem amplitude_increment_quadratic (p a d N M : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) (ha : Γ ⊢[PRAAx] le d a) :
    Γ ⊢[PRAAx] le (amplitude p a d M)
      (amplitude p a d N+monus (M*M) (N*N)*(N*rootWeight p a d N)+(M*M)*N) := by
  let v := rootWeight p a d N
  let W := monus (M*M) (N*N)
  have gap : Γ ⊢[PRAAx] M*M ≐ N*N+W := eq_add_of_le (Common.mul_le_mul hNM hNM)
  have cube (K : PTm n) : Γ ⊢[PRAAx] pw K (num 3) ≐ (K*K)*K :=
    (pw_succ K two).eqTrans (congrMul (Common.pw_two K) (.eqRefl _))
  have src : Γ ⊢[PRAAx] (M*M)*(M*rootWeight p a d M) ≐ amplitude p a d M :=
    (by ipra_ring : Γ ⊢[PRAAx] (M*M)*(M*rootWeight p a d M) ≐ ((M*M)*M)*rootWeight p a d M).eqTrans
      (congrMul (cube M).eqSymm (.eqRefl _))
  have out : Γ ⊢[PRAAx] (M*M)*(N*v+N) ≐ amplitude p a d N+W*(N*v)+(M*M)*N := by
    refine (by ipra_ring : Γ ⊢[PRAAx] (M*M)*(N*v+N) ≐ (M*M)*(N*v)+(M*M)*N).eqTrans ?_
    refine congrAdd ((congrMul gap (.eqRefl _)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (N*N+W)*(N*v) ≐ ((N*N)*N)*v+W*(N*v)).eqTrans ?_)) (.eqRefl _)
    exact congrAdd (congrMul (cube N).eqSymm (.eqRefl _)) (.eqRefl _)
  exact le_congr src out (mul_le_mul_left (M*M) (weight_times_base_le_earlier_add_rounding p a d N M hd hN hNM ha))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootAmplitude
