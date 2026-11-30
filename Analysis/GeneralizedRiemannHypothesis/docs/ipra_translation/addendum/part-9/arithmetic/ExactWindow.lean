import LogFloor
import OptionalRoot
import DegreeCut

namespace GRHPort.ExactWindow
open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage RiemannIPRA
open GRHPort.Scan GRHPort.StockFermat GRHPort.Compiler
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
variable {n : Nat} {Γ : List (Fm PTm n)}

abbrev pow2 (v : PTm n) := pw two v
abbrev cap (d t : PTm n) := cutoffTm t * (budgetTm d t * budgetTm d t)
abbrev radius (d t : PTm n) := isqrt (cap d t)
abbrev highEnv (d t : PTm n) := five (degreeTm d) zero zero one (two*cutoffTm t)
abbrev high (d t : PTm n) := app primeProduct (highEnv d t)
abbrev center (d t : PTm n) := loTm d t + loTm d t
abbrev window (d t : PTm n) : Fm PTm n :=
  le (pow2 (monus (center d t) (radius d t))) (high d t) ⋏
  lt (high d t) (pow2 (succ (center d t + radius d t)))

private theorem mono {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (pow2 a) (pow2 b) := pw_le_pw_exp (le_succ_self one) h

theorem abs_to_add (x y h : PTm n) (hh : Γ ⊢[PRAAx] le (monus x y) h) :
    Γ ⊢[PRAAx] le x (y+h) := by
  refine .orE (le_total x y) ?_ ?_
  · exact le_trans Prf.hyp0 (le_add_right y h)
  · exact le_congr (eq_add_of_le Prf.hyp0).eqSymm (.eqRefl _) (add_le_add_left y hh.wk)

theorem sqrt_reflect (v k : PTm n) (h : Γ ⊢[PRAAx] le (v*v) k) :
    Γ ⊢[PRAAx] le v (isqrt k) := by
  refine .orE (lt_or_le (isqrt k) v) ?_ Prf.hyp0
  let C := lt (isqrt k) v :: Γ
  have hv : C ⊢[PRAAx] le (succ (isqrt k)) v := Prf.hyp0
  have step := le_congr (succ_eq_add_one (isqrt k)) (.eqRefl _) hv
  have h2 := Common.mul_le_mul step step
  have highRoot := lt_isqrt_succ_sq (Γ := C) k
  exact not_succ_le_self k _ (le_trans highRoot (le_trans h2 h.wk))

private theorem floors (d t : PTm n) : Γ ⊢[PRAAx]
    le (pow2 (hiTm d t)) (high d t) ⋏ lt (high d t) (pow2 (succ (hiTm d t))) := by
  have f := GRHPort.LogFloor.primeProductFloors (Γ := Γ) (highEnv d t)
  exact .andI (le_congr (powersAgree two _) (.eqRefl _) f.andE₁)
    (le_congr (.eqRefl _) (powersAgree two _) f.andE₂)

private theorem read_low {a x b : PTm n}
    (floorhi : Γ ⊢[PRAAx] lt x (pow2 (succ a))) (low : Γ ⊢[PRAAx] le (pow2 b) x) :
    Γ ⊢[PRAAx] le b a := by
  refine .orE (lt_or_le a b) ?_ Prf.hyp0
  exact not_succ_le_self x _ (le_trans floorhi.wk (le_trans (mono Prf.hyp0) low.wk))

private theorem read_high {a x b : PTm n}
    (floorlo : Γ ⊢[PRAAx] le (pow2 a) x) (upper : Γ ⊢[PRAAx] lt x (pow2 (succ b))) :
    Γ ⊢[PRAAx] le a b := by
  refine .orE (lt_or_le b a) ?_ Prf.hyp0
  exact not_succ_le_self x _ (le_trans upper.wk (le_trans (mono Prf.hyp0) floorlo.wk))

/-- The half-open raw window is necessary, using the full square budget. -/
theorem window_of_excess (d t : PTm n)
    (h : Γ ⊢[PRAAx] app excess (five d zero zero one t) ≐ zero) :
    Γ ⊢[PRAAx] window d t := by
  let a := hiTm d t
  let k := center d t
  let T := radius d t
  let D := gapTm (hiTm d t) (loTm d t)
  have sqok : Γ ⊢[PRAAx] le (D*D) (cap d t) := (readExcess d t).eqSymm.eqTrans h
  have ok := sqrt_reflect _ _ sqok
  have da := le_trans (le_add_right (monus a k) (monus k a)) ok
  have dk := le_trans (le_add_left (monus k a) (monus a k)) ok
  have up := abs_to_add a k T da
  have down := abs_to_add k a T dk
  have lb : Γ ⊢[PRAAx] le (monus k T) a :=
    Order.monus_le_of_le_add (le_congr (.eqRefl _) (add_comm a T) down)
  have f := floors (Γ := Γ) d t
  exact .andI (le_trans (mono lb) f.andE₁)
    (le_trans f.andE₂ (mono (Order.lt_succ_of_le up)))

/-- The raw window is sufficient, including both boundary cases. -/
theorem excess_of_window (d t : PTm n) (h : Γ ⊢[PRAAx] window d t) :
    Γ ⊢[PRAAx] app excess (five d zero zero one t) ≐ zero := by
  let a := hiTm d t
  let k := center d t
  let T := radius d t
  have f := floors (Γ := Γ) d t
  have up := read_high f.andE₁ h.andE₂
  have lb := read_low f.andE₂ h.andE₁
  have dn := le_congr (.eqRefl _) (add_comm T a) (abs_to_add k T a lb)
  have g : Γ ⊢[PRAAx] le (gapTm (hiTm d t) (loTm d t)) T := by
    refine .orE (le_total a k) ?_ ?_
    · exact le_congr (add_eq_of_left_zero Prf.hyp0).eqSymm (.eqRefl _)
        (Order.monus_le_of_le_add dn.wk)
    · exact le_congr (add_eq_of_right_zero Prf.hyp0).eqSymm (.eqRefl _)
        (Order.monus_le_of_le_add up.wk)
  exact (readExcess d t).eqTrans (le_trans (Common.mul_le_mul g g) (isqrt_le _))

abbrev windowSentence : Fm PTm 0 := Fm.all (Fm.all (window (var 1) (var 0)))

theorem exact_window_equiv : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    (RiemannIPRA.GRH ⟶ windowSentence) ⋏ (windowSentence ⟶ RiemannIPRA.GRH) := by
  refine .andI (.impI (.allI (.allI ?_))) (.impI (.allI (.allI ?_)))
  · exact window_of_excess _ _ (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := RiemannIPRA.GRH)).allOpen.allOpen
  · exact excess_of_window _ _ (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := windowSentence)).allOpen.allOpen

#print axioms sqrt_reflect
#print axioms window_of_excess
#print axioms excess_of_window
#print axioms exact_window_equiv
end GRHPort.ExactWindow
