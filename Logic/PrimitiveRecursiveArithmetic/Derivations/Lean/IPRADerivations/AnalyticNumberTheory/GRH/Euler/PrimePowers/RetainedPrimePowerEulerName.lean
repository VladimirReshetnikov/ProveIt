import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerTail
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerObservationRetiming

/-! A primitive-recursive Gaussian Cauchy name of the literal right-line prime-power series. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerEulerName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GeneratedExponentTables (count subst_count)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder
  (distance_congr distance_triangle_same distance_radius_mono distance_from_later_observations)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open ComplexQuarticDyadicTail (dyadic dyadic_monotone)
open RetainedPrimePowerEulerLine (prefixSample subst_data)
open RetainedPrimePowerEulerTail (finite_tail)
open RetainedPrimePowerObservationRetiming (retimes rowCost same_cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q ordinal D : PTm n) : Fm PTm n :=
  le one q ⋏ lt ordinal (count q) ⋏ le one D

/-- Five extra dyadic indices cover the tail budget of fourteen. -/
def shell (s : PTm n) : PTm n := s+num 5

/-- Three copies of the shell index pay the finite cutoff and the
linear row budget. The rest pays the requested comparison tolerance. -/
def clock (s : PTm n) : PTm n := succ s+(num 17+num 3*shell s)

def charClock (s : PTm n) : PTm n := clock s+num 552

def sample (s q ordinal tpos tneg D : PTm n) : PTm n :=
  prefixSample (dyadic (shell s)) q ordinal (charClock s) (clock s) (clock s) (clock s) tpos tneg D

ipra_subst source [subst_count,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst shell
ipra_subst clock
ipra_subst charClock
ipra_subst sample [prefixSample,GaussianRationalFiniteSum.subst_sum,subst_data,ComplexQuarticDyadicTail.subst_dyadic]

private theorem binary_length_unit (j : PTm n) : Γ ⊢[PRAAx] binaryLength (unit j) ≐ j := by
  apply le_antisymm
  · refine .orE (lt_or_le j (binaryLength (unit j))) ?_ Prf.hyp0
    exact .botE _ (.impE (binary_length_minimal (unit j) j Prf.hyp0) (le_refl (unit j)))
  · refine .orE (lt_or_le (binaryLength (unit j)) j) ?_ Prf.hyp0
    exact le_lt_absurd _ (binary_length_correct (unit j)).andE₁
      (AnalyticNumberTheory.WeightedMangoldt.pw_lt_exp (le_refl two) Prf.hyp0)

private theorem row_cost_linear (j : PTm n) : Γ ⊢[PRAAx] rowCost (two*j) ≐ num 78760*j+num 12 := by
  have f : Γ ⊢[PRAAx] (productBudget : PTm n) ≐ num 13124 :=
    (congrAdd (congrMul (.eqRefl two) (pw_numeral 3 8)) (.eqRefl two)).eqTrans (by ipra_ring)
  have g := binary_length_unit (Γ := Γ) (two*j)
  have e : Γ ⊢[PRAAx] rowCost (two*j) ≐
      (num 13124*(two*j)+num 4)*num 3+(two*(two*j))*num 4 :=
    congrAdd (congrMul (congrAdd (congrMul f (.eqRefl _)) (.eqRefl _)) (.eqRefl _))
      (congrMul (congrMul (.eqRefl _) g) (.eqRefl _))
  exact e.eqTrans (by ipra_ring)

private theorem row_cost_power (j : PTm n) : Γ ⊢[PRAAx] le (rowCost (two*j)) (unit (num 17+j)) := by
  have linear : Γ ⊢[PRAAx] le (num 78760*j+num 12) (num 131072*succ j) :=
    le_of_eq_add (d := num 52312*j+num 131060) (by ipra_ring)
  have pay := mul_le_mul_left (num 131072) (RationalClosure.succ_le_two_pow (Γ := Γ) j)
  have pow : Γ ⊢[PRAAx] unit (num 17+j) ≐ num 131072*unit j :=
    (pw_add two (num 17) j).eqTrans (congrMul (pw_numeral 2 17) (.eqRefl _))
  exact le_congr (row_cost_linear j).eqSymm pow.eqSymm (le_trans linear pay)

private theorem clock_paid (s : PTm n) :
    Γ ⊢[PRAAx] le (dyadic (shell s)*rowCost (two*shell s)*unit (succ s)) (unit (clock s)) := by
  let j := shell s
  have clocks : Γ ⊢[PRAAx] unit (clock s) ≐ (dyadic j*unit (num 17+j))*unit (succ s) := by
    have exponent : Γ ⊢[PRAAx] clock s ≐ (two*j+(num 17+j))+succ s := by dsimp only [clock,j]; ipra_ring
    exact (congrAp2 powF exponent (.eqRefl _)).eqTrans
      ((pw_add two _ _).eqTrans (congrMul (pw_add two _ _) (.eqRefl _)))
  exact le_congr (.eqRefl _) clocks.eqSymm
    (mul_le_mul_right (unit (succ s)) (mul_le_mul_left (dyadic j) (row_cost_power j)))

private theorem fixed_weight_clock_paid (E v s L : PTm n)
    (hs : Γ ⊢[PRAAx] le (v+binaryLength E) s)
    (weight : Γ ⊢[PRAAx] le L (unit (num 16+shell s))) :
    Γ ⊢[PRAAx] le (E*L*dyadic (shell s)*unit (v+two)) (unit (clock s)) := by
  let j := shell s
  let X := dyadic j
  have budget : Γ ⊢[PRAAx] le (binaryLength E+(v+two)) (s+two) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add hs (le_refl two))
  have hE : Γ ⊢[PRAAx] le (E*unit (v+two)) (unit (s+two)) :=
    le_trans (le_congr (.eqRefl _) (pw_add two (binaryLength E) (v+two)).eqSymm
      (mul_le_mul_right (unit (v+two)) (binary_length_correct E).andE₁))
      (unit_monotone budget)
  have exponent : Γ ⊢[PRAAx] clock s ≐ (num 16+j+two*j)+(s+two) := by
    dsimp only [clock,j]
    ipra_ring
  have power : Γ ⊢[PRAAx] unit (clock s) ≐ (unit (num 16+j)*X)*unit (s+two) :=
    (congrAp2 powF exponent (.eqRefl _)).eqTrans
      ((pw_add two _ _).eqTrans (congrMul (pw_add two (num 16+j) (two*j)) (.eqRefl _)))
  exact le_congr (by ipra_ring) power.eqSymm
    (Common.mul_le_mul (mul_le_mul_right X weight) hE)

private theorem shell_square_bound (s : PTm n) :
    Γ ⊢[PRAAx] le (shell s*shell s) (unit (succ (shell s))) := by
  have all : ([] : List (Fm PTm 1)) ⊢[PRAAx]
      le (shell (var 0)*shell (var 0)) (unit (succ (shell (var 0)))) := by
    ipra_ind (le_QF _ _) [subst_le, subst_shell, subst_unit]
    · have base : ([] : List (Fm PTm 0)) ⊢[PRAAx] le (num 25) (num 64) :=
        le_of_eq_add (d := num 39) (by ipra_ring)
      have exponent : ([] : List (Fm PTm 0)) ⊢[PRAAx] num 6 ≐ succ (shell zero) := by
        dsimp only [shell]
        ipra_ring
      exact le_congr (by dsimp only [shell]; ipra_ring)
        ((pw_numeral 2 6).eqSymm.eqTrans (congrAp2 powF exponent (.eqRefl two))) base
    · let k : PTm 1 := var 0
      let j := shell k
      let Δ : List (Fm PTm 1) := [le (j*j) (unit (succ j))]
      have step : Δ ⊢[PRAAx] le (shell (succ k)*shell (succ k)) (two*(j*j)) :=
        le_of_eq_add (d := k*k+num 8*k+num 14) (by dsimp only [shell,j]; ipra_ring)
      have ej : Δ ⊢[PRAAx] succ j ≐ shell (succ k) := by dsimp only [shell,j]; ipra_ring
      have power := (mul_comm two (unit (succ j))).eqTrans
        ((pw_succ two (succ j)).eqSymm.eqTrans (congrAp2 powF (congrSucc ej) (.eqRefl two)))
      exact le_trans step (le_congr (.eqRefl _) power
        (mul_le_mul_left two Prf.hyp0))
  ipra_simpa_inst [subst_le, PTm.subst_mul, PTm.subst_succ, subst_shell, subst_unit, Matrix.cons_val_zero]
    using (inst (Γ := Γ) all (![s] : Fin 1 → PTm n))

/-- The same sampling clock pays the fixed-error charge when the outer
height also grows linearly in the actual prime-power coefficient cap. -/
theorem fixed_sampling_square_clock_paid (E v s : PTm n)
    (hs : Γ ⊢[PRAAx] le (v+binaryLength E) s) :
    let X := dyadic (shell s)
    let L := num 65*binaryLength X
    Γ ⊢[PRAAx] le (E*L*L*X*unit (v+two)) (unit (clock s)) := by
  let j := shell s
  let X := dyadic j
  let L := num 65*binaryLength X
  have length : Γ ⊢[PRAAx] binaryLength X ≐ two*j := binary_length_unit (two*j)
  have h16900 : Γ ⊢[PRAAx] le (num 16900) (num 32768) :=
    le_of_eq_add (d := num 15868) (by ipra_ring)
  have weight : Γ ⊢[PRAAx] num 16900*(j*j) ≐ L*L := by
    have e : Γ ⊢[PRAAx] num 130*j ≐ L :=
      (by ipra_ring : Γ ⊢[PRAAx] num 130*j ≐ num 65*(two*j)).eqTrans
        (congrMul (.eqRefl _) length.eqSymm)
    exact (by ipra_ring : Γ ⊢[PRAAx] num 16900*(j*j) ≐ (num 130*j)*(num 130*j)).eqTrans
      (congrMul e e)
  have exponent : Γ ⊢[PRAAx] num 16+j ≐ num 15+succ j := by ipra_ring
  have power : Γ ⊢[PRAAx] unit (num 16+j) ≐ num 32768*unit (succ j) :=
    (congrAp2 powF exponent (.eqRefl _)).eqTrans
      ((pw_add two (num 15) (succ j)).eqTrans (congrMul (pw_numeral 2 15) (.eqRefl _)))
  have cap := le_congr weight power.eqSymm (Common.mul_le_mul h16900 (shell_square_bound s))
  change Γ ⊢[PRAAx] le (E*L*L*X*unit (v+two)) (unit (clock s))
  exact le_congr (by dsimp only [X,j]; ipra_ring) (.eqRefl _) (fixed_weight_clock_paid E v s (L*L) hs cap)

/-- The literal cutoff and its prime-power coefficient cap charge at most
one quarter of the requested dyadic tolerance for any fixed row cost. -/
theorem fixed_sampling_clock_paid (E v s : PTm n)
    (hs : Γ ⊢[PRAAx] le (v+binaryLength E) s) :
    let X := dyadic (shell s)
    Γ ⊢[PRAAx] le (E*(num 65*binaryLength X)*X*unit (v+two)) (unit (clock s)) := by
  let j := shell s
  let X := dyadic j
  let L := num 65*binaryLength X
  have hj : Γ ⊢[PRAAx] le one j :=
    le_trans (Common.one_le_succ (num 4)) (le_add_left (num 5) s)
  have length : Γ ⊢[PRAAx] le one (binaryLength X) :=
    le_congr (.eqRefl _) (binary_length_unit (two*j)).eqSymm (Common.one_le_two_mul j hj)
  have hL : Γ ⊢[PRAAx] le one L :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul (Common.one_le_succ (num 64)) length)
  have larger := le_congr (Common.mul_one_right (E*L)) (.eqRefl _) (mul_le_mul_left (E*L) hL)
  exact le_trans (mul_le_mul_right (unit (v+two)) (mul_le_mul_right X larger))
    (fixed_sampling_square_clock_paid E v s hs)

private theorem tail_paid (s : PTm n) : Γ ⊢[PRAAx] le (num 14*unit (succ s)) (unit (shell s)) := by
  have cap : Γ ⊢[PRAAx] le (num 28) (num 32) := le_of_eq_add (d := num 4) (by ipra_ring)
  have left : Γ ⊢[PRAAx] num 28*unit s ≐ num 14*unit (succ s) :=
    (by ipra_ring : Γ ⊢[PRAAx] num 28*unit s ≐ num 14*(unit s*two)).eqTrans
      (congrMul (.eqRefl _) (pw_succ two s)).eqSymm
  have right : Γ ⊢[PRAAx] unit (shell s) ≐ num 32*unit s :=
    (pw_add two s (num 5)).eqTrans ((congrMul (.eqRefl _) (pw_numeral 2 5)).eqTrans (mul_comm _ _))
  exact le_congr left right.eqSymm (mul_le_mul_right (unit s) cap)

private theorem clock_mono (s t : PTm n) (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (clock s) (clock t) :=
  Common.add_le_add (Order.succ_le_succ h)
    (add_le_add_left (num 17) (mul_le_mul_left (num 3) (add_le_add_right (num 5) h)))

private theorem sample_source (q ordinal s D : PTm n) (h : Γ ⊢[PRAAx] source q ordinal D) :
    Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal (charClock s) (clock s) D := by
  have extra : Γ ⊢[PRAAx] le (num 7) (num 17) := le_of_eq_add (d := num 10) (by ipra_ring)
  have prec : Γ ⊢[PRAAx] le (num 7) (clock s) :=
    le_trans extra (le_trans (le_add_right (num 17) _) (le_add_left _ _))
  exact .andI h.andE₁ (.andI h.andE₂.andE₁
    (.andI (le_add_left (num 552) _) (.andI prec h.andE₂.andE₂)))

/-- At any later permitted cutoff and observation clocks, the
finite Euler prefix agrees with the original canonical sample to
its single requested dyadic error. -/
theorem prefix_against_sample (s X q ordinal c l K p tpos tneg D : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal D) (hX : Γ ⊢[PRAAx] le (dyadic (shell s)) X)
    (hc : Γ ⊢[PRAAx] le (charClock s) c) (hl : Γ ⊢[PRAAx] le (clock s) l)
    (hK : Γ ⊢[PRAAx] le (clock s) K) (hp : Γ ⊢[PRAAx] le (clock s) p) :
    Γ ⊢[PRAAx] distanceBounded (prefixSample X q ordinal c l K p tpos tneg D)
      (sample s q ordinal tpos tneg D) one (unit s) := by
  let j := shell s
  let v := clock s
  have floor : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (charClock s) := by
    have cap : Γ ⊢[PRAAx] le (num 526) (num 552) := le_of_eq_add (d := num 26) (by ipra_ring)
    exact add_le_add_left v cap
  have hr : Γ ⊢[PRAAx] retimes v (charClock s) c v l v K v p :=
    .andI (.andI floor hc)
      (.andI (.andI (le_refl _) hl) (.andI (.andI (le_refl _) hK) (.andI (le_refl _) hp)))
  have canonical := sample_source q ordinal s D hs
  have later : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal c p D :=
    .andI canonical.andE₁ (.andI canonical.andE₂.andE₁
      (.andI (le_trans canonical.andE₂.andE₂.andE₁ hc)
        (.andI (le_trans canonical.andE₂.andE₂.andE₂.andE₁ hp) canonical.andE₂.andE₂.andE₂.andE₂)))
  have twoLe : Γ ⊢[PRAAx] le two (unit (two*j)) := by
    have jOne : Γ ⊢[PRAAx] le one j :=
      le_trans (le_of_eq_add (d := num 4) (by ipra_ring)) (le_add_left (num 5) s)
    have expOne : Γ ⊢[PRAAx] le one (two*j) :=
      le_trans jOne (le_congr (one_mul j) (.eqRefl _) (mul_le_mul_right j Common.one_le_two))
    exact le_congr (pw_one two) (.eqRefl _) (unit_monotone expOne)
  have same := same_cutoff (dyadic j) q ordinal (charClock s) c v l v K v p tpos tneg D
    (two*j) v canonical hr twoLe (le_refl _)
  have tail := finite_tail X j q ordinal c l K p tpos tneg D later hX
  have hnext := unit_positive (Γ := Γ) (succ s)
  have tailPaid := distance_radius_mono _ _ _ _ one (unit (succ s)) (unit_positive j) hnext
    (le_congr (.eqRefl _) (one_mul _).eqSymm (tail_paid s)) tail
  have samePaid := distance_radius_mono _ _ _ _ one (unit (succ s)) (unit_positive v) hnext
    (le_congr (.eqRefl _) (one_mul _).eqSymm (clock_paid s)) same
  have both := distance_triangle_same _ _ _ _ _ _ hnext tailPaid samePaid
  exact distance_radius_mono _ _ _ _ one (unit s) hnext (unit_positive s)
    (le_of_eq_add (d := zero) (by
      have twice : Γ ⊢[PRAAx] unit (succ s) ≐ unit s*two := pw_succ two s
      exact (congrMul (.eqRefl _) twice).eqTrans (by ipra_ring))) both

/-- The actual later Euler observation is within the requested single
dyadic unit of the earlier observation. -/
theorem sample_later (s t q ordinal tpos tneg D : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal D) (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] distanceBounded (sample t q ordinal tpos tneg D)
      (sample s q ordinal tpos tneg D) one (unit s) :=
  let timing := clock_mono s t hst
  prefix_against_sample s (dyadic (shell t)) q ordinal (charClock t) (clock t) (clock t)
    (clock t) tpos tneg D hs (dyadic_monotone (add_le_add_right (num 5) hst))
    (add_le_add_right (num 552) timing) timing timing timing

def data (q ordinal tpos tneg D : PTm n) : PTm n := pack ![q,ordinal,tpos,tneg,D]

private def field (j : Fin 5) (x : PTm n) : PTm n := at1 (projections 5 j) x

private theorem subst_field {m : ℕ} (j : Fin 5) (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

private def packed (s x : PTm n) : PTm n :=
  sample s (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x)

def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

ipra_subst data [subst_pack]
ipra_subst packed [subst_field]

theorem sample_at (s q ordinal tpos tneg D : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF s (data q ordinal tpos tneg D) ≐ sample s q ordinal tpos tneg D := by
  let xs : Fin 5 → PTm n := ![q,ordinal,tpos,tneg,D]
  let x := pack xs
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have get (j : Fin 5) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  refine run.eqTrans ?_
  have read : Γ ⊢[PRAAx] packed s x ≐ sample s (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) := by
    unfold packed
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl _,get 0,get 1,get 2,get 3,get 4]
  simpa [xs] using read

/-- Comparison to the original named observation with
a later cutoff and any eligible finite input clocks. -/
theorem prefix_against_name (s X q ordinal c l K p tpos tneg D : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal D) (hX : Γ ⊢[PRAAx] le (dyadic (shell s)) X)
    (hc : Γ ⊢[PRAAx] le (charClock s) c) (hl : Γ ⊢[PRAAx] le (clock s) l)
    (hK : Γ ⊢[PRAAx] le (clock s) K) (hp : Γ ⊢[PRAAx] le (clock s) p) :
    Γ ⊢[PRAAx] distanceBounded (prefixSample X q ordinal c l K p tpos tneg D)
      (ap2 nameF s (data q ordinal tpos tneg D)) one (unit s) :=
  distance_congr (.eqRefl _) (sample_at s q ordinal tpos tneg D).eqSymm (.eqRefl _) (.eqRefl _)
    (prefix_against_sample s X q ordinal c l K p tpos tneg D hs hX hc hl hK hp)

/-- The retained Euler series has a regular Gaussian name in the
object arithmetic, for the literal generated character packet. -/
theorem name_pointCN (q ordinal tpos tneg D : PTm n) (h : Γ ⊢[PRAAx] source q ordinal D) :
    Γ ⊢[PRAAx] pointCN nameF (data q ordinal tpos tneg D) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  have hs : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh D) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift
  have both := distance_from_later_observations
    (sample s (sh q) (sh ordinal) (sh tpos) (sh tneg) (sh D))
    (sample t (sh q) (sh ordinal) (sh tpos) (sh tneg) (sh D)) s t
    (sample_later s t _ _ _ _ _ hs.wk Prf.hyp0)
    (sample_later t s _ _ _ _ _ hs.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,t,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh q) (sh ordinal) (sh tpos) (sh tneg) (sh D)).eqSymm
      (sample_at t (sh q) (sh ordinal) (sh tpos) (sh tneg) (sh D)).eqSymm (.eqRefl _) (.eqRefl _) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerEulerName
