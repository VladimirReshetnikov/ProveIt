import IPRADerivations.AnalyticNumberTheory.GRH.ComplexQuarticDyadicTail
import IPRADerivations.AnalyticNumberTheory.GRH.ComplexQuarticPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.LogReading

/-!
# A complex quartic Cauchy name for `Re(s) ≥ 1/2`

The cutoff `q·2^(2t)` uses both numerical precisions `3t`. The exact
finite-tail bound and uniform refinement of the original evaluator control
changes in both precisions and the cutoff. The name increases the initial
dyadic exponent enough to cover the ordinate and the numerical error constant.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticCauchyName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same
  distance_from_later_observations)
open GaussianRationalHorner (positive_product)
open GaussianReconstructionRoots (distance_triangle)
open GaussianEuclideanDistanceName (pointCN)
open ComplexQuarticEvaluator (finiteValue prefix_phase_error prefix_root_error_uniform prefix_diagonal_error)
open ComplexQuarticDyadicTail (aligned_finite_tail cost)

variable {k : Nat} {Γ : List (Fm PTm k)}

private def precNumerator (N K p : PTm k) : PTm k := N*(unit K+num 3*unit p)
private def precDenominator (K p : PTm k) : PTm k := unit p*unit K

private theorem precDenominator_pos (K p : PTm k) : Γ ⊢[PRAAx] le one (precDenominator K p) :=
  positive_product _ _ (unit_positive p) (unit_positive K)

private theorem root_precision_congr (N p m a b tpos tneg den : PTm k) {K L : PTm k}
    (h : Γ ⊢[PRAAx] K ≐ L) : Γ ⊢[PRAAx]
    finiteValue N K p m a b tpos tneg den ≐ finiteValue N L p m a b tpos tneg den := by
  ipra_congr (finiteValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl _,h,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]

private theorem uniform_refinement (N K r p P m a b tpos tneg den : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hle : Γ ⊢[PRAAx] le p P) : Γ ⊢[PRAAx]
    distanceBounded (finiteValue N (K+r) P m a b tpos tneg den)
      (finiteValue N K p m a b tpos tneg den) (precNumerator N K p) (precDenominator K p) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by unfold precNumerator; ipra_ring) (.eqRefl _)
    (distance_triangle _ _ _ _ _ _ _ (unit_positive p) (unit_positive K)
      (prefix_phase_error N (K+r) a b tpos tneg den hp hle)
      (prefix_root_error_uniform N K r p a tpos tneg den hp hb hd))

/-- Compare two aligned cutoff values with independently chosen root and phase precisions.
The bound is `2·cost/2^t` plus `N(2^-p + 3·2^-K)` at each original endpoint. -/
theorem aligned_comparison (M t s K₀ K₁ p₀ p₁ m a b tpos tneg den R : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (qchP m*unit (two*t)))
    (hStart : Γ ⊢[PRAAx] le (unit (two*t)) M) (hEnd : Γ ⊢[PRAAx] le M (unit (two*(t+s)))) :
    let N₀ := qchP m*unit (two*t)
    let N₁ := qchP m*M
    let A₀ := N₀*(unit K₀+num 3*unit p₀)
    let B₀ := unit p₀*unit K₀
    let A₁ := N₁*(unit K₁+num 3*unit p₁)
    let B₁ := unit p₁*unit K₁
    Γ ⊢[PRAAx] distanceBounded (finiteValue N₁ K₁ p₁ m a b tpos tneg den)
      (finiteValue N₀ K₀ p₀ m a b tpos tneg den)
      (A₁*(unit t*B₀)+(two*cost m R*B₀+A₀*unit t)*B₁) (B₁*(unit t*B₀)) := by
  dsimp only
  let N₀ := qchP m*unit (two*t)
  let N₁ := qchP m*M
  let K := K₀+K₁
  let P := p₀+p₁+two*(t+s)
  have phase₀ : Γ ⊢[PRAAx] le p₀ P := le_trans (le_add_right _ _) (le_add_right _ _)
  have phase₁ : Γ ⊢[PRAAx] le p₁ P := le_trans (le_add_left _ _) (le_add_right _ _)
  have phaseTail : Γ ⊢[PRAAx] le (two*(t+s)) P := le_add_left _ _
  have d₀ := precDenominator_pos (Γ := Γ) K₀ p₀
  have d₁ := precDenominator_pos (Γ := Γ) K₁ p₁
  have dt := unit_positive (Γ := Γ) t
  have r₀ := uniform_refinement N₀ K₀ K₁ p₀ P m a b tpos tneg den hp hb hd phase₀
  have r₁ := uniform_refinement N₁ K₁ K₀ p₁ P m a b tpos tneg den hp hb hd phase₁
  have r₁' := distance_congr (root_precision_congr N₁ P m a b tpos tneg den (add_comm K₁ K₀ : Γ ⊢[PRAAx] _))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) r₁
  have tail := aligned_finite_tail M t s K P m a b tpos tneg den R hp hb hab hd hR hRs hStart hEnd phaseTail
  exact distance_triangle _ _ _ _ _ _ _ d₁ (positive_product _ _ dt d₀)
    (distance_symmetric _ _ _ _ d₁ r₁') (distance_triangle _ _ _ _ _ _ _ dt d₀ tail r₀)

/-- Both numerical precisions on the cofinal aligned sequence. -/
def precision (t : PTm k) : PTm k := num 3*t

/-- The literal complex quartic evaluator on one aligned dyadic stage. -/
def stageValue (t m a b tpos tneg den : PTm k) : PTm k :=
  finiteValue (qchP m*unit (two*t)) (precision t) (precision t) m a b tpos tneg den

/-- Tail and single-prefix refinement combined at the earlier stage. -/
def errorConstant (m R : PTm k) : PTm k := two*cost m R+num 4*qchP m

ipra_subst precision
ipra_subst stageValue [qchP,GaussianCoefficientNameBounds.subst_unit,ComplexQuarticEvaluator.subst_finiteValue]
ipra_subst errorConstant [qchP,ComplexQuarticDyadicTail.subst_cost]

/-- The two actual precision schedules are compared at the later stage's
precision. The earlier cutoff pays the checked `4N/2^(3t)` refinement cost. -/
theorem stage_later (t s m a b tpos tneg den R : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (qchP m*unit (two*t))) : Γ ⊢[PRAAx]
    distanceBounded (stageValue (t+s) m a b tpos tneg den) (stageValue t m a b tpos tneg den)
      (errorConstant m R) (unit t) := by
  let q := qchP m
  let N := q*unit (two*t)
  let M := unit (two*(t+s))
  let u := precision t
  let v := precision (t+s)
  have htv : Γ ⊢[PRAAx] le t (t+s) := le_add_right t s
  have hN := GaussianExponentialReference.unit_monotone (mul_le_mul_left two htv)
  have phase : Γ ⊢[PRAAx] le (two*(t+s)) v :=
    le_congr (.eqRefl _) (by dsimp only [v,precision]; ipra_ring) (le_add_right (two*(t+s)) (t+s))
  have tail := aligned_finite_tail M t s v v m a b tpos tneg den R hp hb hab hd hR hRs hN (le_refl _) phase
  have root : Γ ⊢[PRAAx] u+precision s ≐ v := by unfold u v precision; ipra_ring
  have ordered : Γ ⊢[PRAAx] le u v := mul_le_mul_left (num 3) htv
  have refined := prefix_diagonal_error N (precision s) a tpos tneg den hp hb hd ordered
  have fine := distance_congr (root_precision_congr N v m a b tpos tneg den root) (.eqRefl _) (.eqRefl _) (.eqRefl _) refined
  have units : Γ ⊢[PRAAx] unit u ≐ unit (two*t)*unit t :=
    (congrAp2 powF (by unfold u precision; ipra_ring) (.eqRefl _)).eqTrans (pw_add two (two*t) t)
  have budget : Γ ⊢[PRAAx] (N*num 4)*unit t ≐ (num 4*q)*unit u :=
    (show Γ ⊢[PRAAx] (N*num 4)*unit t ≐ (num 4*q)*(unit (two*t)*unit t) by dsimp only [N]; ipra_ring).eqTrans
      (congrMul (.eqRefl _) units.eqSymm)
  have spend := le_of_eq_add (d := zero) (budget.eqSymm.eqTrans (add_zero _).eqSymm)
  have final := distance_radius_mono _ _ _ _ _ _ (unit_positive u) (unit_positive t) spend fine
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive t) tail final

private def reserve (m R : PTm k) : PTm k := succ (blog (succ (R+errorConstant m R)))

/-- Shift requested precision by enough for the ordinate and the error constant. -/
def clock (s m R : PTm k) : PTm k := s+reserve m R

/-- The original evaluator sample at the scheduled cutoff and precisions. -/
def sample (s m a b tpos tneg den R : PTm k) : PTm k :=
  stageValue (clock s m R) m a b tpos tneg den

/-- The numerical guards for the complex source and the supplied ordinate bound. -/
def source (m a b tpos tneg den R : PTm k) : Fm PTm k :=
  Primes.prime (qchP m) ⋏ (le one b ⋏ (le b (two*a) ⋏ (le one den ⋏
    le (Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT k)) (R*den))))

ipra_subst reserve [blog]
ipra_subst clock
ipra_subst sample
ipra_subst source [qchP,Foundations.GapDecision.subst_zabs,ZT.subst]

private theorem reserve_bound (m R : PTm k) : Γ ⊢[PRAAx] le (R+errorConstant m R) (unit (reserve m R)) :=
  le_trans (le_succ_self _) (le_of_lt (lt_blog _))

private theorem cutoff_mul_bound (m t W : PTm k) (hp : Γ ⊢[PRAAx] Primes.prime (qchP m))
    (hW : Γ ⊢[PRAAx] le W (unit (two*t))) : Γ ⊢[PRAAx] le W (qchP m*unit (two*t)) := by
  have hq : Γ ⊢[PRAAx] le one (qchP m) :=
    le_congr (.eqRefl _) (prime_eq_succ_pred hp).eqSymm (Common.one_le_succ _)
  exact le_trans hW (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq))

private theorem stage_double (t : PTm k) : Γ ⊢[PRAAx] le t (two*t) :=
  le_congr (.eqRefl _) (by ipra_ring) (le_add_right t t)

/-- The literal scheduled cutoff is at least the requested precision index. -/
theorem cutoff_cofinal (s m R : PTm k) (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) : Γ ⊢[PRAAx]
    le s (qchP m*unit (two*clock s m R)) := by
  have h : Γ ⊢[PRAAx] le s (two*clock s m R) := le_trans (le_add_right _ _) (stage_double _)
  exact cutoff_mul_bound m _ _ hp (le_trans (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow s))
    (GaussianExponentialReference.unit_monotone h))

private theorem stage_congr (m a b tpos tneg den : PTm k) {t u : PTm k} (h : Γ ⊢[PRAAx] t ≐ u) :
    Γ ⊢[PRAAx] stageValue t m a b tpos tneg den ≐ stageValue u m a b tpos tneg den := by
  ipra_congr (stageValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [h,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]

/-- A later scheduled evaluation is within `2^-s` of the evaluation requested at `s`. -/
theorem later_sample (s v m a b tpos tneg den R : PTm k) (h : Γ ⊢[PRAAx] source m a b tpos tneg den R)
    (hsv : Γ ⊢[PRAAx] le s v) : Γ ⊢[PRAAx]
    distanceBounded (sample v m a b tpos tneg den R) (sample s m a b tpos tneg den R) one (unit s) := by
  let t := clock s m R
  let u := clock v m R
  let j := monus v s
  let r := reserve m R
  let C := errorConstant m R
  have hp := h.andE₁
  have hb := h.andE₂.andE₁
  have hab := h.andE₂.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₂.andE₁
  have hR := ComplexPhaseVariation.coefficient_bound tpos tneg den R hd h.andE₂.andE₂.andE₂.andE₂
  have ample := reserve_bound (Γ := Γ) m R
  have hr : Γ ⊢[PRAAx] le r t := le_add_left r s
  have rCut := GaussianExponentialReference.unit_monotone (le_trans hr (stage_double t))
  have hRs := cutoff_mul_bound m t R hp (le_trans (le_trans (le_add_right R C) ample) rCut)
  have tEq : Γ ⊢[PRAAx] u ≐ t+j :=
    (congrAdd (eq_add_of_le hsv) (.eqRefl r)).eqTrans (by dsimp only [t,clock]; ipra_ring)
  have bound := distance_congr (stage_congr m a b tpos tneg den tEq.eqSymm) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (stage_later t j m a b tpos tneg den R hp hb hab hd hR hRs)
  have hC : Γ ⊢[PRAAx] le C (unit r) := le_trans (le_add_left C R) ample
  have scale : Γ ⊢[PRAAx] unit t ≐ unit s*unit r := pw_add two s r
  have pay : Γ ⊢[PRAAx] le (C*unit s) (one*unit t) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (scale.eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right (unit s) hC)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive t) (unit_positive s) pay bound

/-- Numerical parameters of the primitive-recursive name. -/
def data (m a b tpos tneg den R : PTm k) : PTm k :=
  pairT (pairT m (pairT a b)) (pairT (pairT tpos tneg) (pairT den R))

private def packed (s x : PTm k) : PTm k :=
  let u := fstT x
  let v := sndT x
  sample s (fstT u) (fstT (sndT u)) (sndT (sndT u)) (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v))

/-- The fixed primitive-recursive Gaussian name of the literal complex quartic sum. -/
def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

ipra_subst data
ipra_subst packed

/-- Decode the name's observation to the actual finite evaluator. -/
theorem sample_at (s m a b tpos tneg den R : PTm k) : Γ ⊢[PRAAx]
    ap2 nameF s (data m a b tpos tneg den R) ≐ sample s m a b tpos tneg den R := by
  let x := data m a b tpos tneg den R
  let u := pairT m (pairT a b)
  let v := pairT (pairT tpos tneg) (pairT den R)
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have eu : Γ ⊢[PRAAx] fstT x ≐ u := fst_pair u v
  have ev : Γ ⊢[PRAAx] sndT x ≐ v := snd_pair u v
  have mEq := (congrFst eu).eqTrans (fst_pair m (pairT a b))
  have ab := (congrSnd eu).eqTrans (snd_pair m (pairT a b))
  have tp := (congrFst ev).eqTrans (fst_pair (pairT tpos tneg) (pairT den R))
  have dn := (congrSnd ev).eqTrans (snd_pair (pairT tpos tneg) (pairT den R))
  refine run.eqTrans ?_
  unfold packed
  ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl _,mEq,(congrFst ab).eqTrans (fst_pair a b),(congrSnd ab).eqTrans (snd_pair a b),
      (congrFst tp).eqTrans (fst_pair tpos tneg),(congrSnd tp).eqTrans (snd_pair tpos tneg),
      (congrFst dn).eqTrans (fst_pair den R),(congrSnd dn).eqTrans (snd_pair den R)]

/-- The two independent observation precisions satisfy the object-theory Cauchy condition. -/
theorem name_pointCN (m a b tpos tneg den R : PTm k) (h : Γ ⊢[PRAAx] source m a b tpos tneg den R) :
    Γ ⊢[PRAAx] pointCN nameF (data m a b tpos tneg den R) := by
  let sh (x : PTm k) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (k+2) := var 1
  let v : PTm (k+2) := var 0
  have hs : Δ ⊢[PRAAx] source (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift
  have both := distance_from_later_observations (sample s (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R))
    (sample v (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R)) s v
    (later_sample s v _ _ _ _ _ _ _ hs.wk Prf.hyp0) (later_sample v s _ _ _ _ _ _ _ hs.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,v,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R)).eqSymm
      (sample_at v (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R)).eqSymm (.eqRefl _) (.eqRefl _) both

/-- A closed iPRA proof for the literal complex quartic Cauchy name. -/
theorem name_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (source (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) ⟶
      pointCN nameF (data (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))) :=
  closeUniv 7 (.impI (name_pointCN _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticCauchyName
