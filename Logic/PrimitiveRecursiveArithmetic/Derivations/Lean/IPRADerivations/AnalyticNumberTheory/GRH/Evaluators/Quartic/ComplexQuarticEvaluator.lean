import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeight
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-!
# The finite complex quartic evaluator

The original quartic class bits form a Gaussian integer at each positive
index. Its scaled numerator, divided by the dyadic root precision, is
multiplied by the original complex phase observation. The existing Gaussian
sum program adds precisely those products at the supplied cutoff.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticEvaluator

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale normSq)
open GaussianRationalHorner (ofGaussian qmul qadd qzero canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The four original class coefficients at the residue of the index. -/
def classCode (m n : PTm k) : PTm k :=
  let c := rem n (qchP m)
  code ⟨inst2 quartC0 c m, inst2 quartC2 c m⟩ ⟨inst2 quartC1 c m, inst2 quartC3 c m⟩

/-- The class coefficient multiplied by the compiled normalized real weight. -/
def weightedClass (K m a b n : PTm k) : PTm k :=
  ofGaussian (scale (rootWeight K a b n) (classCode m n)) (unit K)

/-- The actual summand of index `n`, including its finite phase observation. -/
def summand (K p m a b tpos tneg den n : PTm k) : PTm k :=
  qmul (weightedClass K m a b n) (ComplexPhase.sample p n tpos tneg den)

/-- Store the real-weight and phase parameters in two groups. -/
def data (K p m a b tpos tneg den : PTm k) : PTm k :=
  pairT (pairT (pairT K m) (pairT a b)) (pairT (pairT p den) (pairT tpos tneg))

def body : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  summand (fstT (fstT x)) (fstT (fstT y)) (sndT (fstT x))
    (fstT (sndT x)) (sndT (sndT x)) (fstT (sndT y)) (sndT (sndT y)) (sndT (fstT y)) (succ (var 0))

/-- The literal finite sum, evaluated by the standard Gaussian sum. -/
def finiteValue (N K p m a b tpos tneg den : PTm k) : PTm k :=
  GaussianRationalFiniteSum.sum body N (data K p m a b tpos tneg den)

/-- Primitive-recursive interface with numerical cutoff and packed data. -/
def prefixF : PR 2 := PTm.toPR (GaussianRationalFiniteSum.sum body (var 0) (var 1))

ipra_subst classCode [ComplexLogarithmRemainder.subst_code, ZT.subst, subst_inst2, qchP, rem, two, one]
ipra_subst weightedClass [GaussianCoefficientNameBounds.subst_unit]
ipra_subst summand [ComplexPhase.subst_sample]
ipra_subst data
ipra_subst finiteValue [GaussianRationalFiniteSum.subst_sum]

theorem shift_data (K p m a b tpos tneg den : PTm k) :
    Syn.shift (data K p m a b tpos tneg den) =
      data (Syn.shift K) (Syn.shift p) (Syn.shift m) (Syn.shift a) (Syn.shift b)
        (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den) := by
  simp only [Syn.shift, subst_data]

/-- The compiled body reads the actual weighted phase at the next positive index. -/
theorem body_at (i K p m a b tpos tneg den : PTm k) :
    Γ ⊢[PRAAx] inst2 body i (data K p m a b tpos tneg den) ≐
      summand K p m a b tpos tneg den (succ i) := by
  let x := pairT (pairT K m) (pairT a b)
  let y := pairT (pairT p den) (pairT tpos tneg)
  have hx : Γ ⊢[PRAAx] fstT (data K p m a b tpos tneg den) ≐ x := fst_pair x y
  have hy : Γ ⊢[PRAAx] sndT (data K p m a b tpos tneg den) ≐ y := snd_pair x y
  have hKm := (congrFst hx).eqTrans (fst_pair (pairT K m) (pairT a b))
  have hab := (congrSnd hx).eqTrans (snd_pair (pairT K m) (pairT a b))
  have hPd := (congrFst hy).eqTrans (fst_pair (pairT p den) (pairT tpos tneg))
  have ht := (congrSnd hy).eqTrans (snd_pair (pairT p den) (pairT tpos tneg))
  simp only [inst2, body, subst_summand, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, ConciseIPRA.PTm.subst_succ]
  ipra_congr (summand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [(congrFst hKm).eqTrans (fst_pair K m), (congrFst hPd).eqTrans (fst_pair p den),
      (congrSnd hKm).eqTrans (snd_pair K m), (congrFst hab).eqTrans (fst_pair a b),
      (congrSnd hab).eqTrans (snd_pair a b), (congrFst ht).eqTrans (fst_pair tpos tneg),
      (congrSnd ht).eqTrans (snd_pair tpos tneg), (congrSnd hPd).eqTrans (snd_pair p den), .eqRefl _]

/-- Read the supplied cutoff and data through the actual primitive-recursive program. -/
theorem prefix_at (N K p m a b tpos tneg den : PTm k) :
    Γ ⊢[PRAAx] ap2 prefixF N (data K p m a b tpos tneg den) ≐ finiteValue N K p m a b tpos tneg den := by
  simpa only [prefixF, finiteValue, ap2, GaussianRationalFiniteSum.subst_sum, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    toPR_eq (Γ := Γ) (GaussianRationalFiniteSum.sum body (var 0) (var 1) : PTm 2) ![N,data K p m a b tpos tneg den]

theorem prefix_zero (K p m a b tpos tneg den : PTm k) :
    Γ ⊢[PRAAx] finiteValue zero K p m a b tpos tneg den ≐ qzero :=
  GaussianRationalFiniteSum.sum_zero _ _

/-- Read the next term without unfolding either of the numerical approximants. -/
theorem prefix_succ (N K p m a b tpos tneg den : PTm k) :
    Γ ⊢[PRAAx] finiteValue (succ N) K p m a b tpos tneg den ≐
      qadd (finiteValue N K p m a b tpos tneg den) (summand K p m a b tpos tneg den (succ N)) :=
  (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
    (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) (body_at _ _ _ _ _ _ _ _ _))

theorem prefix_canonical (N K p m a b tpos tneg den : PTm k) :
    Γ ⊢[PRAAx] canonical (finiteValue N K p m a b tpos tneg den) :=
  GaussianRationalFiniteSum.sum_canonical body N _

private theorem signed_part_bound (x y : PTm k) : Γ ⊢[PRAAx] le (LeanProofs.IPRA.Foundations.GapDecision.zabs (⟨x,y⟩ : ZT k)) (x+y) :=
  add_le_add₂ (Common.monus_le_self x y) (Common.monus_le_self y x)

/-- The actual class code has Gaussian L1 norm at most one. -/
theorem class_norm {m : PTm k} (n : PTm k) (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] le (GaussianL1.norm1 (classCode m n)) one := by
  let c := rem n (qchP m)
  let A := inst2 quartC0 c m
  let B := inst2 quartC1 c m
  let C := inst2 quartC2 c m
  let D := inst2 quartC3 c m
  let x : ZT k := ⟨A,C⟩
  let y : ZT k := ⟨B,D⟩
  have normRead : Γ ⊢[PRAAx] GaussianL1.norm1 (classCode m n) ≐ LeanProofs.IPRA.Foundations.GapDecision.zabs x + LeanProofs.IPRA.Foundations.GapDecision.zabs y :=
    congrAdd (LeanProofs.IPRA.Foundations.GapDecision.zabs_congr (ComplexLogarithmRemainder.eval_re_code x y))
      (LeanProofs.IPRA.Foundations.GapDecision.zabs_congr (ComplexLogarithmRemainder.eval_im_code x y))
  have mass : Γ ⊢[PRAAx] le ((A+C)+(B+D)) one :=
    le_congr (by ipra_ring) (.eqRefl _) (qch_bound_at (c := c) hm)
  exact le_congr normRead.eqSymm (.eqRefl _)
    (le_trans (add_le_add₂ (signed_part_bound A C) (signed_part_bound B D)) mass)

/-- Each compiled multiplier lies in the unit disk after dyadic normalization. -/
theorem weighted_class_bound {m : PTm k} (K a b n : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] bounded (weightedClass K m a b n) one one := by
  let w := rootWeight K a b n
  let z := classCode m n
  let u := scale w z
  let S := unit K
  have hS := unit_positive (Γ := Γ) K
  have H : Γ ⊢[PRAAx] le (GaussianL1.norm1 u) S :=
    le_trans (le_congr (GaussianL1.norm1_scale w z).eqSymm (Common.mul_one_right w)
      (mul_le_mul_left w (class_norm n hm))) (rw_le K a b n)
  have sq := le_trans (GaussianL1.normSq_le_norm1_square (Γ := Γ) u) (Common.mul_le_mul H H)
  exact GaussianRationalMetric.bounded_of_cleared _ u S one one hS (le_refl one)
    (GaussianRationalHorner.ofGaussian_represents u S hS) (le_congr (by ipra_ring) (by ipra_ring) sq)

/-- With the real weights held fixed, each summand changes by at most one
phase-precision unit. -/
theorem summand_phase_error {m p q : PTm k} (K a b tpos tneg den i : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (summand K q m a b tpos tneg den (succ i))
      (summand K p m a b tpos tneg den (succ i)) one (unit p) :=
  GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ (unit_positive p)
    (weighted_class_bound K a b (succ i) hm)
    (ComplexPhase.later_error p q (succ i) tpos tneg den (Common.one_le_succ i) hpq)

/-- The actual length-`N` output changes by at most `N / 2^p` when phase
precision increases from `p` to `q`. -/
theorem prefix_phase_error {m p q : PTm k} (N K a b tpos tneg den : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N K q m a b tpos tneg den)
      (finiteValue N K p m a b tpos tneg den) N (unit p) := by
  let x := data K q m a b tpos tneg den
  let y := data K p m a b tpos tneg den
  refine distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right N) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance body body N x y one (unit p) (unit_positive p) ?_)
  refine .allI (.impI ?_)
  have hm' := AnalyticNumberTheory.Fermat.prime_shift hm
  rw [qch_shift_P] at hm'
  have hpq' : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift p) (Syn.shift q) := by
    simpa only [Fm.shift, subst_le, Syn.shift] using hpq.shift
  have shiftOne : Syn.shift (one : PTm k) = one := by simp [Syn.shift]
  have shiftUnit : Syn.shift (unit p) = unit (Syn.shift p) := by
    simp only [Syn.shift, GaussianCoefficientNameBounds.subst_unit]
  simp only [x, y, shift_data, shiftOne, shiftUnit]
  exact distance_congr (body_at _ _ _ _ _ _ _ _ _).eqSymm (body_at _ _ _ _ _ _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (summand_phase_error _ _ _ _ _ _ (var 0) hm'.wk hpq'.wk)

/-- A requested finite tolerance `2^-s` is met whenever the phase budget has
`N · 2^s ≤ 2^p`. -/
theorem prefix_phase_requested {m p q : PTm k} (N K a b tpos tneg den s : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpq : Γ ⊢[PRAAx] le p q)
    (hbudget : Γ ⊢[PRAAx] le (N * unit s) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N K q m a b tpos tneg den)
      (finiteValue N K p m a b tpos tneg den) one (unit s) :=
  GaussianRationalDistanceOrder.distance_radius_mono _ _ N (unit p) one (unit s)
    (unit_positive p) (unit_positive s) (le_congr (.eqRefl _) (one_mul _).eqSymm hbudget)
    (prefix_phase_error N K a b tpos tneg den hm hpq)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticEvaluator
