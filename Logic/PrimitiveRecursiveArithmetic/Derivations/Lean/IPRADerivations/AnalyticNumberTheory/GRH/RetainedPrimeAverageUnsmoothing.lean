import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra

/-!
# Finite one-sided unsmoothing in iPRA

The original Perron ramp is constant up to the cutoff and proportional
to the distance from the upper cutoff on the next `h` coefficient
rows. Its average differs from the cutoff sum by at most `h` times a
uniform coefficient bound on those rows.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimeAverageUnsmoothing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianUniformFiniteSumBound (summandsBounded summand_bound_at uniform_sum_bound)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)

open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length subst_sequence)
open GaussianRationalSyntheticDivision (canonicalCoefficients subst_canonicalCoefficients canonical_coefficient_at)
open GaussianRationalSumSegments (entriesEqual segment subst_segment segment_lookup prefix_entries_congr
  sum_segment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Numerator of the original ramp at coefficient index `j`. -/
def rampNumerator (y h j : PTm n) : PTm n :=
  monus (monus (y+h) j) (monus y j)

ipra_subst rampNumerator

theorem ramp_at_cutoff (y h j : PTm n) (hj : Γ ⊢[PRAAx] le j y) :
    Γ ⊢[PRAAx] rampNumerator y h j ≐ h := by
  let d := monus y j
  have align : Γ ⊢[PRAAx] y+h ≐ (h+d)+j :=
    (congrAdd (eq_add_of_le hj) (.eqRefl h)).eqTrans (by dsimp only [d]; ipra_ring)
  exact (congrMonus ((congrMonus align (.eqRefl j)).eqTrans (add_monus _ _)) (.eqRefl d)).eqTrans
    (add_monus h d)

theorem ramp_at_window (y h j : PTm n) :
    Γ ⊢[PRAAx] rampNumerator y h (y+succ j) ≐ monus h (succ j) := by
  have erase := monus_add (Γ := Γ) y (succ j)
  have steps : Γ ⊢[PRAAx] monus (y+h) (y+succ j) ≐ monus h (succ j) :=
    (congrMonus (by ipra_ring) (by ipra_ring)).eqTrans (monus_add_add h (succ j) y)
  exact (congrMonus steps erase).eqTrans (monus_zero _)

/-- Parameters shared by the two sums over the original window `(y,y+h]`. -/
def windowData (y h x : PTm n) : PTm n := pairT y (pairT h x)

ipra_subst windowData [subst_pairT]

def windowBody (f : PTm 2) : PTm 2 :=
  inst2 f (fstT (var 1)+succ (var 0)) (sndT (sndT (var 1)))

def weightedBody (f : PTm 2) : PTm 2 :=
  let h := fstT (sndT (var 1))
  qmul (radiusPoint (monus h (succ (var 0))) h) (windowBody f)

theorem window_at (f : PTm 2) (y h x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (windowBody f) j (windowData y h x) ≐ inst2 f (y+succ j) x := by
  change Γ ⊢[PRAAx] Syn.subst ![j,windowData y h x]
    (inst2 f (fstT (var 1)+succ (var 0)) (sndT (sndT (var 1)))) ≐ _
  simp only [subst_inst2,subst_fstT,subst_sndT,LeanProofs.IPRA.PTm.subst_add,
    ConciseIPRA.PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 f (congrAdd (fst_pair y (pairT h x)) (.eqRefl (succ j)))
    ((congrSnd (snd_pair y (pairT h x))).eqTrans (snd_pair h x))

theorem weighted_at (f : PTm 2) (y h x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody f) j (windowData y h x) ≐
      qmul (radiusPoint (monus h (succ j)) h) (inst2 f (y+succ j) x) := by
  have raw := window_at (Γ := Γ) f y h x j
  unfold weightedBody
  change Γ ⊢[PRAAx] Syn.subst ![j,windowData y h x]
    (qmul (radiusPoint (monus (fstT (sndT (var 1))) (succ (var 0)))
      (fstT (sndT (var 1)))) (windowBody f)) ≐ _
  simp only [GaussianRationalHorner.subst_qmul,subst_radiusPoint,LeanProofs.IPRA.PTm.subst_monus,
    subst_fstT,subst_sndT,ConciseIPRA.PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hh := (congrFst (snd_pair (Γ := Γ) y (pairT h x))).eqTrans (fst_pair h x)
  exact GaussianRationalSyntheticDivision.qmul_congr
    (GaussianDominantPairAlgebra.radius_congr (congrMonus hh (.eqRefl _)) hh) raw

/-- The coefficients of the average on the window have magnitude at most one. -/
theorem window_weight_bound (h j : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] bounded (radiusPoint (monus h (succ j)) h) one one :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hh (le_refl one)
    (le_congr (by ipra_ring) (by ipra_ring) (Common.monus_le_self h (succ j))) (radius_bounded _ _ hh)

/-- The unsmoothed coefficient sum through the lower cutoff. -/
def cutoff (f : PTm 2) (y x : PTm n) : PTm n := sum f (succ y) x

/-- The exact one-sided average with the ramp reduced on the two ranges. -/
def smoothed (f : PTm 2) (y h x : PTm n) : PTm n :=
  qadd (cutoff f y x) (sum (weightedBody f) h (windowData y h x))

theorem average_difference (f : PTm 2) (y h x : PTm n) :
    Γ ⊢[PRAAx] qsub (smoothed f y h x) (cutoff f y x) ≐
      sum (weightedBody f) h (windowData y h x) :=
  GaussianRationalSyntheticDivision.qadd_sub_cancel _ _ (sum_canonical _ _ _)

/-- The object unsmoothing payment is `h` times the coefficient budget
on the original window, at the original budget denominator. -/
theorem average_distance (f : PTm 2) (y h x B D : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] summandsBounded (windowBody f) h (windowData y h x) B D) :
    Γ ⊢[PRAAx] distanceBounded (smoothed f y h x) (cutoff f y x) (h*B) D := by
  have weighted : Γ ⊢[PRAAx] summandsBounded (weightedBody f) h (windowData y h x) B D := by
    refine .allI (.impI ?_)
    let y' := Syn.shift y
    let h' := Syn.shift h
    let x' := Syn.shift x
    let j : PTm (n+1) := var 0
    have steps : Γ.map Fm.shift ⊢[PRAAx] summandsBounded (windowBody f) h' (windowData y' h' x')
        (Syn.shift B) (Syn.shift D) := by
      simpa only [y',h',x',Fm.shift,Syn.shift,GaussianUniformFiniteSumBound.subst_summandsBounded,subst_windowData]
        using rows.shift
    have hH : Γ.map Fm.shift ⊢[PRAAx] le one h' := by simpa [h',Fm.shift,Syn.shift] using hh.shift
    have hd : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D) := by simpa [Fm.shift,Syn.shift] using hD.shift
    have base := bound_congr (window_at f y' h' x' j) (.eqRefl _) (.eqRefl _)
      (summand_bound_at _ _ _ _ _ j steps.wk Prf.hyp0)
    have product := bounded_product_one_left hd.wk (window_weight_bound h' j hH.wk) base
    have result := bound_congr (weighted_at f y' h' x' j).eqSymm (one_mul _) (.eqRefl _) product
    simpa only [y',h',x',j,Syn.shift,subst_windowData] using result
  exact bound_congr (average_difference f y h x).eqSymm (.eqRefl _) (.eqRefl _)
    (uniform_sum_bound (weightedBody f) h (windowData y h x) B D hD weighted)

/-- The literal Perron weight, before separating the two index ranges. -/
def rampBody (f : PTm 2) : PTm 2 :=
  let y := fstT (var 1)
  let h := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  qmul (radiusPoint (rampNumerator y h (var 0)) h) (inst2 f (var 0) x)

private theorem ramp_body_at (f : PTm 2) (y h x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (rampBody f) j (windowData y h x) ≐
      qmul (radiusPoint (rampNumerator y h j) h) (inst2 f j x) := by
  let actual := windowData y h x
  change Γ ⊢[PRAAx] Syn.subst ![j,actual] (qmul (radiusPoint
    (rampNumerator (fstT (var 1)) (fstT (sndT (var 1))) (var 0)) (fstT (sndT (var 1))))
      (inst2 f (var 0) (sndT (sndT (var 1))))) ≐ _
  simp only [GaussianRationalHorner.subst_qmul,subst_radiusPoint,subst_rampNumerator,subst_inst2,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have ay : Γ ⊢[PRAAx] fstT actual ≐ y := fst_pair y (pairT h x)
  have ah : Γ ⊢[PRAAx] fstT (sndT actual) ≐ h :=
    (congrFst (snd_pair y (pairT h x))).eqTrans (fst_pair h x)
  have ax : Γ ⊢[PRAAx] sndT (sndT actual) ≐ x :=
    (congrSnd (snd_pair y (pairT h x))).eqTrans (snd_pair h x)
  have ramp : Γ ⊢[PRAAx] rampNumerator (fstT actual) (fstT (sndT actual)) j ≐ rampNumerator y h j := by
    ipra_congr (rampNumerator (var 0) (var 1) (var 2) : PTm 3) with [ay,ah,.eqRefl _]
  exact GaussianRationalSyntheticDivision.qmul_congr
    (GaussianDominantPairAlgebra.radius_congr ramp ah) (congrInst2 f (.eqRefl _) ax)

private theorem ramp_first (f : PTm 2) (y h x j : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hj : Γ ⊢[PRAAx] le j y) (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (inst2 f j x)) :
    Γ ⊢[PRAAx] inst2 (rampBody f) j (windowData y h x) ≐ inst2 f j x := by
  have unit := (GaussianDominantPairAlgebra.radius_congr (ramp_at_cutoff y h j hj) (.eqRefl h)).eqTrans
    (GaussianRationalTravelScaling.diagonal_point h hh)
  exact (ramp_body_at f y h x j).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr unit (.eqRefl _)).eqTrans
      ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
        (GaussianReciprocalHorner.qmul_one_right _ hc)))

private theorem ramp_window (f : PTm 2) (y h x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (rampBody f) (succ y+j) (windowData y h x) ≐
      inst2 (weightedBody f) j (windowData y h x) := by
  have idx : Γ ⊢[PRAAx] succ y+j ≐ y+succ j := by ipra_ring
  have atWindow : Γ ⊢[PRAAx] inst2 (rampBody f) (y+succ j) (windowData y h x) ≐
      qmul (radiusPoint (monus h (succ j)) h) (inst2 f (y+succ j) x) := (ramp_body_at f y h x (y+succ j)).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr
      (GaussianDominantPairAlgebra.radius_congr (ramp_at_window y h j) (.eqRefl _)) (.eqRefl _))
  exact (congrInst2 (rampBody f) idx (.eqRefl _)).eqTrans
    (atWindow.eqTrans (weighted_at f y h x j).eqSymm)

/-- Splitting the literal full ramp sum yields the cutoff sum plus the
weighted half-open window. -/
theorem literal_average_eq (f : PTm 2) (y h x : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (canon : Γ ⊢[PRAAx] canonicalCoefficients (sequence f (succ y) x)) :
    Γ ⊢[PRAAx] sum (rampBody f) (succ (y+h)) (windowData y h x) ≐ smoothed f y h x := by
  let A := succ y
  let Q := sequence (rampBody f) (A+h) (windowData y h x)
  let P := sequence f A x
  let W := sequence (weightedBody f) h (windowData y h x)
  have ea : Γ ⊢[PRAAx] succ (y+h) ≐ A+h := (succ_add y h).eqSymm
  have front : Γ ⊢[PRAAx] entriesEqual Q P A := by
    refine .allI (.impI ?_)
    simp only [Q,P,A,Syn.shift,subst_sequence,subst_windowData,
      LeanProofs.IPRA.PTm.subst_add,ConciseIPRA.PTm.subst_succ]
    let j : PTm (n+1) := var 0
    let y' := Syn.shift y
    let h' := Syn.shift h
    let x' := Syn.shift x
    have pc : Γ.map Fm.shift ⊢[PRAAx] canonicalCoefficients (sequence f (succ y') x') := by
      simpa [y',x',Fm.shift,Syn.shift] using canon.shift
    have ph : Γ.map Fm.shift ⊢[PRAAx] le one h' := by simpa [h',Fm.shift,Syn.shift] using hh.shift
    have headBound : (lt j (succ y') :: Γ.map Fm.shift) ⊢[PRAAx] lt j (succ y') := Prf.hyp0
    have fullBound := le_trans headBound (le_add_right (succ y') h')
    have len := lt_congr (.eqRefl j) (sequence_length f (succ y') x').eqSymm headBound
    have base := sequence_decode f (x := x') headBound
    have c := GaussianRationalHorner.canonical_congr base.eqSymm
      (canonical_coefficient_at _ j pc.wk len)
    exact (sequence_decode (rampBody f) (x := windowData y' h' x') fullBound).eqTrans
      ((ramp_first f y' h' x' j ph.wk (Order.le_of_lt_succ headBound) c).eqTrans base.eqSymm)
  have tail : Γ ⊢[PRAAx] entriesEqual (segment Q A h) W h := by
    refine .allI (.impI ?_)
    simp only [Q,W,A,Syn.shift,subst_segment,subst_sequence,subst_windowData,
      LeanProofs.IPRA.PTm.subst_add,ConciseIPRA.PTm.subst_succ]
    let j : PTm (n+1) := var 0
    let y' := Syn.shift y
    let h' := Syn.shift h
    let x' := Syn.shift x
    have hj : (lt j h' :: Γ.map Fm.shift) ⊢[PRAAx] lt j h' := Prf.hyp0
    have live : (lt j h' :: Γ.map Fm.shift) ⊢[PRAAx] lt (succ y'+j) (succ y'+h') :=
      le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ hj (le_refl (succ y')))
    exact (segment_lookup _ _ _ j hj).eqTrans
      ((sequence_decode (rampBody f) (x := windowData y' h' x') live).eqTrans
        ((ramp_window f y' h' x' j).eqTrans
          (sequence_decode (weightedBody f) (x := windowData y' h' x') hj).eqSymm))
  have cut := prefix_entries_congr Q P A A front (le_refl A)
  have win := (sum_segment Q A h).eqTrans (prefix_entries_congr _ W h h tail (le_refl h))
  exact (GaussianRationalFiniteSum.sum_index_congr (rampBody f) ea (.eqRefl _)).eqTrans
    ((GaussianRationalSumSegments.sum_split Q A h).eqTrans (GaussianRationalSyntheticDivision.qadd_congr cut win))

/-- Unsmoothing directly from the literal Perron coefficient sum. -/
theorem literal_average_distance (f : PTm 2) (y h x B D : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hD : Γ ⊢[PRAAx] le one D)
    (canon : Γ ⊢[PRAAx] canonicalCoefficients (sequence f (succ y) x))
    (rows : Γ ⊢[PRAAx] summandsBounded (windowBody f) h (windowData y h x) B D) :
    Γ ⊢[PRAAx] distanceBounded (sum (rampBody f) (succ (y+h)) (windowData y h x))
      (cutoff f y x) (h*B) D :=
  GaussianRationalDistanceOrder.distance_congr (literal_average_eq f y h x hh canon).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (average_distance f y h x B D hh hD rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimeAverageUnsmoothing
