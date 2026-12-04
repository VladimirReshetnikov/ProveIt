import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightEdgeTail
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseMagnitude

/-! # Sharp absolute row decay of the original sampler on the right strip -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterRightStripTail

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weight weightedPhase weight_bound)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalMetric (bounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GeneratedExponentTables (count)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimeFactor (primeSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_weight (K a b N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (pw N two*rootWeight K a b N) (unit K) := by
  let w := rootWeight K a b N
  let S := pw N two
  have small : Γ ⊢[PRAAx] le (pw S b) (pw N a) :=
    le_congr (pw_pow N two b).eqSymm (.eqRefl _) (pw_le_pw_exp hN ha)
  have test : Γ ⊢[PRAAx] le (pw (S*w) b) (pw (unit K) b) :=
    le_congr ((pw_mul_bases S w b).eqTrans (mul_comm _ _)).eqSymm (pw_pow two K b).eqSymm
      (le_trans (mul_le_mul_left (pw w b) small) (rw_spec_le K a b N hb))
  have bs := Common.pos_of_one_le hb
  exact PowerCleared.pw_le_cancel (le_congr (congrAp2 powF bs (.eqRefl _)) (congrAp2 powF bs (.eqRefl _)) test)

theorem phase_bound (p N tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one den) (hp : Γ ⊢[PRAAx] le (num 7) p) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.sample p N tpos tneg den) (num 65) (num 64) := by
  have hu : Γ ⊢[PRAAx] le (num 128) (unit p) :=
    le_congr (pw_numeral 2 7) (.eqRefl _) (pw_le_pw_exp (le_succ_self one) hp)
  exact bounded_radius_mono _ _ _ _ _ (unit_positive p) (Common.one_le_succ (num 63))
    (le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add (le_refl (num 64*unit p)) hu))
    (ComplexPhaseMagnitude.sample_bound p N tpos tneg den (.andI hN hd))

/-- The raw weighted phase at real part at least two has a reciprocal-square bound. -/
theorem weighted_phase_square_bound (K p N a b tpos tneg den : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den N) (num 65) (pw N two*num 64) := by
  let P := pw N two
  have hP : Γ ⊢[PRAAx] le one P := pw_one_le hN _
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have hReal : Γ ⊢[PRAAx] bounded (weight K a b N) one P :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) hP
      (le_congr (mul_comm _ _) (one_mul _).eqSymm (square_weight K a b N hb ha hN)) (weight_bound K a b N)
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hP h64 hReal (phase_bound p N tpos tneg den hN hd hp))

theorem strip_factor_bound (q ordinal c K p N a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (primeSample q ordinal c K p N a b tpos tneg den) (num 17) (num 16*pw N two) := by
  let P := pw N two
  have hP : Γ ⊢[PRAAx] le one P := pw_one_le hN _
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have hPhase := weighted_phase_square_bound K p N a b tpos tneg den hp hN hb ha hd
  have hChar := LocalEulerScheduledUnit.sample_unit_reserve q ordinal c N hq ho hc
  have all := bounded_product _ _ _ _ _ _ h64 (positive_product _ _ hP h64) hChar hPhase
  have su : Γ ⊢[PRAAx] le (num 65*num 65*(num 16*P)) (num 17*(num 64*(P*num 64))) := by
    have e : Γ ⊢[PRAAx] le (num 65*num 65*num 16) (num 17*num 64*num 64) :=
      le_of_eq_add (d := num 2032) (by ipra_ring)
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left P e)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h64 (positive_product _ _ hP h64))
    (positive_product _ _ (Common.one_le_succ (num 15)) hP) su all

open CorrectedCharacterWeightedTail (body)
open ChangedLevelPrimePrefix (source_row prefixData subst_prefixData)
open GaussianRationalFiniteProduct (offset_at)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)
open GaussianRationalFiniteSum (sum)
open GeneratedExponentTables (subst_count)

/-- From the fourth term onward, the fixed reciprocal-square telescope
bounds an arbitrary finite suffix on the full closed right strip. -/
theorem tail_after_three (q ordinal c K p L a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (sum (offB body) L (pairT (num 3) (prefixData q ordinal c K p a b tpos tneg den)))
      (num 17) (num 16*num 3) := by
  let x := prefixData q ordinal c K p a b tpos tneg den
  refine tail_bound (offB body) (num 3) L (num 17) (num 16) (pairT (num 3) x)
    (Common.one_le_succ (num 2)) (Common.one_le_succ (num 15)) (.allI ?_)
  let sh (v : PTm n) := Syn.shift v
  let Δ := Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let N := succ (num 3+i)
  have hq' : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := Common.pos_shift hq
  have ho' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift
  have hc' : Δ ⊢[PRAAx] le (num 552) (sh c) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hc.shift
  have hp' : Δ ⊢[PRAAx] le (num 7) (sh p) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hp.shift
  have ha' : Δ ⊢[PRAAx] le (two*sh b) (sh a) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,two,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using ha.shift
  have hb' : Δ ⊢[PRAAx] le one (sh b) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hb.shift
  have hd' : Δ ⊢[PRAAx] le one (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hd.shift
  let x' := prefixData (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
  have fold := (offset_at (Γ := Δ) body (num 3) i x').eqTrans
    (source_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (num 3+i) hq')
  have bound := strip_factor_bound (sh q) (sh ordinal) (sh c) (sh K) (sh p) N (sh a) (sh b) (sh tpos) (sh tneg)
    (sh den) hq' ho' hc' hp' (Common.one_le_succ _) hb' ha' hd'
  simpa only [rows,Δ,sh,Syn.shift,i,x,x',N,subst_prefixData,subst_pairT,PTm.subst_num] using
    bound_congr fold.eqSymm (.eqRefl _) (congrMul (.eqRefl _) (Common.pw_two N)) bound

open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open GaussianRationalFiniteSum (sum_canonical sum_succ sum_singleton)


private theorem step_bound (x i A B : PTm n)
    (h : Γ ⊢[PRAAx] bounded (inst2 body i x) A B)
    (hcan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (inst2 body i x)) :
    Γ ⊢[PRAAx] distanceBounded (sum body (succ i) x) (sum body i x) A B := by
  have e : Γ ⊢[PRAAx] GaussianRationalMetric.qsub (sum body (succ i) x) (sum body i x) ≐ inst2 body i x :=
    (qsub_congr (GaussianRationalFiniteSum.sum_succ body i x) (.eqRefl (sum body i x))).eqTrans
      (qadd_sub_cancel (sum body i x) (inst2 body i x) hcan)
  exact bound_congr e.eqSymm (.eqRefl A) (.eqRefl B) h

/-- The actual raw prefix is within 425/576 of its first term at real
part at least two, uniformly in the length of the remaining suffix. -/
theorem strip_prefix_against_first (q ordinal c K p L a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    let x := prefixData q ordinal c K p a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (sum body (num 3+L) x) (sum body one x) (num 425) (num 576) := by
  let x := prefixData q ordinal c K p a b tpos tneg den
  let Y := sum (offB body) L (pairT (num 3) x)
  let u := sum body one x
  let v := sum body two x
  let w := sum body (num 3) x
  let z := sum body (num 3+L) x
  have htail := tail_after_three q ordinal c K p L a b tpos tneg den hq ho hc hp hb ha hd
  have tailRead := (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) body (num 3) L x) (.eqRefl w)).eqTrans
    (qadd_sub_cancel w Y (sum_canonical (offB body) L (pairT (num 3) x)))
  have eTail : Γ ⊢[PRAAx] distanceBounded z w (num 17) (num 16*num 3) :=
    bound_congr tailRead.eqSymm (.eqRefl _) (.eqRefl _) htail
  have step (i : PTm n) : Γ ⊢[PRAAx] distanceBounded (sum body (succ i) x) (sum body i x)
      (num 17) (num 16*pw (succ i) two) := by
    have read := source_row q ordinal c K p a b tpos tneg den i hq
    exact step_bound x i _ _ (bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (strip_factor_bound q ordinal c K p (succ i) a b tpos tneg den hq ho hc hp
        (Common.one_le_succ i) hb ha hd))
      (GaussianRationalHorner.canonical_congr read (GaussianRationalHorner.qmul_canonical _ _))
  have e2 : Γ ⊢[PRAAx] distanceBounded v u (num 17) (num 64) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
      ((congrMul (.eqRefl (num 16)) (Common.pw_two two)).eqTrans (by ipra_ring)) (step one)
  have e3 : Γ ⊢[PRAAx] distanceBounded w v (num 17) (num 144) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
      ((congrMul (.eqRefl (num 16)) (Common.pw_two (num 3))).eqTrans (by ipra_ring)) (step two)
  have h576 : Γ ⊢[PRAAx] le one (num 576) := Common.one_le_succ (num 575)
  have bTail := distance_radius_mono z w (num 17) (num 16*num 3) (num 204) (num 576)
    (positive_product _ _ (Common.one_le_succ (num 15)) (Common.one_le_succ (num 2))) h576
    (le_of_eq_add (d := zero) (by ipra_ring)) eTail
  have b3 := distance_radius_mono w v (num 17) (num 144) (num 68) (num 576)
    (Common.one_le_succ (num 143)) h576 (le_of_eq_add (d := zero) (by ipra_ring)) e3
  have b2 := distance_radius_mono v u (num 17) (num 64) (num 153) (num 576)
    (Common.one_le_succ (num 63)) h576 (le_of_eq_add (d := zero) (by ipra_ring)) e2
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same z v u _ _ _ h576 (distance_triangle_same z w v _ _ _ h576 bTail b3) b2)

/-- A sufficiently late original raw name observation has the same
uniform estimate relative to its literal first term. -/
theorem named_against_first (s q ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (ha : Γ ⊢[PRAAx] le (two*b) a) (hs : Γ ⊢[PRAAx] le (num 26) s) :
    let t := stride*RawCharacterStridedName.stage s q R stride
    let p := RawCharacterPrecision.cutoffClock q t
    let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
    let K := RawCharacterWeightPrecision.weightClock q t
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data q ordinal a b tpos tneg den R stride))
      (primeSample q ordinal c K p one a b tpos tneg den) (num 425) (num 576) := by
  let stage := RawCharacterStridedName.stage s q R stride
  let t := stride*stage
  let p := RawCharacterPrecision.cutoffClock q t
  let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
  let K := RawCharacterWeightPrecision.weightClock q t
  let N := q*ComplexQuarticDyadicTail.dyadic t
  let L := monus N (num 3)
  let x := prefixData q ordinal c K p a b tpos tneg den
  have hs₁ : Γ ⊢[PRAAx] le s stage := le_add_right _ _
  have hs₂ : Γ ⊢[PRAAx] le stage t :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right stage h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂)
  have ht := le_trans hs (le_trans hs₁ hs₂)
  have htp : Γ ⊢[PRAAx] le t p := le_trans
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right t (Common.one_le_succ (num 2))))
    (le_add_left (num 3*t) q)
  have hpc : Γ ⊢[PRAAx] le (p+num 526) c :=
    add_le_add_right (num 526) (le_add_left p _)
  have hc : Γ ⊢[PRAAx] le (num 552) c :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right (num 526) (le_trans ht htp))) hpc
  have hp : Γ ⊢[PRAAx] le (num 7) p :=
    le_trans (le_of_eq_add (d := num 19) (by ipra_ring)) (le_trans ht htp)
  have h1 : Γ ⊢[PRAAx] le one t :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (le_add_right one (num 25))) ht
  have d3 : Γ ⊢[PRAAx] le (num 3) (ComplexQuarticDyadicTail.dyadic one) := by
    have e : Γ ⊢[PRAAx] ComplexQuarticDyadicTail.dyadic one ≐ num 4 :=
      (congrAp2 powF (Common.mul_one_right two) (.eqRefl two)).eqTrans
        ((Common.pw_two two).eqTrans (by ipra_ring))
    exact le_congr (.eqRefl _) e.eqSymm (le_succ_self (num 3))
  have hN : Γ ⊢[PRAAx] le (num 3) N :=
    le_trans (le_trans d3 (ComplexQuarticDyadicTail.dyadic_monotone h1))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ h.andE₁))
  have split : Γ ⊢[PRAAx] sum body N x ≐ sum body (num 3+L) x := by
    ipra_congr (sum body (var 0) (var 1) : PTm 2)
      with [eq_add_of_le hN,.eqRefl x] using [GaussianRationalFiniteSum.subst_sum]
  have hq := Common.pos_of_one_le h.andE₁
  have read := (RawCharacterStridedName.sample_at (Γ := Γ) s q ordinal a b tpos tneg den R stride).eqTrans split
  have first := GaussianRationalFiniteSum.sum_singleton body x
    (source_row q ordinal c K p a b tpos tneg den zero hq) (GaussianRationalHorner.qmul_canonical _ _)
  exact GaussianRationalDistanceOrder.distance_congr read.eqSymm first (.eqRefl _) (.eqRefl _)
    (strip_prefix_against_first q ordinal c K p L a b tpos tneg den hq h.andE₂.andE₁ hc hp
      h.andE₂.andE₂.andE₁ ha h.andE₂.andE₂.andE₂.andE₂.andE₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterRightStripTail
