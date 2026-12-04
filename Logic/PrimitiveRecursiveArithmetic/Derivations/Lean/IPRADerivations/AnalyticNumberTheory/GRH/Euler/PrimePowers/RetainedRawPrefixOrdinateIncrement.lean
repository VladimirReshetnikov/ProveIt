import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedPhaseIncrementSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquarePrefixDistance

/-! Sum the phase increment on the actual finite raw Dirichlet prefix with a reciprocal-square error budget. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRawPrefixOrdinateIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimeFactor (primeSample)
open ChangedLevelPrimePrefix (prefixData source_row)
open ComplexQuarticVariation (weight weight_bound)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReciprocalSquarePrefixDistance (liveRows prefix_distance)
open GeneratedExponentTables (count)
open RawCharacterPrunedSampling (shortPrefix)
open RawCharacterRightStripTail (square_weight)
open RetainedPhaseIncrementSamples (errorDenominator errorNumerator linearSample literal_phase_increment
  subst_errorDenominator subst_errorNumerator)
open LocalEulerScheduledUnit (sample_unit_reserve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amplitude (q o c K a b N : PTm n) : PTm n :=
  qmul (sample q o c N) (weight K a b N)

ipra_subst amplitude

theorem amplitude_bound (q o c K a b N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (two*b) a) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (amplitude q o c K a b N) two (N*N) := by
  let W := N*N
  have hW := positive_product N N hN hN
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have read : Γ ⊢[PRAAx] pw N two ≐ W := Common.pw_two N
  have weightBound : Γ ⊢[PRAAx] bounded (weight K a b N) one W :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) hW
      (le_congr ((congrMul read (.eqRefl (rootWeight K a b N))).eqTrans (mul_comm _ _))
        (one_mul _).eqSymm (square_weight K a b N hb ha hN)) (weight_bound K a b N)
  have raw := bounded_product (sample q o c N) (weight K a b N) (num 65) (num 64) one W h64 hW
    (sample_unit_reserve q o c N hq ho hc) weightBound
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h64 hW) hW
    (le_of_eq_add (d := num 63*W) (by dsimp only [W]; ipra_ring)) raw

def linearRow (q o c K s a b tpos tneg D N : PTm n) : PTm n :=
  qmul (amplitude q o c K a b N) (linearSample s N tpos tneg D)

ipra_subst linearRow

/-- The same sampled real and character factors pay an inverse-square
share of the adjacent-ordinate phase error. -/
theorem row_increment (q o c K p s a b tpos tneg D N B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (primeSample q o c K p N a b (succ tpos) tneg D) (primeSample q o c K p N a b tpos tneg D))
      (linearRow q o c K s a b tpos tneg D N) (two*errorNumerator B D p s)
      (errorDenominator D p s*(N*N)) := by
  let A := amplitude q o c K a b N
  let u := ComplexPhase.sample p N (succ tpos) tneg D
  let v := ComplexPhase.sample p N tpos tneg D
  let t := linearSample s N tpos tneg D
  let C := errorNumerator B D p s
  let E := errorDenominator D p s
  let W := N*N
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hD hD) (unit_positive p)) (unit_positive s)
  have step : Γ ⊢[PRAAx] qsub (primeSample q o c K p N a b (succ tpos) tneg D) (primeSample q o c K p N a b tpos tneg D) ≐
      qmul A (qsub u v) :=
    (qsub_congr (qmul_associative (sample q o c N) (weight K a b N) u).eqSymm
      (qmul_associative (sample q o c N) (weight K a b N) v).eqSymm).eqTrans (multiplication_difference A u v)
  have error := bounded_product A (qsub (qsub u v) t) two W C E (positive_product _ _ hN hN) hE
    (amplitude_bound q o c K a b N hq ho hc hb ha hN) (literal_phase_increment N tpos tneg D B p s hN hD hB hBD)
  exact bound_congr ((qsub_congr step (.eqRefl _)).eqTrans (multiplication_difference A (qsub u v) t)).eqSymm
    (.eqRefl _) (mul_comm W E) error

def linearData (q o c K s a b tpos tneg D : PTm n) : PTm n :=
  pairT (pairT (pairT q o) (pairT c K)) (pairT (pairT s (pairT a b)) (pairT tpos (pairT tneg D)))

def linearBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  linearRow (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))
    (fstT (fstT y)) (fstT (sndT (fstT y))) (sndT (sndT (fstT y)))
    (fstT (sndT y)) (fstT (sndT (sndT y))) (sndT (sndT (sndT y))) (succ (var 0))

ipra_subst linearData

theorem linear_body_at (q o c K s a b tpos tneg D i : PTm n) :
    Γ ⊢[PRAAx] inst2 linearBody i (linearData q o c K s a b tpos tneg D) ≐
      linearRow q o c K s a b tpos tneg D (succ i) := by
  let X := pairT (pairT q o) (pairT c K)
  let Y := pairT (pairT s (pairT a b)) (pairT tpos (pairT tneg D))
  let L := linearData q o c K s a b tpos tneg D
  have xx : Γ ⊢[PRAAx] fstT L ≐ X := fst_pair X Y
  have yy : Γ ⊢[PRAAx] sndT L ≐ Y := snd_pair X Y
  have qo := (congrFst xx).eqTrans (fst_pair (pairT q o) (pairT c K))
  have ck := (congrSnd xx).eqTrans (snd_pair (pairT q o) (pairT c K))
  have sab := (congrFst yy).eqTrans (fst_pair (pairT s (pairT a b)) (pairT tpos (pairT tneg D)))
  have signs := (congrSnd yy).eqTrans (snd_pair (pairT s (pairT a b)) (pairT tpos (pairT tneg D)))
  have ab := (congrSnd sab).eqTrans (snd_pair s (pairT a b))
  have negden := (congrSnd signs).eqTrans (snd_pair tpos (pairT tneg D))
  change Γ ⊢[PRAAx] Syn.subst ![i,L] linearBody ≐ _
  simp only [linearBody,subst_linearRow,subst_fstT,subst_sndT,Syn.subst_var,PTm.subst_succ,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_congr (linearRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) : PTm 11) with
    [(congrFst qo).eqTrans (fst_pair q o),(congrSnd qo).eqTrans (snd_pair q o),
      (congrFst ck).eqTrans (fst_pair c K),(congrSnd ck).eqTrans (snd_pair c K),
      (congrFst sab).eqTrans (fst_pair s (pairT a b)),(congrFst ab).eqTrans (fst_pair a b),
      (congrSnd ab).eqTrans (snd_pair a b),(congrFst signs).eqTrans (fst_pair tpos (pairT tneg D)),
      (congrFst negden).eqTrans (fst_pair tneg D),(congrSnd negden).eqTrans (snd_pair tneg D),.eqRefl _]

/-- The literal finite prefix changes by the sampled derivative sum
with a leading error budget independent of the number of live rows. -/
theorem prefix_increment (q o c K p s a b tpos tneg D r B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (succ r) (unit B)) (hBD : Γ ⊢[PRAAx] le B D) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (shortPrefix (succ r) q o c K p a b (succ tpos) tneg D) (shortPrefix (succ r) q o c K p a b tpos tneg D))
      (sum linearBody (succ r) (linearData q o c K s a b tpos tneg D))
      (num 4*errorNumerator B D p s) (errorDenominator D p s) := by
  let x := prefixData q o c K p a b (succ tpos) tneg D
  let y := prefixData q o c K p a b tpos tneg D
  let z := linearData q o c K s a b tpos tneg D
  let C := errorNumerator B D p s
  let E := errorDenominator D p s
  let f := GaussianRationalQuadratureDifference.differenceBody body body
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hD hD) (unit_positive p)) (unit_positive s)
  have rows : Γ ⊢[PRAAx] liveRows f linearBody (succ r) (two*C) E (pairT x y) z := by
    refine .allI (.impI ?_)
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (succ (sh r)) :: Γ.map Fm.shift
    have hqs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
      simpa only [Δ,sh,Syn.shift,Fm.shift,Fm.subst_eq,PTm.subst_succ,PTm.subst_pred] using hq.shift.wk
    have hos : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := by
      simpa only [Δ,sh,Syn.shift,GeneratedExponentTables.subst_count] using (Order.shift_lt ho).wk
    have hcs : Δ ⊢[PRAAx] le (num 552) (sh c) := by
      simpa only [Δ,sh,Syn.shift,PTm.subst_num] using (Order.shift_le hc).wk
    have has : Δ ⊢[PRAAx] le (two*sh b) (sh a) := by
      simpa only [Δ,sh,Syn.shift,two,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul] using (Order.shift_le ha).wk
    have hBs : Δ ⊢[PRAAx] le (succ (sh r)) (unit (sh B)) := by
      simpa only [Δ,sh,Syn.shift,PTm.subst_succ,GaussianCoefficientNameBounds.subst_unit] using (Order.shift_le hB).wk
    have hi : Δ ⊢[PRAAx] lt i (succ (sh r)) := Prf.hyp0
    have hvalue := row_increment (sh q) (sh o) (sh c) (sh K) (sh p) (sh s) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh D) (succ i) (sh B) hqs hos hcs (Order.shift_one_le hb).wk has
      (Common.one_le_succ _) (Order.shift_one_le hD).wk (le_trans hi hBs) (Order.shift_le hBD).wk
    have next := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (succ (sh tpos)) (sh tneg) (sh D) i hqs
    have base := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh D) i hqs
    have left := (GaussianRationalQuadratureDifference.difference_body_at body body i _ _).eqTrans (qsub_congr next base)
    have right := linear_body_at (Γ := Δ) (sh q) (sh o) (sh c) (sh K) (sh s) (sh a) (sh b) (sh tpos) (sh tneg) (sh D) i
    simpa only [liveRows,sh,i,Δ,f,x,y,z,C,E,Syn.shift,subst_pairT,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,
      subst_linearData,ChangedLevelPrimePrefix.subst_prefixData,subst_errorNumerator,subst_errorDenominator] using
        distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) hvalue
  have result := prefix_distance f linearBody r (two*C) E (pairT x y) z hE rows
  exact distance_congr (GaussianRationalQuadratureDifference.finite_sum_difference body body (succ r) x y)
    (.eqRefl _) (by dsimp only [C]; ipra_ring) (.eqRefl _) result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRawPrefixOrdinateIncrement
