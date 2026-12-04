import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterHarmonicFubini
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerDenseReindex
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedComparatorHarmonicCutoff

/-! Each nonprincipal member of the character-first comparator fold
is the same dense harmonic cutoff used by the original Perron transfer. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterHarmonicCutoffReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)
open GeneratedExponentTables (count subst_count)
open GaussianRationalHorner (qmul qzero qmul_canonical)
open GaussianRationalReciprocal (qone)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (columnBody column_entry columnSumBody column_sum_at)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open RetainedCharacterColumnReindex (augmented_sample_retained)
open RetainedCharacterHarmonicSum (weightedData subst_weightedData)
open RetainedCharacterHarmonicFubini (cell subst_cell matrixBody matrix_at)
open RetainedPrimePowerDenseReindex (inputs subst_inputs denseBody dense_body_at compact_body_at dense_eq_compact)
open RetainedPrimePowerCoefficients (base indicator)
open RetainedPrimePowerEulerName (charClock clock)
open RetainedRightPerronSmoothedAverage (sampledAverage)
open RetainedComparatorHarmonicCutoff (harmonicBody harmonicData subst_harmonicData harmonic_body_at harmonicCoefficient
  harmonicCutoff rowErrorNumerator rowErrorDenominator sampled_average_against_harmonic)
open PrimePowerCutoffTable (cutoffTable retainedCount shift_cutoffTable shift_retainedCount)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def charData (q c M L a : PTm n) : PTm n := pairT (pairT q c) (pairT (pairT M L) a)

ipra_subst charData [subst_pairT]

private def charBody : PTm 3 :=
  let x := var 2
  let qc := fstT x
  let ML := fstT (sndT x)
  cell (fstT qc) (sndT qc) (fstT ML) (sndT ML) (var 0) (var 1) (sndT (sndT x))

private theorem char_at (q c M L a b k : PTm n) :
    Γ ⊢[PRAAx] inst3 charBody b k (charData q c M L a) ≐ cell q c M L b k a := by
  let x := charData q c M L a
  have qp : Γ ⊢[PRAAx] fstT x ≐ pairT q c := fst_pair _ _
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT (pairT M L) a := snd_pair _ _
  have ML := (congrFst tail).eqTrans (fst_pair (pairT M L) a)
  simp only [charBody,inst3,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  ipra_congr (cell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [(congrFst qp).eqTrans (fst_pair _ _),(congrSnd qp).eqTrans (snd_pair _ _),
      (congrFst ML).eqTrans (fst_pair _ _),(congrSnd ML).eqTrans (snd_pair _ _),.eqRefl b,.eqRefl k,
      (congrSnd tail).eqTrans (snd_pair _ _)] using [subst_cell]

private theorem indicator_congr {b c : PTm n} (h : Γ ⊢[PRAAx] b ≐ c) :
    Γ ⊢[PRAAx] naturalPoint b ≐ naturalPoint c := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [subst_naturalPoint]

private theorem dense_at (q o c X D y k : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] inst2 (denseBody charBody) k (inputs y (cutoffTable y) (charData q c M L o)) ≐
      harmonicCoefficient q o c X D k := by
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let z := charData q c M L o
  have raw := dense_body_at (Γ := Γ) charBody y (cutoffTable y) z k
  have bits : Γ ⊢[PRAAx] (indicator k ≐ zero) ⋎ (indicator k ≐ one) := by
    unfold indicator
    exact LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases _ _
  refine .orE bits ?_ ?_
  · have h : (indicator k ≐ zero) :: Γ ⊢[PRAAx] indicator k ≐ zero := Prf.hyp0
    have t : (indicator k ≐ zero) :: Γ ⊢[PRAAx] harmonicCoefficient q o c X D k ≐ qzero :=
      (qmul_congr (indicator_congr h) (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact (raw.wk.eqTrans (sel_zero h)).eqTrans t.eqSymm
  · let Δ := (indicator k ≐ one) :: Γ
    let W := RetainedComparatorHarmonicRetiming.sharedHarmonicPoint (base k) M L
    let T := ChangedLevelCharacterSamples.sample q o c k
    have h : Δ ⊢[PRAAx] indicator k ≐ one := Prf.hyp0
    have unmasked : Δ ⊢[PRAAx] cell q c M L (base k) k o ≐ qmul T W :=
      (qmul_congr (.eqRefl W) (augmented_sample_retained q c k o ho.wk)).eqTrans (qmul_commutative W T)
    have t : Δ ⊢[PRAAx] harmonicCoefficient q o c X D k ≐ qmul T W :=
      (qmul_congr (indicator_congr h) (.eqRefl _)).eqTrans ((qmul_commutative qone (qmul T W)).eqTrans
        (qmul_one_right (qmul T W) (qmul_canonical T W)))
    exact (raw.wk.eqTrans (sel_one h)).eqTrans ((char_at q c M L o (base k) k).eqTrans (unmasked.eqTrans t.eqSymm))

private theorem compact_at (q a c M L y i : PTm n) :
    let R := cutoffTable y
    Γ ⊢[PRAAx] inst2 (RetainedPrimePowerDenseReindex.compactBody charBody) i (inputs y R (charData q c M L a)) ≐
      inst2 (columnBody matrixBody) i (pairT a (weightedData q c M L R)) := by
  let R := cutoffTable y
  let r := entry R i
  let x := weightedData q c M L R
  exact (compact_body_at charBody y R (charData q c M L a) i).eqTrans
    ((char_at q c M L a (fstT r) (sndT r)).eqTrans
      ((column_entry matrixBody i a x).eqTrans (matrix_at q c M L R i a)).eqSymm)

/-- At a live retained ordinal the literal dense harmonic sum used by
Perron is exactly that character's compact column in the comparator fold. -/
theorem harmonic_cutoff_readback (q o c X D y : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    let R := cutoffTable y
    Γ ⊢[PRAAx] sum harmonicBody (succ y) (harmonicData q o c X D) ≐
      inst2 (columnSumBody matrixBody) o (pairT (retainedCount y) (weightedData q c M L R)) := by
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let R := cutoffTable y
  let x := inputs y R (charData q c M L o)
  let C := RetainedPrimePowerDenseReindex.compactBody charBody
  have dense : Γ ⊢[PRAAx] sum (denseBody charBody) (succ y) x ≐ sum harmonicBody (succ y) (harmonicData q o c X D) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (succ y) _ _ (.allI (.impI ?_))
    let sh (v : PTm n) := Syn.shift v
    let q' := sh q
    let o' := sh o
    let c' := sh c
    let X' := sh X
    let D' := sh D
    let y' := sh y
    let k : PTm (n+1) := var 0
    let Δ := lt k (Syn.shift (succ y)) :: Γ.map Fm.shift
    have ho' : Δ ⊢[PRAAx] lt o' (count q') := by
      simpa only [Δ,k,o',q',sh,Syn.shift,subst_count] using
        (LeanProofs.IPRA.Order.shift_lt ho).wk (ψ := lt k (Syn.shift (succ y)))
    have step := (dense_at q' o' c' X' D' y' k ho').eqTrans (harmonic_body_at q' o' c' X' D' k).eqSymm
    have hR : Syn.shift R = cutoffTable y' := shift_cutoffTable y
    have hM : Syn.shift M = harmonicDyadicMesh X' D' := by
      simp only [M,X',D',sh,harmonicDyadicMesh,Syn.shift,pw,blog,subst_ap1,subst_ap2,PTm.subst_num,
        PTm.subst_add,PTm.subst_mul,PTm.subst_succ]
    have hL : Syn.shift L = harmonicDyadicHorizon X' D' := by
      simp only [L,X',D',sh,harmonicDyadicHorizon,Syn.shift,PTm.subst_mul,harmonicDyadicMesh,pw,blog,
        subst_ap1,subst_ap2,PTm.subst_num,PTm.subst_add,PTm.subst_succ]
    have hx : Syn.shift x = inputs y' (cutoffTable y') (charData q' c' (harmonicDyadicMesh X' D') (harmonicDyadicHorizon X' D') o') := by
      rw [show Syn.shift x = inputs y' (Syn.shift R) (charData q' c' (Syn.shift M) (Syn.shift L) o') by
        simp only [x,y',q',c',o',sh,Syn.shift,subst_inputs,subst_charData],hR,hM,hL]
    rw [hx]
    simpa only [Δ,k,q',o',c',X',D',sh,Syn.shift,subst_harmonicData] using step
  have compact : Γ ⊢[PRAAx] sum C (retainedCount y) x ≐
      sum (columnBody matrixBody) (retainedCount y) (pairT o (weightedData q c M L R)) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (retainedCount y) _ _ (.allI (.impI ?_))
    rw [shift_pairT]
    let sh (v : PTm n) := Syn.shift v
    let q' := sh q
    let o' := sh o
    let c' := sh c
    let M' := sh M
    let L' := sh L
    let y' := sh y
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift (retainedCount y)) :: Γ.map Fm.shift
    have e := compact_at (Γ := Δ) q' o' c' M' L' y' i
    have hR : Syn.shift R = cutoffTable y' := shift_cutoffTable y
    have hx : Syn.shift x = inputs y' (cutoffTable y') (charData q' c' M' L' o') := by
      rw [show Syn.shift x = inputs y' (Syn.shift R) (charData q' c' M' L' o') by
        simp only [x,y',q',c',M',L',o',sh,Syn.shift,subst_inputs,subst_charData],hR]
    have hw : Syn.shift (weightedData q c M L R) = weightedData q' c' M' L' (cutoffTable y') := by
      rw [show Syn.shift (weightedData q c M L R) = weightedData q' c' M' L' (Syn.shift R) by
        simp only [q',c',M',L',sh,Syn.shift,subst_weightedData],hR]
    rw [hx,hw]
    exact e
  exact dense.eqSymm.eqTrans ((dense_eq_compact charBody y (charData q c M L o)).eqTrans
    (compact.eqTrans (column_sum_at matrixBody o (retainedCount y) (weightedData q c M L R)).eqSymm))

/-- The same equality at the unchanged character clock of the actual
right-edge harmonic cutoff. -/
theorem scheduled_harmonic_cutoff_readback (s y q o X D : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] harmonicCutoff s y q o X D ≐
      inst2 (columnSumBody matrixBody) o (pairT (retainedCount y) (weightedData q (charClock s) M L (cutoffTable y))) :=
  harmonic_cutoff_readback q o (charClock s) X D y ho

/-- The original sampled Perron average reaches the same character
entry used in the weighted progression theorem, with its existing
short-interval and factorial-mesh error. -/
theorem sampled_average_against_character_row (s y h q o X D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] le one h) (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D)
    (hy : Γ ⊢[PRAAx] le y X) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    let F := rowErrorDenominator (clock s) X D
    Γ ⊢[PRAAx] distanceBounded (sampledAverage s y h q o)
      (inst2 (columnSumBody matrixBody) o (pairT (retainedCount y)
        (weightedData q (charClock s) M L (cutoffTable y))))
      ((h*(num 65*binaryLength (y+h)))*F+(succ y*rowErrorNumerator (clock s) X D)*num 64) (num 64*F) :=
  distance_congr (.eqRefl _) (scheduled_harmonic_cutoff_readback s y q o X D ho) (.eqRefl _) (.eqRefl _)
    (sampled_average_against_harmonic s y h q o X D hq ho hh hX hD hy)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterHarmonicCutoffReadback
