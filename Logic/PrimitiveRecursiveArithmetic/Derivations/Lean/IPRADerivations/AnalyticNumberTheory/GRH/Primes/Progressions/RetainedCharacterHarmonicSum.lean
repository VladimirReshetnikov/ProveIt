import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterHarmonicRows
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianCommonDenominatorSum

/-! The weighted original character column over the literal retained
prime-power cutoff compares to its exact progression numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterHarmonicSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count subst_count)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianCommonDenominatorSum (radiusBody radiusData subst_radiusData radius_body_at radius_sum)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open RetainedCharacterColumn (characterColumn columnData)
open RetainedCharacterColumnCancellation (columnPrecision subst_columnPrecision)
open RetainedCharacterProgressionColumn (residueBit progressionValue)
open RetainedCharacterHarmonicRows (cutoff_fields weighted_row_error weighted_reference)
open RetainedComparatorHarmonicRetiming (sharedHarmonicPoint subst_sharedHarmonicPoint comparator_harmonic_geometry)
open PrimePowerCutoffTable (retainedCount cutoffTable shift_retainedCount shift_cutoffTable)
open ComparatorHarmonicProgressions (harmonicBody harmonicWeight harmonic_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_characterColumn {k : ℕ} (σ : Fin n → PTm k) (q p z : PTm n) :
    Syn.subst σ (characterColumn q p z) = characterColumn (Syn.subst σ q) (Syn.subst σ p) (Syn.subst σ z) := by
  simp only [characterColumn,columnData,GaussianRationalHorner.subst_qadd,subst_naturalPoint,subst_eqb,
    subst_gcd',subst_sum,subst_count,subst_pairT,PTm.subst_succ,PTm.subst_zero]

/-- Original column at a prime-power integer times its shared harmonic base weight. -/
def weightedEntry (q p M L b z : PTm n) : PTm n :=
  qmul (sharedHarmonicPoint b M L) (characterColumn q p z)

ipra_subst weightedEntry [subst_qmul,subst_sharedHarmonicPoint,subst_characterColumn]

def weightedData (q p M L R : PTm n) : PTm n := pairT (pairT q p) (pairT (pairT M L) R)

ipra_subst weightedData [subst_pairT]

def weightedBody : PTm 2 :=
  let x := var 1
  let qp := fstT x
  let ML := fstT (sndT x)
  let a := entry (sndT (sndT x)) (var 0)
  weightedEntry (fstT qp) (sndT qp) (fstT ML) (sndT ML) (fstT a) (sndT a)

theorem weighted_body_at (q p M L R i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedBody i (weightedData q p M L R) ≐
      weightedEntry q p M L (fstT (entry R i)) (sndT (entry R i)) := by
  let x := weightedData q p M L R
  have qp : Γ ⊢[PRAAx] fstT x ≐ pairT q p := fst_pair _ _
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT (pairT M L) R := snd_pair _ _
  have ML := (congrFst tail).eqTrans (fst_pair (pairT M L) R)
  have row : Γ ⊢[PRAAx] entry (sndT (sndT x)) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2)
      with [(congrSnd tail).eqTrans (snd_pair (pairT M L) R),.eqRefl i] using [subst_entry]
  simp only [weightedBody,inst2,subst_weightedEntry,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (weightedEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst qp).eqTrans (fst_pair _ _),(congrSnd qp).eqTrans (snd_pair _ _),
      (congrFst ML).eqTrans (fst_pair _ _),(congrSnd ML).eqTrans (snd_pair _ _),congrFst row,congrSnd row]
    using [subst_weightedEntry]

/-- Sum over the actual compact prime-power table, at the supplied mesh
and factorial horizon. -/
def weightedSum (q p y M L : PTm n) : PTm n :=
  sum weightedBody (retainedCount y) (weightedData q p M L (cutoffTable y))

private theorem reference_body_at (q M L R i : PTm n) :
    let F := fact L
    let z := pairT (pairT M F) (pairT R q)
    Γ ⊢[PRAAx] inst2 (radiusBody harmonicBody) i (radiusData (succ (count q)) F z) ≐
      qmul (sharedHarmonicPoint (fstT (entry R i)) M L) (progressionValue q (sndT (entry R i))) := by
  let F := fact L
  let z := pairT (pairT M F) (pairT R q)
  let b := fstT (entry R i)
  let u := sndT (entry R i)
  let a := succ (count q)
  have h : Γ ⊢[PRAAx] inst2 harmonicBody i z ≐ harmonicLogNumerator M b F*residueBit u q :=
    harmonic_body_at i M F R q
  exact (radius_body_at harmonicBody a F z i).eqTrans
    ((radius_congr (congrMul (.eqRefl a) h) (.eqRefl F)).eqTrans (weighted_reference q u b M L).eqSymm)

/-- Finite weighted orthogonality against the exact compiled comparator
progression numerator. No uniform bounds on the individual character
sums are needed for this comparison. -/
theorem weighted_against_progression (q p y M L s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hM : Γ ⊢[PRAAx] le (M*y) L) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p) :
    Γ ⊢[PRAAx] distanceBounded (weightedSum q p y M L)
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      (retainedCount y*L) (pw two s) := by
  let F := fact L
  let N := retainedCount y
  let R := cutoffTable y
  let C := succ (count q)
  let x := weightedData q p M L R
  let z := pairT (pairT M F) (pairT R q)
  let w := radiusData C F z
  have out : Γ ⊢[PRAAx] distanceBounded (sum weightedBody N x) (sum (radiusBody harmonicBody) N w)
      (N*L) (pw two s) := by
    refine sum_distance weightedBody (radiusBody harmonicBody) N x w L (pw two s) (unit_positive s) (.allI (.impI ?_))
    let q' := Syn.shift q
    let p' := Syn.shift p
    let y' := Syn.shift y
    let M' := Syn.shift M
    let L' := Syn.shift L
    let R' := cutoffTable y'
    let s' := Syn.shift s
    let i : PTm (n+1) := var 0
    let Δ := lt i (retainedCount y') :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (retainedCount y') := Prf.hyp0
    have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
    have hML' : Δ ⊢[PRAAx] le (M'*y') L' := by
      simpa only [Δ,M',y',L',Syn.shift,PTm.subst_mul] using (Order.shift_le hM).wk (ψ := lt i (retainedCount y'))
    have hp' : Δ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q' s')) p' := by
      simpa only [Δ,p',q',s',Syn.shift,phasePrecisionFloor,subst_columnPrecision,PTm.subst_add,PTm.subst_num] using
        (Order.shift_le hp).wk (ψ := lt i (retainedCount y'))
    have fields := cutoff_fields y' i hi
    have hrow := le_trans (mul_le_mul_left M' fields.andE₁.andE₂) hML'
    have A := weighted_body_at (Γ := Δ) q' p' M' L' R' i
    have B := reference_body_at (Γ := Δ) q' M' L' R' i
    have e := weighted_row_error q' p' (fstT (entry R' i)) (sndT (entry R' i)) M' L' s' hq' fields.andE₂.andE₁ hrow hp'
    have e' := distance_congr A.eqSymm B.eqSymm (.eqRefl L') (.eqRefl (pw two s')) e
    have hN : Syn.shift N = retainedCount y' := shift_retainedCount y
    have hR : Syn.shift R = R' := shift_cutoffTable y
    have hx : Syn.shift x = weightedData q' p' M' L' R' := by
      rw [show Syn.shift x = weightedData q' p' M' L' (Syn.shift R) by
        simp only [x,q',p',M',L',Syn.shift,subst_weightedData],hR]
    rw [hN,hx]
    have hw : Syn.shift w = radiusData (succ (count q')) (fact L') (pairT (pairT M' (fact L')) (pairT R' q')) := by
      rw [show Syn.shift w = radiusData (Syn.shift C) (Syn.shift F) (Syn.shift z) by simp only [w,Syn.shift,subst_radiusData]]
      rw [show Syn.shift z = pairT (pairT (Syn.shift M) (Syn.shift F)) (pairT (Syn.shift R) (Syn.shift q)) by
        simp only [z,shift_pairT],hR]
      simp only [C,F,q',M',L',Syn.shift,PTm.subst_succ,PTm.subst_zero,subst_count,fact,subst_ap2]
    rw [hw]
    simpa only [Δ,i,s',L',Syn.shift,pw,subst_ap2,PTm.subst_succ,PTm.subst_zero] using e'
  exact distance_congr (.eqRefl _) (radius_sum harmonicBody C F z N (factorial_positive L)) (.eqRefl _) (.eqRefl _) out

/-- Weighted orthogonality on the same mesh and factorial used by the
original comparator bounds. -/
theorem comparator_against_progression (q p y X D s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le one y) (hyX : Γ ⊢[PRAAx] le y X) (hD : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] distanceBounded (weightedSum q p y M L)
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      (retainedCount y*L) (pw two s) :=
  weighted_against_progression q p y _ _ s hq (comparator_harmonic_geometry y X D hy hyX hD).andE₂ hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterHarmonicSum
