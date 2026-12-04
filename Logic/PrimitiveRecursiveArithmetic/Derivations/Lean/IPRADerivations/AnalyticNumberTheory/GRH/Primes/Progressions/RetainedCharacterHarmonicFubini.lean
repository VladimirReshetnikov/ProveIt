import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterHarmonicSum
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnReindex

/-! Interchange the original retained prime-power rows and augmented
character slots in the weighted comparator fold. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterHarmonicFubini

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count subst_count)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (rowFirst columnFirst rowSumBody rowBody columnBody row_sum_at row_entry column_entry fubini)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedCharacterColumnReindex (augmentedSample subst_augmentedSample data subst_data sampleBody sample_body_at augmented_sum)
open RetainedCharacterHarmonicSum (weightedEntry weightedData subst_weightedData weightedBody weighted_body_at weightedSum
  comparator_against_progression)
open RetainedComparatorHarmonicRetiming (sharedHarmonicPoint subst_sharedHarmonicPoint)
open PrimePowerCutoffTable (retainedCount cutoffTable)
open ComparatorHarmonicProgressions (harmonicWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A single literal matrix cell, with the compact prime-power row first
and the original augmented character ordinal second. -/
def cell (q p M L b z a : PTm n) : PTm n :=
  qmul (sharedHarmonicPoint b M L) (augmentedSample q p z a)

ipra_subst cell [subst_qmul,subst_sharedHarmonicPoint,subst_augmentedSample]

def matrixBody : PTm 3 :=
  let x := var 2
  let qp := fstT x
  let ML := fstT (sndT x)
  let r := entry (sndT (sndT x)) (var 0)
  cell (fstT qp) (sndT qp) (fstT ML) (sndT ML) (fstT r) (sndT r) (var 1)

theorem matrix_at (q p M L R i a : PTm n) :
    Γ ⊢[PRAAx] inst3 matrixBody i a (weightedData q p M L R) ≐
      cell q p M L (fstT (entry R i)) (sndT (entry R i)) a := by
  let x := weightedData q p M L R
  have qp : Γ ⊢[PRAAx] fstT x ≐ pairT q p := fst_pair _ _
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT (pairT M L) R := snd_pair _ _
  have ML := (congrFst tail).eqTrans (fst_pair (pairT M L) R)
  have r : Γ ⊢[PRAAx] entry (sndT (sndT x)) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2)
      with [(congrSnd tail).eqTrans (snd_pair (pairT M L) R),.eqRefl i] using [subst_entry]
  simp only [matrixBody,inst3,subst_cell,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_congr (cell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [(congrFst qp).eqTrans (fst_pair _ _),(congrSnd qp).eqTrans (snd_pair _ _),
      (congrFst ML).eqTrans (fst_pair _ _),(congrSnd ML).eqTrans (snd_pair _ _),congrFst r,congrSnd r,.eqRefl a]
    using [subst_cell]

private theorem row_total (q p M L R i : PTm n) :
    let x := weightedData q p M L R
    let b := fstT (entry R i)
    let z := sndT (entry R i)
    Γ ⊢[PRAAx] inst2 (rowSumBody matrixBody) i (pairT (succ (count q)) x) ≐ weightedEntry q p M L b z := by
  let x := weightedData q p M L R
  let b := fstT (entry R i)
  let z := sndT (entry R i)
  let N := succ (count q)
  let w := sharedHarmonicPoint b M L
  let d := data q p z zero
  have compare : Γ ⊢[PRAAx] sum (rowBody matrixBody) N (pairT i x) ≐ sum (multiplyBody sampleBody) N (pairT w d) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ (.allI (.impI ?_))
    let sh (v : PTm n) := Syn.shift v
    let q' := sh q
    let p' := sh p
    let M' := sh M
    let L' := sh L
    let R' := sh R
    let i' := sh i
    let b' := fstT (entry R' i')
    let z' := sndT (entry R' i')
    let w' := sharedHarmonicPoint b' M' L'
    let x' := weightedData q' p' M' L' R'
    let d' := data q' p' z' zero
    let a : PTm (n+1) := var 0
    let Δ := lt a (Syn.shift N) :: Γ.map Fm.shift
    have left := (row_entry (Γ := Δ) matrixBody i' a x').eqTrans (matrix_at q' p' M' L' R' i' a)
    have right := (multiply_body_at (Γ := Δ) sampleBody w' a d').eqTrans
      (qmul_congr (.eqRefl w') (sample_body_at q' p' z' zero a))
    have hx : Syn.shift x = x' := by simp only [x,x',q',p',M',L',R',sh,Syn.shift,subst_weightedData]
    have hw : Syn.shift w = w' := by
      simp only [w,w',b,b',M',L',R',i',sh,Syn.shift,subst_sharedHarmonicPoint,subst_entry,subst_fstT]
    have hd : Syn.shift d = d' := by
      simp only [d,d',q',p',z,z',R',i',sh,Syn.shift,subst_data,subst_entry,subst_sndT,PTm.subst_zero]
    rw [shift_pairT,shift_pairT,hx,hw,hd]
    exact left.eqTrans right.eqSymm
  exact (row_sum_at matrixBody i N x).eqTrans (compare.eqTrans
    ((sum_multiply sampleBody w N d).eqTrans (qmul_congr (.eqRefl w) (augmented_sum q p z zero))))

/-- The character-first fold of the actual weighted compact table. -/
def characterFirst (q p y M L : PTm n) : PTm n :=
  columnFirst matrixBody (retainedCount y) (succ (count q)) (weightedData q p M L (cutoffTable y))

/-- The character-first and prime-power-first cutoffs agree exactly. -/
theorem character_first_eq (q p y M L : PTm n) : Γ ⊢[PRAAx] characterFirst q p y M L ≐ weightedSum q p y M L := by
  let R := cutoffTable y
  let x := weightedData q p M L R
  let N := retainedCount y
  let C := succ (count q)
  have rows : Γ ⊢[PRAAx] rowFirst matrixBody N C x ≐ weightedSum q p y M L := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowSumBody matrixBody) weightedBody N (pairT C x) x (.allI (.impI ?_))
    let sh (v : PTm n) := Syn.shift v
    let q' := sh q
    let p' := sh p
    let M' := sh M
    let L' := sh L
    let R' := sh R
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have e := (row_total (Γ := Δ) q' p' M' L' R' i).eqTrans (weighted_body_at q' p' M' L' R' i).eqSymm
    rw [shift_pairT]
    simpa only [Δ,i,x,C,q',p',M',L',R',sh,Syn.shift,PTm.subst_succ,subst_count,subst_weightedData] using e
  exact (GaussianRationalFubini.fubini matrixBody N C x).eqSymm.eqTrans rows

/-- The sum of the literal weighted character cutoffs is within the
uniform dyadic reserve of the exact original progression numerator. -/
theorem character_first_against_progression (q p y X D s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le one y) (hyX : Γ ⊢[PRAAx] le y X) (hD : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] distanceBounded (characterFirst q p y M L)
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      (retainedCount y*L) (pw two s) :=
  distance_congr (character_first_eq q p y _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (comparator_against_progression q p y X D s hq hy hyX hD hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterHarmonicFubini
