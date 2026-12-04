import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhase
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-!
# Literal finite right-contour sums of the retained split

The upward right side uses the original Re = 2 mesh and its left endpoint
on each subinterval. The finite kernel samples use the two scheduled phase
observations and the exact Gaussian rational denominator. Finite Fubini
changes the weighted quotient fold into one weighted contribution per
returned root occurrence.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourRootSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GeneratedExponentTables (block count)
open GaussianRationalHorner (qadd qmul ofGaussian positive_product)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (naturalPoint natScale)
open GaussianTaylorSplitLogDerivative (logDerivative)
open GaussianRationalRootLogDerivative (rootSum rootBody term_at)
open GaussianRationalFubini (rowSumBody row row_sum_at row_entry column column_succ)
open GaussianRationalSumSegments (segment segment_lookup subst_segment)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open NonprincipalExponentTaylorSplit (status roots)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The segment count on the original ordinate mesh from −H to H. -/
def rowCount (S H : PTm n) : PTm n := two*(S*H)

private def pointNumerator (a S H j : PTm n) : PTm n :=
  ComplexLogarithmRemainder.code (ZT.ofNat (a*S)) (⟨j,S*H⟩ : ZT n)

private def meshPoint (a S H j : PTm n) : PTm n := ofGaussian (pointNumerator a S H j) S

/-- Physical query at the original Re = 2 mesh, represented at S. -/
def rightPoint (S H j : PTm n) : PTm n := meshPoint two S H j

/-- The actual upward differential for the left endpoint rule. -/
def contourStep (S : PTm n) : PTm n := ofGaussian (ComplexPhase.numerator one zero) S

def kernelDenominator (h S H j : PTm n) : PTm n :=
  let z := rightPoint S H j
  qmul (qmul (naturalPoint h) z) (qadd z (naturalPoint one))

/-- The sample for the report's original kernel before the contour step.
The phase arguments are swapped because the sample computes exp(−it log N). -/
def kernel (p y h S H j : PTm n) : PTm n :=
  let Y := y+h
  let power := fun N => natScale (pw N (num 3)) (ComplexPhase.sample p N (S*H) j S)
  qmul (qsub (power Y) (power y)) (reciprocal (kernelDenominator h S H j))

def rowWeight (p y h S H j : PTm n) : PTm n := qmul (contourStep S) (kernel p y h S H j)

ipra_subst rowCount
ipra_subst pointNumerator [ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]
ipra_subst meshPoint
ipra_subst rightPoint
ipra_subst contourStep [ComplexPhase.subst_numerator]
ipra_subst kernelDenominator [GaussianRationalNaturalScale.subst_naturalPoint]
ipra_subst kernel [ComplexPhase.subst_sample]
ipra_subst rowWeight


open GaussianRationalHorner (represents ofGaussian_represents qadd_represents ofGaussian_canonical
  qadd_canonical canonical_unique represents_congr)
open GaussianRationalLowerBounds (lower lower_from_representation)
open ComplexLogarithmRemainder (re im code scale oneCode eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add re_scale im_scale re_one im_one)

theorem physical_query (J S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qadd (centeredVertex J S H (two*S) j)
      (naturalPoint (QuarticTaylorCoefficientProgram.anchor J)) ≐ rightPoint S H j := by
  let z := centeredVertex J S H (two*S) j
  let a := QuarticTaylorCoefficientProgram.anchor J
  let A := scale a oneCode
  let V := RightGridVertexTranslation.vertexNumerator J S H (two*S) j
  have ha : Γ ⊢[PRAAx] represents (naturalPoint a) (scale S A) S :=
    GaussianRationalSyntheticDivision.rescale_to _ _ one S S
      (GaussianRationalNaturalScale.natural_point_represents a) (one_mul S)
  have hz : Γ ⊢[PRAAx] represents z V S :=
    RightGridVertexTranslation.centered_vertex_represents J S H (two*S) j hS
  have he : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.add V (scale S A)) (pointNumerator two S H j) := by
    apply equal_of_values
    · rw [re_add,re_scale,re_scale,re_one]
      dsimp only [V,a,pointNumerator,RightGridVertexTranslation.vertexNumerator]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat,Q.mk_mul,map_mul,Q.mk_zero,map_zero]
      ring
    · rw [im_add,im_scale,im_scale,im_one]
      simp only [V,pointNumerator,RightGridVertexTranslation.vertexNumerator,eval_im_code]
      ring
  have hrep : Γ ⊢[PRAAx] represents (qadd z (naturalPoint a)) (pointNumerator two S H j) S :=
    represents_congr (.eqRefl _) he (.eqRefl _) (qadd_represents _ _ _ _ _ hS hz ha)
  exact canonical_unique _ _ (pointNumerator two S H j) S (qadd_canonical _ _) (ofGaussian_canonical _ _ hS)
    hS hrep (ofGaussian_represents _ _ hS)


private theorem mesh_point_lower (a S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] lower (meshPoint a S H j) a one := by
  let A := pointNumerator a S H j
  let B := code (ZT.ofNat zero) (⟨j,S*H⟩ : ZT n)
  have hnorm : Γ ⊢[PRAAx] (a*S)*(a*S)+ComplexLogarithmRemainder.normSq B ≐
      ComplexLogarithmRemainder.normSq A := by
    have hA := ComplexLogarithmRemainder.normSq_eval (Γ := Γ) A
    have hB := ComplexLogarithmRemainder.normSq_eval (Γ := Γ) B
    apply deriveNat
    ipra_simps
    rw [hA,hB]
    simp only [A,B,pointNumerator,eval_re_code,eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  have cap : Γ ⊢[PRAAx] le ((a*S)*(a*S)) (ComplexLogarithmRemainder.normSq A) :=
    le_congr (.eqRefl _) hnorm (le_add_right _ _)
  exact lower_from_representation (meshPoint a S H j) A S a one hS (le_refl one)
    (ofGaussian_represents _ _ hS) (le_congr (by ipra_ring) (by ipra_ring) cap)

theorem mesh_point_succ (a S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qadd (meshPoint a S H j) (naturalPoint one) ≐ meshPoint (succ a) S H j := by
  have ha : Γ ⊢[PRAAx] represents (naturalPoint one) (scale S (scale one oneCode)) S :=
    GaussianRationalSyntheticDivision.rescale_to _ _ one S S
      (GaussianRationalNaturalScale.natural_point_represents one) (one_mul S)
  have hz : Γ ⊢[PRAAx] represents (meshPoint a S H j) (pointNumerator a S H j) S :=
    ofGaussian_represents _ _ hS
  have he : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.add (pointNumerator a S H j) (scale S (scale one oneCode)))
      (pointNumerator (succ a) S H j) := by
    apply equal_of_values
    · simp only [pointNumerator,re_add,re_scale,re_one,eval_re_code,ZT.toZ_ofNat]
      ipra_simps
      ring
    · simp only [pointNumerator,im_add,im_scale,im_one,eval_im_code]
      ipra_simps
      ring
  have hrep : Γ ⊢[PRAAx] represents (qadd (meshPoint a S H j) (naturalPoint one)) (pointNumerator (succ a) S H j) S :=
    represents_congr (.eqRefl _) he (.eqRefl _) (qadd_represents _ _ _ _ _ hS hz ha)
  exact canonical_unique _ _ (pointNumerator (succ a) S H j) S (qadd_canonical _ _)
    (ofGaussian_canonical _ _ hS) hS hrep (ofGaussian_represents _ _ hS)

/-- The literal denominator h*z*(z+1) has norm at least 6h on Re z = 2. -/
theorem kernel_denominator_lower (h S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] lower (kernelDenominator h S H j) (num 6*h) one := by
  have h₀ : Γ ⊢[PRAAx] lower (naturalPoint h) h one := by
    apply lower_from_representation _ _ _ _ _ (le_refl _) (le_refl _)
      (GaussianRationalNaturalScale.natural_point_represents h)
    have e : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (scale h oneCode) ≐ h*h := by
      apply deriveNat
      simp only [ComplexLogarithmRemainder.normSq_eval,re_scale,im_scale,re_one,im_one]
      ipra_simps
      ring
    have he : Γ ⊢[PRAAx] h*h ≐ one*one*ComplexLogarithmRemainder.normSq (scale h oneCode) :=
      e.eqSymm.eqTrans (by ipra_ring)
    exact le_congr (by ipra_ring) he (le_refl _)
  have h₁ := mesh_point_lower two S H j hS
  have h₂ := GaussianRationalLowerBounds.lower_congr (mesh_point_succ two S H j hS).eqSymm
    (.eqRefl (succ two)) (.eqRefl one) (mesh_point_lower (succ two) S H j hS)
  have hprod := GaussianRationalLowerBounds.product_lower _ _ _ _ _ _ (le_refl one) (le_refl one) h₀ h₁
  have hpair := GaussianRationalLowerBounds.lower_congr (.eqRefl _) (.eqRefl _) (one_mul one) hprod
  have hfull := GaussianRationalLowerBounds.product_lower _ _ _ _ _ _ (le_refl one) (le_refl one) hpair h₂
  exact GaussianRationalLowerBounds.lower_congr (.eqRefl (kernelDenominator h S H j))
    (by ipra_ring) (one_mul one) hfull

/-- The original rational smoothing denominator has its actual inverse
at every right-mesh row when the averaging width is positive. -/
theorem kernel_denominator_inverse (h S H j : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qmul (kernelDenominator h S H j) (reciprocal (kernelDenominator h S H j)) ≐
      GaussianRationalSyntheticDivision.qone :=
  GaussianRationalLowerBounds.reciprocal_identity_of_lower _ _ _
    (positive_product _ _ (Common.one_le_succ (num 5)) hh) (le_refl one) (kernel_denominator_lower h S H j hS)

private def queryData (J S H : PTm n) := pairT J (pairT S H)
private def queryBody : PTm 2 :=
  let S := fstT (sndT (var 1))
  centeredVertex (fstT (var 1)) S (sndT (sndT (var 1))) (two*S) (var 0)

private def weightData (p y h S H : PTm n) := pairT p (pairT (pairT y h) (pairT S H))
private def weightBody : PTm 2 :=
  let x := sndT (var 1)
  rowWeight (fstT (var 1)) (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x)) (var 0)

def queryRows (J S H : PTm n) : PTm n := sequence queryBody (rowCount S H) (queryData J S H)
def weightRows (p y h S H : PTm n) : PTm n := sequence weightBody (rowCount S H) (weightData p y h S H)

ipra_subst queryData
ipra_subst weightData
ipra_subst queryRows
ipra_subst weightRows

theorem query_length (J S H : PTm n) : Γ ⊢[PRAAx] length (queryRows J S H) ≐ rowCount S H :=
  sequence_length _ _ _

theorem weight_length (p y h S H : PTm n) : Γ ⊢[PRAAx]
    length (weightRows p y h S H) ≐ rowCount S H :=
  sequence_length _ _ _

theorem query_lookup (J S H j : PTm n) (hj : Γ ⊢[PRAAx] lt j (rowCount S H)) :
    Γ ⊢[PRAAx] entry (queryRows J S H) j ≐ centeredVertex J S H (two*S) j := by
  refine (sequence_decode queryBody hj).eqTrans ?_
  simp only [queryBody,inst2,centeredVertex,RationalIntegerNormalization.subst_normalize,ZT.subst,
    QuarticTaylorCoefficientProgram.subst_anchor,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul,two,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  have hs : Γ ⊢[PRAAx] fstT (sndT (queryData J S H)) ≐ S := (snd_pair _ _).fstE
  ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair J (pairT S H),hs,(snd_pair J (pairT S H)).sndE,congrMul (.eqRefl two) hs,.eqRefl j]
      using [centeredVertex,RationalIntegerNormalization.subst_normalize,ZT.subst,
        QuarticTaylorCoefficientProgram.subst_anchor,queryData]

theorem weight_lookup (p y h S H j : PTm n) (hj : Γ ⊢[PRAAx] lt j (rowCount S H)) :
    Γ ⊢[PRAAx] entry (weightRows p y h S H) j ≐ rowWeight p y h S H j := by
  refine (sequence_decode weightBody hj).eqTrans ?_
  simp only [weightBody,inst2,subst_rowWeight,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have hp := fst_pair (Γ := Γ) p (pairT (pairT y h) (pairT S H))
  have hx := snd_pair (Γ := Γ) p (pairT (pairT y h) (pairT S H))
  have h₁ := hx.fstE
  have h₂ := hx.sndE
  ipra_congr (rowWeight (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hp,h₁.fstE,h₁.sndE,h₂.fstE,h₂.sndE,.eqRefl j] using [weightData]

/-- Packed coefficient or root table together with its query and weight tables. -/
def foldData (P V W : PTm n) := pairT P (pairT V W)

def quotientBody : PTm 2 :=
  let VW := sndT (var 1)
  qmul (entry (sndT VW) (var 0))
    (logDerivative (fstT (var 1)) (entry (fstT VW) (var 0)))

/-- Each cell is one original mesh weight times one reciprocal at one
returned root occurrence. -/
def rootCell : PTm 3 :=
  let VW := sndT (var 2)
  qmul (entry (sndT VW) (var 0))
    (reciprocal (qsub (entry (fstT VW) (var 0)) (entry (fstT (var 2)) (var 1))))

ipra_subst foldData

def quotientFold (P V W M : PTm n) : PTm n := GaussianRationalFiniteSum.sum quotientBody M (foldData P V W)
def perRootFold (R V W M : PTm n) : PTm n :=
  GaussianRationalFubini.columnFirst rootCell M (length R) (foldData R V W)

def rootContribution (R V W M i : PTm n) : PTm n := column rootCell i M (foldData R V W)

theorem quotient_at (P V W j : PTm n) :
    Γ ⊢[PRAAx] inst2 quotientBody j (foldData P V W) ≐
      qmul (entry W j) (logDerivative P (entry V j)) := by
  simp only [quotientBody,inst2,GaussianTaylorSplitLogDerivative.logDerivative,GaussianRationalHorner.subst_qmul,
    GaussianRationalHornerDerivative.subst_evaluate,GaussianRationalHorner.subst_evaluate,
    GaussianRationalReciprocal.subst_reciprocal,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have hV := (snd_pair (Γ := Γ) P (pairT V W)).fstE
  have hW := (snd_pair (Γ := Γ) P (pairT V W)).sndE
  ipra_congr (qmul (entry (var 0) (var 3)) (logDerivative (var 1) (entry (var 2) (var 3))) : PTm 4)
    with [hW,fst_pair _ _,hV,.eqRefl j] using [GaussianTaylorSplitLogDerivative.logDerivative,foldData]

theorem cell_at (R V W j i : PTm n) :
    Γ ⊢[PRAAx] inst3 rootCell j i (foldData R V W) ≐
      qmul (entry W j) (reciprocal (qsub (entry V j) (entry R i))) := by
  simp only [inst3,rootCell,GaussianRationalHorner.subst_qmul,GaussianRationalMetric.subst_qsub,
    GaussianRationalReciprocal.subst_reciprocal,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have hp := fst_pair (Γ := Γ) R (pairT V W)
  have hx := snd_pair (Γ := Γ) R (pairT V W)
  have ev := LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr hx.fstE (.eqRefl j)
  have ew := LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr hx.sndE (.eqRefl j)
  have e : Γ ⊢[PRAAx] reciprocal (qsub (entry (fstT (sndT (foldData R V W))) j)
      (entry (fstT (foldData R V W)) i)) ≐ reciprocal (qsub (entry V j) (entry R i)) := by
    ipra_congr (reciprocal (qsub (var 0) (entry (var 1) (var 2))) : PTm 3)
      with [ev,hp,.eqRefl i] using [foldData]
  exact qmul_congr ew e

/-- The initial segment of one exact returned-root contribution advances
by its next original weight times the reciprocal at that mesh query. -/
theorem contribution_succ (R V W M i : PTm n) :
    Γ ⊢[PRAAx] rootContribution R V W (succ M) i ≐
      qadd (rootContribution R V W M i) (qmul (entry W M) (reciprocal (qsub (entry V M) (entry R i)))) :=
  (column_succ rootCell i M (foldData R V W)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) (cell_at R V W M i))

private theorem weighted_row (R V W j : PTm n) :
    Γ ⊢[PRAAx] row rootCell j (length R) (foldData R V W) ≐
      qmul (entry W j) (rootSum R (length R) (entry V j)) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded
    (GaussianRationalFubini.rowBody rootCell) (GaussianRationalFiniteSum.multiplyBody rootBody) (length R)
    (pairT j (foldData R V W)) (pairT (entry W j) (pairT R (entry V j))) (.allI (.impI ?_))).eqTrans
      (GaussianRationalFiniteSum.sum_multiply rootBody (entry W j) (length R) (pairT R (entry V j)))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let D := foldData (s R) (s V) (s W)
  let E := pairT (s R) (entry (s V) (s j))
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have hr := (row_entry (Γ := Δ) rootCell (s j) i D).eqTrans
    (cell_at (s R) (s V) (s W) (s j) i)
  have he := (GaussianRationalFiniteSum.multiply_body_at (Γ := Δ) rootBody (entry (s W) (s j)) i E).eqTrans
    (qmul_congr (.eqRefl _) (term_at (s R) (entry (s V) (s j)) i))
  simpa only [GaussianRationalFiniteSum.termsEqual,s,i,D,E,Δ,Syn.shift,subst_entry,subst_length,
    subst_foldData,subst_pairT] using hr.eqTrans he.eqSymm

def rowsAgree (P R V M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    logDerivative (Syn.shift P) (entry (Syn.shift V) (var 0)) ≐
      rootSum (Syn.shift R) (length (Syn.shift R)) (entry (Syn.shift V) (var 0)))

ipra_subst rowsAgree [GaussianTaylorSplitLogDerivative.logDerivative,Syn.subst_shift,Syn.shift_subst]

/-- Exact finite Fubini receiver for a weighted contour whose actual
individual quotient rows are equal to the actual reciprocal root sums. -/
theorem fold_eq_per_root (P R V W M : PTm n)
    (h : Γ ⊢[PRAAx] rowsAgree P R V M) :
    Γ ⊢[PRAAx] quotientFold P V W M ≐ perRootFold R V W M := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded quotientBody (rowSumBody rootCell) M
    (foldData P V W) (pairT (length R) (foldData R V W)) (.allI (.impI ?_))).eqTrans
      (GaussianRationalFubini.fubini rootCell M (length R) (foldData R V W))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (s M) :: Γ.map Fm.shift
  have hh : Δ ⊢[PRAAx] logDerivative (s P) (entry (s V) i) ≐
      rootSum (s R) (length (s R)) (entry (s V) i) := .impE h.allOpen.wk Prf.hyp0
  have e := (quotient_at (Γ := Δ) (s P) (s V) (s W) i).eqTrans (qmul_congr (.eqRefl _) hh)
  have r := (row_sum_at (Γ := Δ) rootCell i (length (s R)) (foldData (s R) (s V) (s W))).eqTrans
    (weighted_row (s R) (s V) (s W) i)
  simpa only [GaussianRationalFiniteSum.termsEqual,s,Δ,i,Syn.shift,subst_length,subst_foldData,subst_pairT]
    using e.eqTrans r.eqSymm

private theorem retained_rows (q ordinal J k S H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let V := queryRows J S H
    let P := buffer q ordinal J k
    Γ ⊢[PRAAx] rowsAgree P R V (rowCount S H) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let P := buffer q ordinal J k
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (rowCount (s S) (s H)) :: Γ.map Fm.shift
  have he := query_lookup (Γ := Δ) (s J) (s S) (s H) i Prf.hyp0
  have hqs := Order.shift_one_le hq
  have hSs := Order.shift_one_le hS
  have hos : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by
    simpa only [Δ,s,Syn.shift,Fm.shift,subst_lt,GeneratedExponentTables.subst_count] using ho.shift.wk
  have hJs : Δ ⊢[PRAAx] le (s H) (s J+num 8) := by
    simpa only [Δ,s,Syn.shift,Fm.shift,subst_le,PTm.subst_add,PTm.subst_num] using hJ.shift.wk
  have hks : Δ ⊢[PRAAx] le (num 550) (s k) := by
    simpa only [Δ,s,Syn.shift,Fm.shift,subst_le,PTm.subst_num] using hk.shift.wk
  let Ts := entry (block (s q)) (s ordinal)
  have hss : Δ ⊢[PRAAx] status (sndT Ts) (s q) (fstT Ts) (s J) (s k) ≐ one := by
    simpa only [Δ,Ts,T,s,Syn.shift,Fm.shift,Fm.subst_eq,NonprincipalExponentTaylorSplit.subst_status,
      GeneratedExponentTables.subst_block,subst_fstT,subst_sndT,subst_entry,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hs.shift.wk
  have hright : Δ ⊢[PRAAx] le (two*(s S)) (num 4*(s S)) :=
    le_of_eq_add (d := two*(s S)) (by ipra_ring)
  have h := GaussianTaylorSplitLogDerivative.retained_right_strip (Γ := Δ)
    (s q) (s ordinal) (s J) (s k) (s S) (s H) (two*(s S)) i
    hqs.wk hos hSs.wk (le_refl _) hright (le_of_lt Prf.hyp0) hJs hks hss
  have ep : Δ ⊢[PRAAx] logDerivative (buffer (s q) (s ordinal) (s J) (s k)) (entry (queryRows (s J) (s S) (s H)) i) ≐
      logDerivative (buffer (s q) (s ordinal) (s J) (s k)) (centeredVertex (s J) (s S) (s H) (two*(s S)) i) := by
    ipra_congr (logDerivative (var 0) (var 1) : PTm 2) with [.eqRefl _,he]
      using [GaussianTaylorSplitLogDerivative.logDerivative]
  let Rs := roots (sndT Ts) (s q) (fstT Ts) (s J) (s k)
  have er : Δ ⊢[PRAAx] rootSum Rs (length Rs) (centeredVertex (s J) (s S) (s H) (two*(s S)) i) ≐
      rootSum Rs (length Rs) (entry (queryRows (s J) (s S) (s H)) i) := by
    ipra_congr (rootSum (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl Rs,.eqRefl _,he.eqSymm]
  simpa only [Δ,s,i,P,Rs,R,T,Ts,Syn.shift,subst_rowCount,subst_queryRows,subst_length,
    NonprincipalExponentTaylorSplit.subst_roots,GeneratedExponentTables.subst_block,subst_entry,subst_fstT,
    subst_sndT,RetainedTaylorRightEdgeSplitMargin.buffer,GaussianTaylorSplitCore.subst_returnedPolynomial,
    NonprincipalExponentTaylorSplit.subst_source,QuadraticTaylorSplit.subst_horizon,QuadraticTaylorSplit.subst_splitStage,
    ConciseIPRA.PTm.subst_succ] using ep.eqTrans (h.eqTrans er)

/-- The literal weighted Re = 2 fold of the returned split equals the
root-first sum of the same finite contour weights and reciprocal rows. -/
theorem retained_right_contour (p y h q ordinal J k S H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let V := queryRows J S H
    let W := weightRows p y h S H
    Γ ⊢[PRAAx] quotientFold (buffer q ordinal J k) V W (rowCount S H) ≐
      perRootFold (roots (sndT T) q (fstT T) J k) V W (rowCount S H) :=
  fold_eq_per_root _ _ _ _ _ (retained_rows q ordinal J k S H hq ho hS hJ hk hs)

theorem fold_eq_per_root_window (P R V W B a M : PTm n)
    (hbox : Γ ⊢[PRAAx] le (a+M) B)
    (h : Γ ⊢[PRAAx] rowsAgree P R V B) :
    Γ ⊢[PRAAx] quotientFold P (segment V a M) (segment W a M) M ≐
      perRootFold R (segment V a M) (segment W a M) M := by
  refine fold_eq_per_root _ _ _ _ _ (.allI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (s M) :: Γ.map Fm.shift
  let j := s a+i
  have bound : Δ ⊢[PRAAx] le (s a+s M) (s B) := by
    simpa only [Δ,Fm.shift,Syn.shift,s,subst_le,PTm.subst_add] using hbox.shift.wk
  have hj : Δ ⊢[PRAAx] lt j (s B) :=
    le_trans (le_congr (add_succ (s a) i) (.eqRefl _)
      (add_le_add_left (s a) (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s M)))) bound
  have hshift : Γ.map Fm.shift ⊢[PRAAx] rowsAgree (s P) (s R) (s V) (s B) := by
    simpa only [s,Fm.shift,Syn.shift,subst_rowsAgree] using h.shift
  have rule : Δ ⊢[PRAAx] lt j (s B) ⟶
      logDerivative (s P) (entry (s V) j) ≐ rootSum (s R) (length (s R)) (entry (s V) j) := by
    simpa only [Δ,s,i,rowsAgree,Fm.subst_imp,Fm.subst_eq,subst_lt,GaussianRationalRootLogDerivative.subst_rootSum,
      GaussianTaylorSplitLogDerivative.logDerivative,GaussianRationalHorner.subst_qmul,subst_length,subst_entry,
      GaussianRationalHornerDerivative.subst_evaluate,GaussianRationalHorner.subst_evaluate,
      GaussianRationalReciprocal.subst_reciprocal,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      using (hshift.allE j).wk
  have e := segment_lookup (Γ := Δ) (s V) (s a) (s M) i Prf.hyp0
  have el : Δ ⊢[PRAAx] logDerivative (s P) (entry (segment (s V) (s a) (s M)) i) ≐
      logDerivative (s P) (entry (s V) j) := by
    ipra_congr (logDerivative (var 0) (var 1) : PTm 2) with [.eqRefl (s P),e]
      using [GaussianTaylorSplitLogDerivative.logDerivative,j]
  have er : Δ ⊢[PRAAx] rootSum (s R) (length (s R)) (entry (s V) j) ≐
      rootSum (s R) (length (s R)) (entry (segment (s V) (s a) (s M)) i) := by
    ipra_congr (rootSum (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl (s R),.eqRefl _,e.eqSymm]
      using [j]
  simpa only [Δ,s,i,Syn.shift,subst_segment] using el.eqTrans ((Prf.impE rule hj).eqTrans er)

/-- An arbitrary segment of the original right mesh has the same exact
root-first identity. In particular the segment can stop at a rational
height without altering the original ordinate step. -/
theorem retained_right_window (p y h q ordinal J k S H a M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hbox : Γ ⊢[PRAAx] le (a+M) (rowCount S H))
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let V := segment (queryRows J S H) a M
    let W := segment (weightRows p y h S H) a M
    Γ ⊢[PRAAx] quotientFold (buffer q ordinal J k) V W M ≐
      perRootFold (roots (sndT T) q (fstT T) J k) V W M :=
  fold_eq_per_root_window _ _ _ _ _ _ _ hbox (retained_rows q ordinal J k S H hq ho hS hJ hk hs)

/-- The window from −U/S to U/S fits within the original right mesh. -/
theorem right_height_window_fits (S H U : PTm n) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] le (monus (S*H) U+two*U) (rowCount S H) := by
  apply le_of_eq_add (d := monus (S*H) U)
  dsimp only [rowCount]
  ipra_lc 2*natEq (eq_add_of_le hU)

/-- Right side from −U/S to U/S in the original mesh for a rational
selected height. The ordinary right side is the case U = S*H. -/
theorem retained_right_height (p y h q ordinal J k S H U : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let a := monus (S*H) U
    let M := two*U
    let V := segment (queryRows J S H) a M
    let W := segment (weightRows p y h S H) a M
    Γ ⊢[PRAAx] quotientFold (buffer q ordinal J k) V W M ≐
      perRootFold (roots (sndT T) q (fstT T) J k) V W M :=
  retained_right_window p y h q ordinal J k S H (monus (S*H) U) (two*U) hq ho hS hJ hk
    (right_height_window_fits S H U hU) hs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourRootSum
