import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourKernel

/-! # Literal finite horizontal contour folds for the returned split -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedHorizontalContourGeometry (centered subst_centered rowCount subst_rowCount)
open RetainedHorizontalContourKernel (rowWeight subst_rowWeight)
open RetainedRightContourRootSum (rowsAgree quotientFold perRootFold fold_eq_per_root)
open GaussianTaylorSplitLogDerivative (logDerivative returned_log_derivative)
open GaussianRationalReciprocal (normNumerator subst_normNumerator)
open GaussianRationalMetric (qsub)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalRootLogDerivative (rootSum)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open NonprincipalExponentTaylorSplit (roots status source)
open GeneratedExponentTables (block)
open QuadraticTaylorSplit (horizon splitStage)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def edgeData (S L tpos tneg : PTm n) : PTm n :=
  pairT S (pairT L (pairT tpos tneg))

private def queryData (J S L tpos tneg : PTm n) : PTm n :=
  pairT J (edgeData S L tpos tneg)

private def weightData (p y h S L tpos tneg : PTm n) : PTm n :=
  pairT (pairT p (pairT y h)) (edgeData S L tpos tneg)

private def queryBody : PTm 2 :=
  let D := sndT (var 1)
  let E := sndT (sndT D)
  centered (fstT (var 1)) (fstT (sndT D)+var 0) (fstT D) (fstT E) (sndT E)

private def weightBody : PTm 2 :=
  let A := fstT (var 1)
  let D := sndT (var 1)
  let E := sndT (sndT D)
  rowWeight (fstT A) (fstT (sndT A)) (sndT (sndT A)) (fstT (sndT D)+var 0)
    (fstT D) (fstT E) (sndT E)

/-- Actual queries at the left endpoints of the successive horizontal cells. -/
def queryRows (J S L tpos tneg : PTm n) : PTm n :=
  sequence queryBody (rowCount S L) (queryData J S L tpos tneg)

/-- Actual kernel samples at the same consecutive queries. -/
def weightRows (p y h S L tpos tneg : PTm n) : PTm n :=
  sequence weightBody (rowCount S L) (weightData p y h S L tpos tneg)

ipra_subst edgeData
ipra_subst queryData
ipra_subst weightData
ipra_subst queryRows
ipra_subst weightRows

theorem query_length (J S L tpos tneg : PTm n) :
    Γ ⊢[PRAAx] length (queryRows J S L tpos tneg) ≐ rowCount S L :=
  sequence_length _ _ _

theorem weight_length (p y h S L tpos tneg : PTm n) :
    Γ ⊢[PRAAx] length (weightRows p y h S L tpos tneg) ≐ rowCount S L :=
  sequence_length _ _ _

theorem query_lookup (J S L tpos tneg j : PTm n) (hj : Γ ⊢[PRAAx] lt j (rowCount S L)) :
    Γ ⊢[PRAAx] entry (queryRows J S L tpos tneg) j ≐ centered J (L+j) S tpos tneg := by
  refine (sequence_decode queryBody hj).eqTrans ?_
  simp only [queryBody,inst2,subst_centered,PTm.subst_add,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let D := edgeData S L tpos tneg
  have hd := snd_pair (Γ := Γ) J D
  have hl := hd.sndE
  have ht := hl.sndE
  ipra_congr (centered (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair J D,congrAdd hl.fstE (.eqRefl j),hd.fstE,ht.fstE,ht.sndE]
      using [D,edgeData,queryData]

theorem weight_lookup (p y h S L tpos tneg j : PTm n) (hj : Γ ⊢[PRAAx] lt j (rowCount S L)) :
    Γ ⊢[PRAAx] entry (weightRows p y h S L tpos tneg) j ≐ rowWeight p y h (L+j) S tpos tneg := by
  refine (sequence_decode weightBody hj).eqTrans ?_
  simp only [weightBody,inst2,subst_rowWeight,PTm.subst_add,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let A := pairT p (pairT y h)
  let D := edgeData S L tpos tneg
  have ha := fst_pair (Γ := Γ) A D
  have hx := ha.sndE
  have hd := snd_pair (Γ := Γ) A D
  have hl := hd.sndE
  have ht := hl.sndE
  ipra_congr (rowWeight (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [ha.fstE,hx.fstE,hx.sndE,congrAdd hl.fstE (.eqRefl j),hd.fstE,ht.fstE,ht.sndE]
      using [A,D,edgeData,weightData]

/-- The genuine quotient-denominator test for every row in a finite edge. -/
def denominatorGuard (P V N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    le one (normNumerator (evaluate (Syn.shift P) (entry (Syn.shift V) (var 0)))))

ipra_subst denominatorGuard [Syn.subst_shift,Syn.shift_subst]

private theorem rowsAgree_of_guard (C B τ V N : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status C B ≐ one)
    (hg : Γ ⊢[PRAAx] denominatorGuard (GaussianTaylorSplitCore.returnedPolynomial C B τ) V N) :
    Γ ⊢[PRAAx] rowsAgree (GaussianTaylorSplitCore.returnedPolynomial C B τ)
      (GaussianTaylorSplitCore.returnedRoots C B τ) V N := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (s N) :: Γ.map Fm.shift
  have p : Γ.map Fm.shift ⊢[PRAAx] denominatorGuard
      (GaussianTaylorSplitCore.returnedPolynomial (s C) (s B) (s τ)) (s V) (s N) := by
    simpa only [s,Syn.shift,Fm.shift,subst_denominatorGuard,GaussianTaylorSplitCore.subst_returnedPolynomial]
      using hg.shift
  have rule : Δ ⊢[PRAAx] lt j (s N) ⟶ le one
      (normNumerator (evaluate (GaussianTaylorSplitCore.returnedPolynomial (s C) (s B) (s τ))
        (entry (s V) j))) := by
    simpa only [Δ,s,j,denominatorGuard,Fm.subst_imp,subst_lt,subst_le,subst_normNumerator,subst_evaluate,
      subst_entry,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using (p.allE j).wk
  have hss : Δ ⊢[PRAAx] GaussianTaylorSplitCore.status (s C) (s B) ≐ one := by
    simpa only [Δ,s,Syn.shift,Fm.shift,Fm.subst_eq,GaussianTaylorSplitCore.subst_status,
      one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hs.shift.wk
  simpa only [s,j,Δ,Syn.shift,GaussianTaylorSplitCore.subst_returnedPolynomial,
    GaussianTaylorSplitCore.subst_returnedRoots]
      using returned_log_derivative (s C) (s B) (s τ) (entry (s V) j) hss (Prf.impE rule Prf.hyp0)

/-- The retained quotient fold is the root-first fold at any specified
query table whose polynomial denominators are all certified nonzero. -/
theorem retained_fold_eq_of_guard (q ordinal J k V W N : PTm n)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hguard : Γ ⊢[PRAAx] denominatorGuard (buffer q ordinal J k) V N) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] quotientFold (buffer q ordinal J k) V W N ≐ perRootFold R V W N := by
  let T := entry (block q) ordinal
  let C := source (sndT T) q (fstT T) J (succ k)
  let B := horizon q J (succ k)
  let τ := splitStage q J k
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status C B ≐ one :=
    (GaussianTaylorSplitCore.returned_status C B τ).eqSymm.eqTrans hs
  exact fold_eq_per_root _ _ _ _ _ (rowsAgree_of_guard C B τ _ _ htag hguard)

/-- The coded quotient fold agrees with the exact sum over all retained
root occurrences once its actual row denominators have been certified.
All rows use the original left-to-right cell order on either edge. -/
theorem horizontal_fold_eq (p y h q ordinal J k S L tpos tneg : PTm n)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hguard : Γ ⊢[PRAAx] denominatorGuard (buffer q ordinal J k)
      (queryRows J S L tpos tneg) (rowCount S L)) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let V := queryRows J S L tpos tneg
    let W := weightRows p y h S L tpos tneg
    Γ ⊢[PRAAx] quotientFold (buffer q ordinal J k) V W (rowCount S L) ≐
      perRootFold R V W (rowCount S L) :=
  retained_fold_eq_of_guard q ordinal J k _ _ _ hs hguard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourFold
