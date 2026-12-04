import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleSubdivision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectanglePrimitiveError

/-! # A common finite primitive on any selected integer subrectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectanglePrimitiveSubdivision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalParameterTelescope (forward forward_at forward_sum)
open RetainedRectangleSubdivision (rectangle segment segmentBody segmentData subst_segmentData segment_at)
open RetainedRectangleAntiderivative (corner_cancel)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transpose (f : PR 3) : PR 3 := PTm.toPR (ap3 f (var 1) (var 0) (var 2) : PTm 3)

def advance (f : PR 3) : PR 3 :=
  PTm.toPR (qsub (ap3 f (succ (var 0)) (var 1) (var 2)) (ap3 f (var 0) (var 1) (var 2)) : PTm 3)

theorem transpose_at (f : PR 3) (a b u : PTm n) :
    Γ ⊢[PRAAx] ap3 (transpose f) a b u ≐ ap3 f b a u := by
  change Γ ⊢[PRAAx] LeanProofs.ConciseIPRA.PTm.app (transpose f) ![a,b,u] ≐ ap3 f b a u
  simpa only [transpose,subst_ap3,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
    toPR_eq (Γ := Γ) (ap3 f (var 1) (var 0) (var 2) : PTm 3) ![a,b,u]

theorem advance_at (f : PR 3) (a b u : PTm n) :
    Γ ⊢[PRAAx] ap3 (advance f) a b u ≐ qsub (ap3 f (succ a) b u) (ap3 f a b u) := by
  change Γ ⊢[PRAAx] LeanProofs.ConciseIPRA.PTm.app (advance f) ![a,b,u] ≐ qsub (ap3 f (succ a) b u) (ap3 f a b u)
  simpa only [advance,subst_ap3,GaussianRationalMetric.subst_qsub,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
    toPR_eq (Γ := Γ)
      (qsub (ap3 f (succ (var 0)) (var 1) (var 2)) (ap3 f (var 0) (var 1) (var 2)) : PTm 3) ![a,b,u]

theorem segment_advance (f : PR 3) (a b u M : PTm n) :
    Γ ⊢[PRAAx] segment (advance f) a b u M ≐ qsub (ap3 f (a+M) b u) (ap3 f a b u) := by
  let A := segmentData a b u
  have eq : Γ ⊢[PRAAx] segment (advance f) a b u M ≐ GaussianRationalFiniteSum.sum (forward (segmentBody f)) M A := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let s (t : PTm n) := Syn.shift t
    let j : PTm (n+1) := var 0
    let Δ := lt j (s M) :: Γ.map Fm.shift
    let a' := s a
    let b' := s b
    let u' := s u
    let A' := segmentData a' b' u'
    have e := (segment_at (Γ := Δ) (advance f) a' b' u' j).eqTrans (advance_at f (a'+j) b' u')
    have old := segment_at (Γ := Δ) f a' b' u' j
    have next := (segment_at (Γ := Δ) f a' b' u' (succ j)).eqTrans
      (congrAp3 f (add_succ a' j) (.eqRefl b') (.eqRefl u'))
    have both := e.eqTrans (qsub_congr next.eqSymm old.eqSymm)
    simpa only [s,j,Δ,a',b',u',A',A,Syn.shift,subst_segmentData,forward_at] using both
  exact eq.eqTrans ((forward_sum _ _ _).eqTrans
    (qsub_congr (segment_at f a b u M)
      ((segment_at f a b u zero).eqTrans (congrAp3 f (add_zero a) (.eqRefl b) (.eqRefl u)))))

/-- The common primitive telescopes on any integer rectangle with the
original four edge orientations, including the strips cut around a root. -/
theorem rectangle_advance_zero (f : PR 3) (x y u W H : PTm n) :
    Γ ⊢[PRAAx] rectangle (advance f) (advance (transpose f)) x y u W H ≐ qzero := by
  let a := ap3 f x y u
  let b := ap3 f (x+W) y u
  let c := ap3 f (x+W) (y+H) u
  let d := ap3 f x (y+H) u
  have bot := segment_advance (Γ := Γ) f x y u W
  have top := segment_advance (Γ := Γ) f x (y+H) u W
  have right := (segment_advance (Γ := Γ) (transpose f) y (x+W) u H).eqTrans
    (qsub_congr (transpose_at f (y+H) (x+W) u) (transpose_at f y (x+W) u))
  have left := (segment_advance (Γ := Γ) (transpose f) y x u H).eqTrans
    (qsub_congr (transpose_at f (y+H) x u) (transpose_at f y x u))
  exact (qsub_congr (qadd_congr (qsub_congr bot top) right) left).eqTrans (corner_cancel a b c d)

/-- Transfer four independent finite local allowances to an absolute
contour bound on any original-coordinate subrectangle. -/
theorem rectangle_error (f g F : PR 3) (x y u v w h Eb Et Er El D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] termsDistance (segmentBody f) (segmentBody (advance F)) w
      (segmentData x y u) (segmentData x y v) Eb D)
    (ht : Γ ⊢[PRAAx] termsDistance (segmentBody f) (segmentBody (advance F)) w
      (segmentData x (y+h) u) (segmentData x (y+h) v) Et D)
    (hr : Γ ⊢[PRAAx] termsDistance (segmentBody g) (segmentBody (advance (transpose F))) h
      (segmentData y (x+w) u) (segmentData y (x+w) v) Er D)
    (hl : Γ ⊢[PRAAx] termsDistance (segmentBody g) (segmentBody (advance (transpose F))) h
      (segmentData y x u) (segmentData y x v) El D) :
    Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u w h) qzero (w*(Eb+Et)+h*(Er+El)) D := by
  have b := sum_distance _ _ _ _ _ _ _ hD hb
  have t := sum_distance _ _ _ _ _ _ _ hD ht
  have r := sum_distance _ _ _ _ _ _ _ hD hr
  have l := sum_distance _ _ _ _ _ _ _ hD hl
  have bt := GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ hD b t
  have btr := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD bt r
  have sides := GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ hD btr l
  exact distance_congr (.eqRefl _) (rectangle_advance_zero F x y v w h) (by ipra_ring) (.eqRefl _) sides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectanglePrimitiveSubdivision
