import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleAntiderivative

/-! # Exact subdivision of the original left-endpoint contour orientation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectangleSubdivision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qzero_canonical)
open GaussianRationalFiniteSum (sum sum_index_congr add_shuffle)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianReciprocalHorner (qadd_zero_right qadd_commutative)
open GaussianNameArithmetic (sum_difference sum_difference_cancel_left sum_difference_cancel_right)
open RetainedRectangleAntiderivative (signed)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The line program's first input increases by one per cell.
Its second input is the fixed coordinate. -/
def segmentBody (f : PR 3) : PTm 2 :=
  let X := var 1
  ap3 f (fstT X+var 0) (fstT (sndT X)) (sndT (sndT X))

def segmentData (a b u : PTm n) : PTm n := pairT a (pairT b u)

def segment (f : PR 3) (a b u m : PTm n) : PTm n :=
  sum (segmentBody f) m (segmentData a b u)

ipra_subst segmentData
ipra_subst segment

theorem segment_at (f : PR 3) (a b u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (segmentBody f) i (segmentData a b u) ≐ ap3 f (a+i) b u := by
  simp only [inst2,segmentBody,subst_ap3,PTm.subst_add,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := fst_pair (Γ := Γ) a (pairT b u)
  have j := snd_pair (Γ := Γ) a (pairT b u)
  exact congrAp3 f (congrAdd h (.eqRefl i)) j.fstE j.sndE

theorem segment_congr (f : PR 3) {a a' b b' u u' m m' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (hu : Γ ⊢[PRAAx] u ≐ u') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] segment f a b u m ≐ segment f a' b' u' m' :=
  sum_index_congr _ hm (Common.congrPairT ha (Common.congrPairT hb hu))

private theorem segment_succ (f : PR 3) (a b u i : PTm n) :
    Γ ⊢[PRAAx] segment f a b u (succ i) ≐ qadd (segment f a b u i) (ap3 f (a+i) b u) :=
  (GaussianRationalFiniteSum.sum_succ (segmentBody f) i (segmentData a b u)).eqTrans
    (qadd_congr (.eqRefl _) (segment_at f a b u i))

private def splitLaw (f : PR 3) (a b u l r : PTm n) : Fm PTm n :=
  segment f a b u (l+r) ≐ qadd (segment f a b u l) (segment f (a+l) b u r)

ipra_subst splitLaw

private theorem split_zero (f : PR 3) (a b u l : PTm n) :
    Γ ⊢[PRAAx] splitLaw f a b u l zero := by
  have e := qadd_congr (Γ := Γ) (.eqRefl (segment f a b u l))
    (GaussianRationalFiniteSum.sum_zero (segmentBody f) (segmentData (a+l) b u))
  exact (segment_congr f (.eqRefl _) (.eqRefl _) (.eqRefl _) (add_zero l)).eqTrans
    ((e.eqTrans (qadd_zero_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _))).eqSymm)

private theorem split_succ (f : PR 3) (a b u l r : PTm n) (ih : Γ ⊢[PRAAx] splitLaw f a b u l r) :
    Γ ⊢[PRAAx] splitLaw f a b u l (succ r) := by
  let p := segment f a b u l
  let q := segment f (a+l) b u r
  let c := ap3 f (a+(l+r)) b u
  have e := (segment_congr (Γ := Γ) f (.eqRefl a) (.eqRefl b) (.eqRefl u) (add_succ l r)).eqTrans
    (segment_succ f a b u (l+r))
  have a' : Γ ⊢[PRAAx] c ≐ ap3 f ((a+l)+r) b u :=
    congrAp3 f (add_assoc a l r).eqSymm (.eqRefl b) (.eqRefl u)
  exact e.eqTrans ((qadd_congr ih (.eqRefl c)).eqTrans
    ((qadd_associative p q c).eqTrans
      (qadd_congr (.eqRefl p) ((qadd_congr (.eqRefl q) a').eqTrans (segment_succ f (a+l) b u r).eqSymm))))

/-- Splitting a segment preserves every original left-endpoint sample. -/
theorem segment_split (f : PR 3) (a b u l r : PTm n) :
    Γ ⊢[PRAAx] segment f a b u (l+r) ≐ qadd (segment f a b u l) (segment f (a+l) b u r) := by
  have all : Γ ⊢[PRAAx] .all (splitLaw f (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift l) (var 0)) := by
    ipra_qfind [subst_splitLaw]
    · exact split_zero f a b u l
    · exact split_succ f _ _ _ _ _ Prf.hyp0
  change Γ ⊢[PRAAx] splitLaw f a b u l r
  simpa only [subst_splitLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE r

/-- Bottom and top both sample to the right. Right and left both
sample upwards. The outer signs give counterclockwise orientation. -/
def rectangle (f g : PR 3) (x y u w h : PTm n) : PTm n :=
  signed (segment f x y u w) (segment f x (y+h) u w)
    (segment g y (x+w) u h) (segment g y x u h)

ipra_subst rectangle [signed]

theorem rectangle_congr (f g : PR 3) {x x' y y' u u' w w' h h' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (hu : Γ ⊢[PRAAx] u ≐ u') (hw : Γ ⊢[PRAAx] w ≐ w') (hh : Γ ⊢[PRAAx] h ≐ h') :
    Γ ⊢[PRAAx] rectangle f g x y u w h ≐ rectangle f g x' y' u' w' h' := by
  ipra_congr (rectangle f g (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hx,hy,hu,hw,hh]

private theorem signed_add (a b c d A B C D : PTm n) :
    Γ ⊢[PRAAx] qadd (signed a b c d) (signed A B C D) ≐
      signed (qadd a A) (qadd b B) (qadd c C) (qadd d D) := by
  let x := qadd (qsub a b) c
  let y := qadd (qsub A B) C
  have e := qsub_congr ((add_shuffle (Γ := Γ) (qsub a b) c (qsub A B) C).eqTrans
    (qadd_congr (sum_difference a b A B).eqSymm (.eqRefl _))) (.eqRefl (qadd d D))
  exact (sum_difference x d y D).eqSymm.eqTrans e

private theorem right_cut_cancel (b₀ t₀ b₁ t₁ l r m : PTm n) :
    Γ ⊢[PRAAx] qadd (signed b₀ t₀ m l) (signed b₁ t₁ r m) ≐
      signed (qadd b₀ b₁) (qadd t₀ t₁) r l := by
  let a := qsub (qadd b₀ b₁) (qadd t₀ t₁)
  have e : Γ ⊢[PRAAx] qadd a (qadd m r) ≐ qadd (qadd a r) m :=
    (qadd_congr (.eqRefl _) (qadd_commutative m r)).eqTrans (qadd_associative a r m).eqSymm
  exact (signed_add b₀ t₀ m l b₁ t₁ r m).eqTrans
    ((qsub_congr e (.eqRefl _)).eqTrans (sum_difference_cancel_right (qadd a r) l m))

private theorem upper_cut_cancel (b t m r₀ l₀ r₁ l₁ : PTm n) :
    Γ ⊢[PRAAx] qadd (signed b m r₀ l₀) (signed m t r₁ l₁) ≐
      signed b t (qadd r₀ r₁) (qadd l₀ l₁) := by
  have e := (qsub_congr (Γ := Γ) (.eqRefl (qadd b m)) (qadd_commutative m t)).eqTrans
    (sum_difference_cancel_right b t m)
  exact (signed_add b m r₀ l₀ m t r₁ l₁).eqTrans
    (qsub_congr (qadd_congr e (.eqRefl _)) (.eqRefl _))

/-- Exact cancellation of the interior vertical side, with no reversal
of the stored sample order. -/
theorem rectangle_split_width (f g : PR 3) (x y u l r h : PTm n) :
    Γ ⊢[PRAAx] rectangle f g x y u (l+r) h ≐
      qadd (rectangle f g x y u l h) (rectangle f g (x+l) y u r h) := by
  let b₀ := segment f x y u l
  let b₁ := segment f (x+l) y u r
  let t₀ := segment f x (y+h) u l
  let t₁ := segment f (x+l) (y+h) u r
  let L := segment g y x u h
  let M := segment g y (x+l) u h
  let R := segment g y ((x+l)+r) u h
  have b := segment_split (Γ := Γ) f x y u l r
  have t := segment_split (Γ := Γ) f x (y+h) u l r
  have r' := segment_congr (Γ := Γ) g (.eqRefl y) (add_assoc x l r).eqSymm (.eqRefl u) (.eqRefl h)
  exact (qsub_congr (qadd_congr (qsub_congr b t) r') (.eqRefl L)).eqTrans
    (right_cut_cancel b₀ t₀ b₁ t₁ L R M).eqSymm

/-- Exact cancellation of the interior horizontal side with the same
left endpoints and the corresponding outer signs. -/
theorem rectangle_split_height (f g : PR 3) (x y u w b t : PTm n) :
    Γ ⊢[PRAAx] rectangle f g x y u w (b+t) ≐
      qadd (rectangle f g x y u w b) (rectangle f g x (y+b) u w t) := by
  let B := segment f x y u w
  let M := segment f x (y+b) u w
  let T := segment f x ((y+b)+t) u w
  let r₀ := segment g y (x+w) u b
  let r₁ := segment g (y+b) (x+w) u t
  let l₀ := segment g y x u b
  let l₁ := segment g (y+b) x u t
  have t' := segment_congr (Γ := Γ) f (.eqRefl x) (add_assoc y b t).eqSymm (.eqRefl u) (.eqRefl w)
  have r := segment_split (Γ := Γ) g y (x+w) u b t
  have l := segment_split (Γ := Γ) g y x u b t
  exact (qsub_congr (qadd_congr (qsub_congr (.eqRefl B) t') r) l).eqTrans
    (upper_cut_cancel B T M r₀ l₀ r₁ l₁).eqSymm

/-- Trim a rectangle to its central subrectangle. The four other
rectangles meet the central one on identical mesh rows. -/
theorem rectangle_trim (f g : PR 3) (x y u l w r b h t : PTm n) :
    let W := l+(w+r)
    let H := b+(h+t)
    let X := x+l
    let Y := y+b
    Γ ⊢[PRAAx] rectangle f g x y u W H ≐
      qadd (rectangle f g x y u l H)
        (qadd
          (qadd (rectangle f g X y u w b)
            (qadd (rectangle f g X Y u w h) (rectangle f g X (Y+h) u w t)))
          (rectangle f g (X+w) y u r H)) := by
  let H := b+(h+t)
  let X := x+l
  let Y := y+b
  have trimX := (rectangle_split_width (Γ := Γ) f g x y u l (w+r) H).eqTrans
    (qadd_congr (.eqRefl _) (rectangle_split_width f g X y u w r H))
  have trimY := (rectangle_split_height (Γ := Γ) f g X y u w b (h+t)).eqTrans
    (qadd_congr (.eqRefl _) (rectangle_split_height f g X Y u w h t))
  exact trimX.eqTrans (qadd_congr (.eqRefl _) (qadd_congr trimY (.eqRefl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectangleSubdivision
