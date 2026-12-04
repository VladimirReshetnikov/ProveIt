import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorSquarePair
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorSquareEvenSum

/-! # The literal signed interior square equals a doubled weighted arctangent quadrature -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorSquareReduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qadd qmul qzero qmul_canonical)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qzero_add)
open GaussianRationalFiniteSum (sum sum_add addBody inst2_addBody sum_canonical multiplyBody multiply_body_at sum_multiply)
open GaussianReciprocalHorner (qadd_commutative qsub_add_cancel)
open GaussianNameArithmetic (sum_difference)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalL1 (rawDen subst_rawDen)
open RetainedRectangleAntiderivative (signed)
open RetainedRectangleSubdivision (segment rectangle segmentBody segmentData subst_segmentData segment_at)
open RetainedInteriorRootTrim (squareLower)
open RetainedInteriorRootSquare (strictInterior centerX centerY realPositive realNegative imagPositive imagNegative)
open RetainedInteriorWeightedPole (horizontalF verticalF data subst_data)
open RetainedInteriorSquareCells (horizontal_square_at vertical_square_at)
open RetainedInteriorSquarePair (cell bottom_cell top_cell right_cell left_cell row_difference)
open RetainedInteriorSquareEvenSum (absIncrementF abs_increment_at symmetricSum)
open GaussianArctangentCayleyStep (increment)
open GaussianArctangentCayleyValues (imaginaryCode)
open ComplexLogarithmRemainder (oneCode)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def leftBody (f : PTm 2) : PTm 2 := inst2 f (var 0) (fstT (var 1))
private def rightBody (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (var 1))

private theorem left_at (f : PTm 2) (j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (leftBody f) j (pairT x y) ≐ inst2 f j x := by
  have e : Syn.subst ![j,pairT x y] (Syn.subst ![var 0,fstT (var 1)] f) =
      inst2 f j (fstT (pairT x y)) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext k
    fin_cases k <;> simp
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT x y] (Syn.subst ![var 0,fstT (var 1)] f) ≐ inst2 f j x
  rw [e]
  exact congrInst2 f (.eqRefl _) (fst_pair x y)

private theorem right_at (f : PTm 2) (j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightBody f) j (pairT x y) ≐ inst2 f j y := by
  have e : Syn.subst ![j,pairT x y] (Syn.subst ![var 0,sndT (var 1)] f) =
      inst2 f j (sndT (pairT x y)) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext k
    fin_cases k <;> simp
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT x y] (Syn.subst ![var 0,sndT (var 1)] f) ≐ inst2 f j y
  rw [e]
  exact congrInst2 f (.eqRefl _) (snd_pair x y)

private theorem sum_left (f : PTm 2) (M x y : PTm n) :
    Γ ⊢[PRAAx] sum (leftBody f) M (pairT x y) ≐ sum f M x := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simpa only [Syn.shift,subst_pairT] using left_at f (var 0) (Syn.shift x) (Syn.shift y)

private theorem sum_right (f : PTm 2) (M x y : PTm n) :
    Γ ⊢[PRAAx] sum (rightBody f) M (pairT x y) ≐ sum f M y := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simpa only [Syn.shift,subst_pairT] using right_at f (var 0) (Syn.shift x) (Syn.shift y)

private def differenceRows (b t d : PTm 2) (M x y z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶ qsub (inst2 b (var 0) (Syn.shift x)) (inst2 t (var 0) (Syn.shift y)) ≐
    inst2 d (var 0) (Syn.shift z))

private theorem sum_row_differences (b t d : PTm 2) (M x y z : PTm n)
    (hh : Γ ⊢[PRAAx] differenceRows b t d M x y z)
    (hc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      GaussianRationalHorner.canonical (inst2 b (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] qsub (sum b M x) (sum t M y) ≐ sum d M z := by
  let a := GaussianRationalFiniteSum.addBody (rightBody t) (leftBody d)
  have e : Γ ⊢[PRAAx] sum b M x ≐ sum a M (pairT z y) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded b a M x (pairT z y) (.allI (.impI ?_))
    let j : PTm (n+1) := var 0
    let Δ := lt j (Syn.shift M) :: Γ.map Fm.shift
    have h : Δ ⊢[PRAAx] qsub (inst2 b j (Syn.shift x)) (inst2 t j (Syn.shift y)) ≐ inst2 d j (Syn.shift z) :=
      .impE hh.allOpen.wk Prf.hyp0
    have bh : Δ ⊢[PRAAx] GaussianRationalHorner.canonical (inst2 b j (Syn.shift x)) :=
      .impE hc.allOpen.wk Prf.hyp0
    have r := (add_sub_right (inst2 t j (Syn.shift y)) (inst2 b j (Syn.shift x)) bh).eqSymm.eqTrans
      (qadd_congr (.eqRefl _) h)
    have l := qadd_congr (right_at (Γ := Δ) t j (Syn.shift z) (Syn.shift y)).eqSymm
      (left_at d j (Syn.shift z) (Syn.shift y)).eqSymm
    simpa only [a,j,Δ,Syn.shift,subst_pairT,GaussianRationalFiniteSum.inst2_addBody] using r.eqTrans l
  have h := e.eqTrans ((GaussianRationalFiniteSum.sum_add _ _ _ _).eqTrans
    (qadd_congr (sum_right t M z y) (sum_left d M z y)))
  exact (qsub_congr (h.eqTrans (qadd_commutative _ _)) (.eqRefl _)).eqTrans
    (qsub_add_cancel _ _ (sum_canonical d M z))

private def incrementBody : PTm 2 := multiplyBody (segmentBody absIncrementF)
private def incrementData (K c : PTm n) : PTm n := pairT c (segmentData zero K zero)

ipra_subst incrementData
ipra_subst squareLower
ipra_subst centerX [realPositive,realNegative,ComplexLogarithmRemainder.re]
ipra_subst centerY [imagPositive,imagNegative,ComplexLogarithmRemainder.im]

private theorem increment_at (K j c : PTm n) :
    Γ ⊢[PRAAx] inst2 incrementBody j (incrementData K c) ≐ qmul c (increment K (ad j K)) := by
  exact (multiply_body_at _ _ _ _).eqTrans (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl c)
    ((segment_at absIncrementF zero K zero j).eqTrans
      ((congrAp3 absIncrementF (zero_add j) (.eqRefl _) (.eqRefl _)).eqTrans (abs_increment_at j K zero))))

def squareData (J S U r K c : PTm n) : PTm n :=
  data J (K*(S*rawDen r)) (K*(U*rawDen r)) r c

def centralSquare (J S U r K c : PTm n) : PTm n :=
  rectangle horizontalF verticalF (squareLower K (centerX J S r)) (squareLower K (centerY S U r))
    (squareData J S U r K c) (two*K) (two*K)

ipra_subst squareData

private theorem horizontal_pair (J S L U r K c j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    let X := squareLower K (centerX J S r)
    let Y := squareLower K (centerY S U r)
    let z := squareData J S U r K c
    Γ ⊢[PRAAx] qsub (inst2 (segmentBody horizontalF) j (segmentData X Y z))
      (inst2 (segmentBody horizontalF) j (segmentData X (Y+two*K) z)) ≐
      inst2 incrementBody j (incrementData K c) := by
  let X := squareLower K (centerX J S r)
  let Y := squareLower K (centerY S U r)
  let z := squareData J S U r K c
  have bot := (segment_at (Γ := Γ) horizontalF X Y z j).eqTrans
    ((congrAp3 horizontalF (.eqRefl _) (add_zero Y).eqSymm (.eqRefl _)).eqTrans
      ((horizontal_square_at J S L U r K j zero c hS hK hi (.orI₁ (.eqRefl _))).eqTrans (bottom_cell K j c hK)))
  have top := (segment_at (Γ := Γ) horizontalF X (Y+two*K) z j).eqTrans
    ((horizontal_square_at J S L U r K j (two*K) c hS hK hi (.orI₂ (.eqRefl _))).eqTrans (top_cell K j c hK))
  exact (qsub_congr bot top).eqTrans ((row_difference K j c hK).eqTrans (increment_at K j c).eqSymm)

private theorem vertical_pair (J S L U r K c j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    let X := squareLower K (centerX J S r)
    let Y := squareLower K (centerY S U r)
    let z := squareData J S U r K c
    Γ ⊢[PRAAx] qsub (inst2 (segmentBody verticalF) j (segmentData Y (X+two*K) z))
      (inst2 (segmentBody verticalF) j (segmentData Y X z)) ≐
      inst2 incrementBody j (incrementData K c) := by
  let X := squareLower K (centerX J S r)
  let Y := squareLower K (centerY S U r)
  let z := squareData J S U r K c
  have right := (segment_at (Γ := Γ) verticalF Y (X+two*K) z j).eqTrans
    ((vertical_square_at J S L U r K (two*K) j c hS hK hi (.orI₂ (.eqRefl _))).eqTrans (right_cell K j c hK))
  have left := (segment_at (Γ := Γ) verticalF Y X z j).eqTrans
    ((congrAp3 verticalF (.eqRefl _) (add_zero X).eqSymm (.eqRefl _)).eqTrans
      ((vertical_square_at J S L U r K zero j c hS hK hi (.orI₁ (.eqRefl _))).eqTrans (left_cell K j c hK)))
  exact (qsub_congr right left).eqTrans ((row_difference K j c hK).eqTrans (increment_at K j c).eqSymm)

ipra_subst strictInterior [realPositive,realNegative,imagPositive,imagNegative,
  ComplexLogarithmRemainder.re,ComplexLogarithmRemainder.im]

private theorem horizontal_canonical (J S U r K c j : PTm n) :
    let X := squareLower K (centerX J S r)
    let Y := squareLower K (centerY S U r)
    let z := squareData J S U r K c
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical (inst2 (segmentBody horizontalF) j (segmentData X Y z)) := by
  apply GaussianRationalHorner.canonical_congr
    ((segment_at horizontalF _ _ _ _).eqTrans (RetainedInteriorWeightedPole.horizontal_at _ _ _ _ _ _ _))
  exact qmul_canonical _ _

private theorem vertical_canonical (J S U r K c j : PTm n) :
    let X := squareLower K (centerX J S r)
    let Y := squareLower K (centerY S U r)
    let z := squareData J S U r K c
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical (inst2 (segmentBody verticalF) j (segmentData Y (X+two*K) z)) := by
  apply GaussianRationalHorner.canonical_congr
    ((segment_at verticalF _ _ _ _).eqTrans (RetainedInteriorWeightedPole.vertical_at _ _ _ _ _ _ _))
  exact qmul_canonical _ _

/-- The four literal signed square edges give two copies of the same
weighted, reflected arctangent quadrature. -/
theorem central_square_reduction (J S L U r K c : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    Γ ⊢[PRAAx] centralSquare J S U r K c ≐ qadd (qmul c (symmetricSum K)) (qmul c (symmetricSum K)) := by
  let X := squareLower K (centerX J S r)
  let Y := squareLower K (centerY S U r)
  let z := squareData J S U r K c
  let b₀ := segmentBody horizontalF
  let v₀ := segmentBody verticalF
  let N := two*K
  let wb := segmentData X Y z
  let wt := segmentData X (Y+N) z
  let wr := segmentData Y (X+N) z
  let wl := segmentData Y X z
  let h := incrementData K c
  have hr : Γ ⊢[PRAAx] differenceRows b₀ b₀ incrementBody N wb wt h := by
    refine .allI (.impI ?_)
    let s (t : PTm n) := Syn.shift t
    let Δ := lt (var 0) (s N) :: Γ.map Fm.shift
    have guard : Δ ⊢[PRAAx] strictInterior (s J) (s S) (s L) (s U) (s r) := by
      simpa only [s,Fm.shift,Syn.shift,subst_strictInterior] using hi.shift.wk
    simpa [X,Y,z,N,wb,wt,h,s,b₀,Syn.shift] using
      horizontal_pair (s J) (s S) (s L) (s U) (s r) (s K) (s c) (var 0)
        (Order.shift_one_le hS).wk (Order.shift_one_le hK).wk guard
  have vr : Γ ⊢[PRAAx] differenceRows v₀ v₀ incrementBody N wr wl h := by
    refine .allI (.impI ?_)
    let s (t : PTm n) := Syn.shift t
    let Δ := lt (var 0) (s N) :: Γ.map Fm.shift
    have guard : Δ ⊢[PRAAx] strictInterior (s J) (s S) (s L) (s U) (s r) := by
      simpa only [s,Fm.shift,Syn.shift,subst_strictInterior] using hi.shift.wk
    simpa [X,Y,z,N,wr,wl,h,s,v₀,Syn.shift] using
      vertical_pair (s J) (s S) (s L) (s U) (s r) (s K) (s c) (var 0)
        (Order.shift_one_le hS).wk (Order.shift_one_le hK).wk guard
  have hcanonical : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      GaussianRationalHorner.canonical (inst2 b₀ (var 0) (Syn.shift wb))) := by
    refine .allI (.impI ?_)
    simpa [X,Y,z,wb,b₀,Syn.shift] using horizontal_canonical (Syn.shift J) (Syn.shift S) (Syn.shift U)
      (Syn.shift r) (Syn.shift K) (Syn.shift c) (var 0)
  have vcanonical : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      GaussianRationalHorner.canonical (inst2 v₀ (var 0) (Syn.shift wr))) := by
    refine .allI (.impI ?_)
    simpa [X,Y,z,N,wr,v₀,Syn.shift] using vertical_canonical (Syn.shift J) (Syn.shift S) (Syn.shift U)
      (Syn.shift r) (Syn.shift K) (Syn.shift c) (var 0)
  let A := qsub (sum b₀ N wb) (sum b₀ N wt)
  let B := sum v₀ N wr
  let C := sum v₀ N wl
  have orient : Γ ⊢[PRAAx] qsub (qadd A B) C ≐ qadd A (qsub B C) :=
    (qsub_congr (.eqRefl _) (qzero_add C (sum_canonical _ _ _)).eqSymm).eqTrans
      ((sum_difference A qzero B C).eqTrans
        (qadd_congr (GaussianRationalReconstruction.qsub_zero_right A (qsub_canonical _ _)) (.eqRefl _)))
  have fold := sum_multiply (Γ := Γ) (segmentBody absIncrementF) c N (segmentData zero K zero)
  exact orient.eqTrans (qadd_congr
    ((sum_row_differences _ _ _ _ _ _ _ hr hcanonical).eqTrans fold)
    ((sum_row_differences _ _ _ _ _ _ _ vr vcanonical).eqTrans fold))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorSquareReduction
