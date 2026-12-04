import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightCrossingSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourGuardScaling
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedSignedRectangleClock
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedScheduledContourResidual

/-!
# Clearance at a computed selected rectangle

The sampled rectangle uses both signs of a single height in the interval from
`J` to `J+1`. A denominator larger than every raw root denominator makes both
chosen heights and the marked left abscissa apart from every listed root.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedHeightClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.CanonicalDecomposition (ad_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open ComplexLogarithmRemainder (im re)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive)
open GaussianRationalHorner (positive_product qzero)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedRightCrossingSeparation (root_denominator_le_common)
open RetainedHorizontalContourClearance (heightGuard rootGapNumerator rootGapDenominator)
open RetainedContourGuardScaling (height_guard_scale)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedSignedRectangleClock (selected_height_window)
open RetainedSignedRectangleClock (selected_left_at_least_quarter)
open RetainedScheduledContourResidual (precisionDenominator scheduled_residual_of_three_guards subst_commonDenominator)
open RetainedScheduledOccurrenceContour (kernelPrecision scaleFactor sampleClock)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedRootPhaseSchedule (clock)
open RetainedSignedGaussianResidual (value)
open RetainedVerticalContourClearance (realGuard realGapNumerator)
open RetainedInteriorRootSquare (realPositive realNegative)
open QuarticTaylorCoefficientProgram (anchor)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def heightDivisions (R : PTm n) : PTm n := succ (commonDenominator R)

def horizontalBudget (R : PTm n) : PTm n := heightDivisions R*commonDenominator R

private theorem remainder_nonzero (C a b d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hlt : Γ ⊢[PRAAx] lt d (succ C)) :
    Γ ⊢[PRAAx] neg (succ C*a+d ≐ succ C*b) := by
  refine .impI ?_
  let A := succ C*a+d ≐ succ C*b
  let x := succ C*a+d
  have e : A :: Γ ⊢[PRAAx] A := .hyp0
  have first := div_mod_unique (Γ := A :: Γ) (z := x) (q := a) (r := d) (K' := C)
    (.eqRefl _) hlt.wk
  have second := div_mod_unique (z := x) (q := b) (r := zero) (K' := C)
    (e.eqTrans (add_zero _).eqSymm) (zero_lt_succ C)
  exact succ_ne_zero ((Common.pos_of_one_le hd).wk.eqSymm.eqTrans (first.andE₂.eqSymm.eqTrans second.andE₂))

private theorem gap_positive {x y : PTm n} (hne : Γ ⊢[PRAAx] neg (x ≐ y)) :
    Γ ⊢[PRAAx] le one (ad x y) := by
  refine .orE (zero_or_succ (ad x y)) ?_ (Order.zero_lt_of_eq_succ .hyp0)
  exact .botE _ (.impE hne.wk (ad_zero (.hyp0 : (ad x y ≐ zero) :: Γ ⊢[PRAAx] ad x y ≐ zero)))

private theorem paired_gap_positive (J C r : PTm n)
    (hd : Γ ⊢[PRAAx] lt (rawDen r) (succ C)) :
    let M := succ C
    let b := J*M+one
    Γ ⊢[PRAAx] le one (rootGapNumerator M zero b r) ⋏ le one (rootGapNumerator M b zero r) := by
  intro M b
  let d := rawDen r
  let v := im (rawGaussian r)
  have gap (p q : PTm n) :
      Γ ⊢[PRAAx] neg (d*b+M*p ≐ d*zero+M*q) := by
    refine .impI ?_
    have eq : (d*b+M*p ≐ d*zero+M*q) :: Γ ⊢[PRAAx] d*b+M*p ≐ d*zero+M*q := .hyp0
    have rearrange : _ ⊢[PRAAx] M*(d*J+p)+d ≐ M*q :=
      (by dsimp only [b]; ipra_ring : _ ⊢[PRAAx] M*(d*J+p)+d ≐ d*b+M*p).eqTrans
        (eq.eqTrans (by ipra_ring))
    exact .impE (remainder_nonzero C (d*J+p) q d (raw_den_positive r) hd).wk rearrange
  exact .andI (gap_positive (.impI (.impE (gap v.pos v.neg).wk (Prf.hyp0).eqSymm)))
    (gap_positive (gap v.neg v.pos))

private theorem height_base_guards (R J E : PTm n) (hE : Γ ⊢[PRAAx] le (horizontalBudget R) E) :
    let M := heightDivisions R
    let b := J*M+one
    Γ ⊢[PRAAx] heightGuard R M zero b one E ⋏ heightGuard R M b zero one E := by
  intro M b
  refine .andI (.allI (.impI ?_)) (.allI (.impI ?_))
  all_goals
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (length (s R)) :: Γ.map Fm.shift
    let r := entry (s R) i
    let c := commonDenominator (s R)
    let m := succ c
    let u := s J*m+one
    have budget : Δ ⊢[PRAAx] le (m*c) (s E) := by
      simpa [Δ,s,m,c,heightDivisions,horizontalBudget,Fm.shift,Syn.shift] using hE.shift.wk
    have den : Δ ⊢[PRAAx] le (rawDen r) c := root_denominator_le_common (s R) i .hyp0
    have dist := paired_gap_positive (s J) c r (Common.succ_le_succ den)
    have paid (a b : PTm (n+1)) (h : Δ ⊢[PRAAx] le one (rootGapNumerator m a b r)) :
        Δ ⊢[PRAAx] le (one*rootGapDenominator m r) (s E*rootGapNumerator m a b r) :=
      le_congr (by dsimp only [rootGapDenominator]; ipra_ring) (.eqRefl _)
        (le_mul_mono (le_trans (mul_le_mul_left m den) budget) h)
    first
    | simpa [Δ,i,s,r,c,m,u,M,b,heightDivisions,horizontalBudget,Syn.shift,one] using paid zero u dist.andE₁
    | simpa [Δ,i,s,r,c,m,u,M,b,heightDivisions,horizontalBudget,Syn.shift,one] using paid u zero dist.andE₂

theorem height_guard_congr (R S a b a' b' E : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (h : Γ ⊢[PRAAx] heightGuard R S a b one E) :
    Γ ⊢[PRAAx] heightGuard R S a' b' one E := by
  let P : Fm PTm 6 := heightGuard (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
  simpa [P] using (Prf.eqSubst P ![R,S,a,b,one,E] ![R,S,a',b',one,E]
    (fun i => by fin_cases i <;> first | exact ha | exact hb | exact .eqRefl _)
    (by simpa [P] using h))

/-- The exact original sampled height at `b = 1` with the constructed
height mesh has both horizontal clearances. The left-selection mesh is
arbitrary and is used verbatim in the two signed contour arrays. -/
theorem selected_horizontal_guards (R J N E : PTm n) (hE : Γ ⊢[PRAAx] le (horizontalBudget R) E) :
    let M := heightDivisions R
    let S := meshDenominator N M
    let U := heightNumerator J N M one
    Γ ⊢[PRAAx] heightGuard R S zero U one E ⋏ heightGuard R S U zero one E := by
  intro M S U
  let F := num 8*N
  let b := J*M+one
  have base := height_base_guards R J E hE
  have edge : Γ ⊢[PRAAx] F*b ≐ U := by
    dsimp only [F,b,U,heightNumerator]
    ipra_ring
  exact .andI
    (height_guard_congr R S (F*zero) (F*b) zero U E (mul_zero F) edge
      (height_guard_scale F R M zero b one E base.andE₁))
    (height_guard_congr R S (F*b) (F*zero) U zero E edge (mul_zero F)
      (height_guard_scale F R M b zero one E base.andE₂))

/-- The chosen rational height is in the original signed right-hand window. -/
theorem selected_horizontal_geometry (R J N H : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J) (hN : Γ ⊢[PRAAx] le one N) (hWin : Γ ⊢[PRAAx] le (succ J) H) :
    let M := heightDivisions R
    let S := meshDenominator N M
    let U := heightNumerator J N M one
    Γ ⊢[PRAAx] le one (horizontalBudget R) ⋏ (le one U ⋏ le U (S*H)) := by
  intro M S U
  have hM : Γ ⊢[PRAAx] le one M := Common.one_le_succ _
  exact .andI (positive_product _ _ hM (common_denominator_positive R))
    (selected_height_window J H N M one hJ hN hM hM hWin)

/-- At the produced symmetric height, the literal original contour scheduler
needs only the selected left-edge clearance. -/
theorem scheduled_residual_with_selected_height (y h q ordinal J k H N a E D z : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N) (hD : Γ ⊢[PRAAx] le one D)
    (hs : let O := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT O) q (fstT O) J k ≐ one) :
    let O := entry (block q) ordinal
    let R := roots (sndT O) q (fstT O) J k
    let M := heightDivisions R
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M one
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    (Γ ⊢[PRAAx] le (horizontalBudget R) E) →
    (Γ ⊢[PRAAx] realGuard R J L S one E) →
    (Γ ⊢[PRAAx] distanceBounded (value (clock C V+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D) := by
  intro O R M S L U B C V W p A K hE hl
  have hM : Γ ⊢[PRAAx] le one M := Common.one_le_succ _
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hM
  have hL : Γ ⊢[PRAAx] le L (two*S) := by
    have first := mul_le_mul_right M (add_le_add_left (two*N) ha)
    have next : Γ ⊢[PRAAx] le ((two*N+N)*M) (two*S) := by
      apply le_of_eq_add (d := num 13*N*M)
      dsimp only [S,meshDenominator]
      ipra_ring
    exact le_trans first next
  have hlo := selected_left_at_least_quarter (Γ := Γ) N M a
  have geometry := selected_horizontal_geometry R J N H hJ hN hWin
  have clear := selected_horizontal_guards R J N E hE
  exact scheduled_residual_of_three_guards y h q ordinal J k H S L U E D z hy hh hq ho hH hk
    hS hL hlo geometry.andE₂.andE₂ (le_trans geometry.andE₁ hE) hD hs clear.andE₁ clear.andE₂ hl

/-- The same common denominator permits one budget for both signed heights
and the left edge with numerator `(2*N+1)*M`. -/
def rectangleBudget (R : PTm n) : PTm n := num 8*horizontalBudget R

private theorem left_gap_lower (J C M r : PTm n)
    (hlt : Γ ⊢[PRAAx] lt (rawDen r) (succ C)) :
    let N := succ C
    let S := meshDenominator N M
    let L := leftNumerator N M one
    Γ ⊢[PRAAx] le M (realGapNumerator J L S r) := by
  intro N S L
  let d := rawDen r
  let w := re (rawGaussian r)
  let a := two*d+num 8*w.neg
  let b := num 8*realPositive J r
  have hgap := gap_positive (remainder_nonzero C a b d (raw_den_positive r) hlt)
  have eq : Γ ⊢[PRAAx] realGapNumerator J L S r ≐ ad (M*(N*a+d)) (M*(N*b)) := by
    change Γ ⊢[PRAAx] ad (d*L+S*w.neg) (d*(S*anchor J)+S*w.pos) ≐ ad (M*(N*a+d)) (M*(N*b))
    ipra_congr (ad (var 0) (var 1) : PTm 2) with
      [by dsimp only [L,S,leftNumerator,meshDenominator,a]; ipra_ring,
        by dsimp only [S,meshDenominator,b,realPositive,realNegative,w,d]; ipra_ring] using [ad]
  exact le_congr (Common.mul_one_right M) (eq.eqTrans (ad_mul M _ _)).eqSymm (mul_le_mul_left M hgap)

/-- The actual left guard is produced for `N = M` and `a = 1`, using the
left abscissa `1/4 + 1/(8*N)` in the report's selection interval. -/
theorem selected_left_guard (R J : PTm n) :
    let N := heightDivisions R
    let S := meshDenominator N N
    let L := leftNumerator N N one
    Γ ⊢[PRAAx] realGuard R J L S one (rectangleBudget R) := by
  intro N S L
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  let r := entry (s R) i
  let c := commonDenominator (s R)
  let m := succ c
  let τ := meshDenominator m m
  let x := leftNumerator m m one
  have den : Δ ⊢[PRAAx] le (rawDen r) c := root_denominator_le_common (s R) i .hyp0
  have gap := left_gap_lower (s J) c m r (Common.succ_le_succ den)
  have paid : Δ ⊢[PRAAx] le (one*rootGapDenominator τ r)
      ((num 8*(m*c))*realGapNumerator (s J) x τ r) :=
    le_congr (by dsimp only [τ,meshDenominator,rootGapDenominator]; ipra_ring) (by ipra_ring)
      (le_mul_mono (mul_le_mul_left (num 8*m) den) gap)
  simpa [Δ,s,i,r,N,S,L,c,m,τ,x,rectangleBudget,horizontalBudget,heightDivisions,meshDenominator,leftNumerator,
    Syn.shift,one,two,PTm.subst_num] using paid

/-- An original sampled rectangle with computed marks and meshes needs no
independently supplied edge clearance. The split and the original analytic
window hypotheses remain the inputs to the scheduler. -/
theorem scheduled_residual_at_computed_rectangle (y h q ordinal J k H D z : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hD : Γ ⊢[PRAAx] le one D)
    (hs : let O := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT O) q (fstT O) J k ≐ one) :
    let O := entry (block q) ordinal
    let R := roots (sndT O) q (fstT O) J k
    let N := heightDivisions R
    let S := meshDenominator N N
    let L := leftNumerator N N one
    let U := heightNumerator J N N one
    let E := rectangleBudget R
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    Γ ⊢[PRAAx] distanceBounded (value (clock C V+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D := by
  intro O R N S L U E B C V W p A K
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ _
  have pay : Γ ⊢[PRAAx] le (horizontalBudget R) E := by
    apply le_of_eq_add (d := num 7*horizontalBudget R)
    dsimp only [E,rectangleBudget]
    ipra_ring
  exact scheduled_residual_with_selected_height y h q ordinal J k H N one E D z hy hh hq ho hJ hWin hH hk
    hN hN hD hs pay (selected_left_guard R J)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedHeightClearance
