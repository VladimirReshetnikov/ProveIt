import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPoleStripGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRotatedPoleTolerance

/-! # A nearest-corner receiver for the actual weighted pole -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPoleBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalL1 (rawDen subst_rawDen raw_den_positive)
open RetainedPoleMeshTranslation (Rotation rotatedX rotatedY rotatedReal rotatedImag imagPart)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedPoleStripGeometry (cap image_guard_of_gap)
open RetainedRotatedPolePrimitive (imageGuard subst_imageGuard)
open RetainedRotatedPoleRectangle (horizontalGuard verticalGuard)
open RetainedRotatedPoleTolerance (minDegree minMesh rectangle_tolerance)
open RetainedInteriorWeightedPole (horizontalF verticalF data)
open RetainedRectangleSubdivision (rectangle)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nearX (o : Rotation) (x W : PTm n) : PTm n :=
  match o with
  | .halfTurn => x+W
  | _ => x

def nearY (o : Rotation) (y V : PTm n) : PTm n :=
  match o with
  | .counterclockwise => y+V
  | _ => y

/-- A weak inequality at the nearest corner pays the same directional
strict gap at every mesh vertex of the subrectangle. -/
def cornerGap (o : Rotation) (J S U r K x y W V : PTm n) : Fm PTm n :=
  let T := rotatedX o J (K*S) (K*(U*rawDen r)) r (nearX o x W) (nearY o y V)
  le (T.neg+K) T.pos

@[simp] theorem subst_cornerGap {m : ℕ} (σ : Fin n → PTm m) (o : Rotation) (J S U r K x y W V : PTm n) :
    (cornerGap o J S U r K x y W V).subst σ =
      cornerGap o (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ U) (Syn.subst σ r) (Syn.subst σ K)
        (Syn.subst σ x) (Syn.subst σ y) (Syn.subst σ W) (Syn.subst σ V) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  cases o <;> simp [cornerGap,nearX,nearY,rotatedX,rotatedReal,RetainedPoleMeshTranslation.realPart,imagPart,
    realPositive,realNegative,imagPositive,imagNegative,pos,neg,
    ComplexLogarithmRemainder.subst_re,ComplexLogarithmRemainder.subst_im]

@[simp] private theorem subst_cap {m : ℕ} (σ : Fin n → PTm m) (J S U r : PTm n) :
    Syn.subst σ (cap J S U r) = cap (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ U) (Syn.subst σ r) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  simp [cap,realPositive,realNegative,imagPositive,imagNegative,two,pos,neg,
    ComplexLogarithmRemainder.subst_re,ComplexLogarithmRemainder.subst_im]

private theorem vertex_gap (o : Rotation) (J S U r K x y W V a b : PTm n)
    (h : Γ ⊢[PRAAx] cornerGap o J S U r K x y W V)
    (hxa : Γ ⊢[PRAAx] le x a) (hax : Γ ⊢[PRAAx] le a (x+W))
    (hyb : Γ ⊢[PRAAx] le y b) (hby : Γ ⊢[PRAAx] le b (y+V)) :
    let X := rotatedX o J (K*S) (K*(U*rawDen r)) r a b
    Γ ⊢[PRAAx] le (X.neg+K) X.pos := by
  cases o
  · exact le_trans h (add_le_add_right ((K*S)*realNegative r) hxa)
  · exact le_trans (add_le_add_right K (add_le_add_right ((K*S)*realNegative r) hax)) h
  · exact le_trans h (add_le_add_right ((K*S)*imagNegative r) hyb)
  · exact le_trans (add_le_add_right K (add_le_add_right ((K*S)*imagNegative r) hby)) h

private theorem vertex_image (o : Rotation) (H Q J S U r K x y W V a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le (cap J S U r) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
    (hW : Γ ⊢[PRAAx] le (x+W) (two*(K*(S*rawDen r))))
    (hV : Γ ⊢[PRAAx] le (y+V) (two*(K*(U*rawDen r))))
    (h : Γ ⊢[PRAAx] cornerGap o J S U r K x y W V)
    (hxa : Γ ⊢[PRAAx] le x a) (hax : Γ ⊢[PRAAx] le a (x+W))
    (hyb : Γ ⊢[PRAAx] le y b) (hby : Γ ⊢[PRAAx] le b (y+V)) :
    Γ ⊢[PRAAx] imageGuard o H Q J (K*S) (K*(U*rawDen r)) r a b :=
  image_guard_of_gap o H Q J S U r K a b hS hH hQ (le_trans hax hW) (le_trans hby hV)
    (vertex_gap o J S U r K x y W V a b h hxa hax hyb hby)

theorem horizontal_guard (o : Rotation) (H Q J S U r K x y W V b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le (cap J S U r) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
    (hW : Γ ⊢[PRAAx] le (x+W) (two*(K*(S*rawDen r))))
    (hV : Γ ⊢[PRAAx] le (y+V) (two*(K*(U*rawDen r))))
    (h : Γ ⊢[PRAAx] cornerGap o J S U r K x y W V)
    (hy : Γ ⊢[PRAAx] le y b) (hb : Γ ⊢[PRAAx] le b (y+V)) :
    Γ ⊢[PRAAx] horizontalGuard o H Q J (K*S) (K*(U*rawDen r)) r x b W := by
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let j : PTm (n+1) := var 0
  let Δ := (le (s x) j ⋏ le j (s x+s W)) :: Γ.map Fm.shift
  have a : Δ ⊢[PRAAx] le (s x) j ⋏ le j (s x+s W) := .hyp0
  have hs : Δ ⊢[PRAAx] le (cap (s J) (s S) (s U) (s r)) (s H) :=
    by simpa [Δ,s,Fm.shift,Syn.shift] using hH.shift.wk
  have hg : Δ ⊢[PRAAx] cornerGap o (s J) (s S) (s U) (s r) (s K) (s x) (s y) (s W) (s V) :=
    by simpa only [Δ,s,Fm.shift,Syn.shift,subst_cornerGap] using h.shift.wk
  have p := vertex_image o (s H) (s Q) (s J) (s S) (s U) (s r) (s K) (s x) (s y) (s W) (s V) j (s b)
    (Order.shift_one_le hS).wk hs (by simpa [Δ,s,Fm.shift,Syn.shift] using hQ.shift.wk)
    (by simpa [Δ,s,Fm.shift,Syn.shift] using hW.shift.wk)
    (by simpa [Δ,s,Fm.shift,Syn.shift] using hV.shift.wk)
    hg a.andE₁ a.andE₂ (by simpa [Δ,s,Fm.shift,Syn.shift] using hy.shift.wk)
    (by simpa [Δ,s,Fm.shift,Syn.shift] using hb.shift.wk)
  simpa [Δ,s,j,Fm.shift,Syn.shift] using p

theorem vertical_guard (o : Rotation) (H Q J S U r K x y W V a : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le (cap J S U r) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
    (hW : Γ ⊢[PRAAx] le (x+W) (two*(K*(S*rawDen r))))
    (hV : Γ ⊢[PRAAx] le (y+V) (two*(K*(U*rawDen r))))
    (h : Γ ⊢[PRAAx] cornerGap o J S U r K x y W V)
    (hx : Γ ⊢[PRAAx] le x a) (ha : Γ ⊢[PRAAx] le a (x+W)) :
    Γ ⊢[PRAAx] verticalGuard o H Q J (K*S) (K*(U*rawDen r)) r a y V := by
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let j : PTm (n+1) := var 0
  let Δ := (le (s y) j ⋏ le j (s y+s V)) :: Γ.map Fm.shift
  have a' : Δ ⊢[PRAAx] le (s y) j ⋏ le j (s y+s V) := .hyp0
  have hs : Δ ⊢[PRAAx] le (cap (s J) (s S) (s U) (s r)) (s H) :=
    by simpa [Δ,s,Fm.shift,Syn.shift] using hH.shift.wk
  have hg : Δ ⊢[PRAAx] cornerGap o (s J) (s S) (s U) (s r) (s K) (s x) (s y) (s W) (s V) :=
    by simpa only [Δ,s,Fm.shift,Syn.shift,subst_cornerGap] using h.shift.wk
  have p := vertex_image o (s H) (s Q) (s J) (s S) (s U) (s r) (s K) (s x) (s y) (s W) (s V) (s a) j
    (Order.shift_one_le hS).wk hs (by simpa [Δ,s,Fm.shift,Syn.shift] using hQ.shift.wk)
    (by simpa [Δ,s,Fm.shift,Syn.shift] using hW.shift.wk)
    (by simpa [Δ,s,Fm.shift,Syn.shift] using hV.shift.wk)
    hg (by simpa [Δ,s,Fm.shift,Syn.shift] using hx.shift.wk)
    (by simpa [Δ,s,Fm.shift,Syn.shift] using ha.shift.wk) a'.andE₁ a'.andE₂
  simpa [Δ,s,j,Fm.shift,Syn.shift] using p

/-- The shared absolute error bound on an actual aligned box, using
only its containment and a one-cell gap at its nearest corner. -/
theorem box_tolerance (o : Rotation) (H Q N J S U r K c B D x y W V P T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hH : Γ ⊢[PRAAx] le (cap J S U r) H) (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D)
    (hT : Γ ⊢[PRAAx] le one T)
    (hP : Γ ⊢[PRAAx] le (two*(W+V)) (P*((K*S)*rawDen r)))
    (hN : Γ ⊢[PRAAx] le (minDegree H Q P B T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N P B T) K)
    (hW : Γ ⊢[PRAAx] le (x+W) (two*(K*(S*rawDen r))))
    (hV : Γ ⊢[PRAAx] le (y+V) (two*(K*(U*rawDen r))))
    (h : Γ ⊢[PRAAx] cornerGap o J S U r K x y W V) :
    Γ ⊢[PRAAx] distanceBounded (rectangle horizontalF verticalF x y (data J ((K*S)*rawDen r) (K*(U*rawDen r)) r c) W V)
      qzero one T := by
  have hsd := positive_product _ _ hS (raw_den_positive r)
  have hq : Γ ⊢[PRAAx] le one Q := le_trans hsd hQ
  have hk : Γ ⊢[PRAAx] le K ((K*S)*rawDen r) :=
    le_congr (Common.mul_one_right K) (mul_assoc _ _ _).eqSymm (mul_le_mul_left K hsd)
  have hHor := horizontal_guard (Γ := Γ) o H Q J S U r K x y W V
  have hVer := vertical_guard (Γ := Γ) o H Q J S U r K x y W V
  exact rectangle_tolerance o H Q N J (K*S) (K*(U*rawDen r)) r c B D x y W V P T
    hq (positive_product _ _ hK hS) hD hc hT hP hN (le_trans hM hk)
    (hHor y hS hH hQ hW hV h (le_refl _) (le_add_right _ _))
    (hHor (y+V) hS hH hQ hW hV h (le_add_right _ _) (le_refl _))
    (hVer (x+W) hS hH hQ hW hV h (le_add_right _ _) (le_refl _))
    (hVer x hS hH hQ hW hV h (le_refl _) (le_add_right _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPoleBox
