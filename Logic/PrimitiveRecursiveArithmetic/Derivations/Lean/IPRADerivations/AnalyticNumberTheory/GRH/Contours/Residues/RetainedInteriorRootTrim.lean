import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootSquare

/-! # The selected rectangle decomposed around its literal interior square -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRootTrim

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalL1 (rawDen)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedRectangleSubdivision (rectangle rectangle_congr rectangle_trim)
open RetainedInteriorRootSquare (strictInterior centerX centerY center_bounds)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareLower (K c : PTm n) : PTm n := K*pred c
def squareUpper (K c : PTm n) : PTm n := K*succ c
def before (K a c : PTm n) : PTm n := monus (squareLower K c) (K*a)
def after (K c b : PTm n) : PTm n := monus (K*b) (squareUpper K c)

theorem lower_plus_radius (K c : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] squareLower K c+K ≐ K*c := by
  have prev := Common.pos_of_one_le hc
  have predOne := (succ_eq_add_one (pred c)).eqSymm.eqTrans prev.eqSymm
  unfold squareLower
  exact (by ipra_ring : Γ ⊢[PRAAx] K*pred c+K ≐ K*(pred c+one)).eqTrans
    (congrMul (.eqRefl K) predOne)

theorem lower_plus_width (K c : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] squareLower K c+two*K ≐ squareUpper K c := by
  have e : Γ ⊢[PRAAx] squareLower K c+two*K ≐ (squareLower K c+K)+K := by ipra_ring
  exact e.eqTrans ((congrAdd (lower_plus_radius K c hc) (.eqRefl K)).eqTrans
    (by unfold squareUpper; ipra_ring))

/-- The outer endpoints, the centered square and the two remaining
intervals are exactly adjacent in the refined integer coordinates. -/
theorem axis_fill (K a c b : PTm n)
    (ha : Γ ⊢[PRAAx] lt a c) (hb : Γ ⊢[PRAAx] lt c b) :
    Γ ⊢[PRAAx] (K*a+before K a c ≐ squareLower K c) ⋏
      ((squareLower K c+two*K ≐ squareUpper K c) ⋏
        ((squareUpper K c+after K c b ≐ K*b) ⋏
          (before K a c+(two*K+after K c b) ≐ monus (K*b) (K*a)))) := by
  let p := before K a c
  let q := after K c b
  let x := squareLower K c
  let X := squareUpper K c
  have hc : Γ ⊢[PRAAx] le one c := le_trans (Common.one_le_succ a) ha
  have hac := Order.le_of_lt_succ (lt_congr (.eqRefl _) (Common.pos_of_one_le hc) ha)
  have hbefore : Γ ⊢[PRAAx] K*a+p ≐ x := (eq_add_of_le (mul_le_mul_left K hac)).eqSymm
  have hafter : Γ ⊢[PRAAx] X+q ≐ K*b := (eq_add_of_le (mul_le_mul_left K hb)).eqSymm
  have span := lower_plus_width K c hc
  have e : Γ ⊢[PRAAx] K*a+(p+(two*K+q)) ≐ K*b :=
    (add_assoc _ _ _).eqSymm.eqTrans ((congrAdd hbefore (.eqRefl _)).eqTrans
      ((add_assoc _ _ _).eqSymm.eqTrans ((congrAdd span (.eqRefl _)).eqTrans hafter)))
  have pwidth : Γ ⊢[PRAAx] p+(two*K+q) ≐ monus (K*b) (K*a) := by
    have alt := eq_add_of_le (mul_le_mul_left K (le_trans (le_of_lt ha) (le_of_lt hb)))
    ipra_lc natEq e + natEq alt
  exact .andI hbefore (.andI span (.andI hafter pwidth))

/-- The selected rectangle uses the exact same cell programs before and
after cutting out the mesh square. The square is centered at the root
and has physical half-side 1/(S*rawDen r) at every positive refinement K. -/
theorem trim_selected (f g : PR 3) (u J S L U r K : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    let D := rawDen r
    let Sd := S*D
    let Ld := L*D
    let Ud := U*D
    let x := centerX J S r
    let y := centerY S U r
    let A := squareLower K x
    let B := squareLower K y
    let w := two*K
    let xl := before K Ld x
    let xr := after K x (two*Sd)
    let yb := before K zero y
    let yt := after K y (two*Ud)
    let H := two*(K*Ud)
    Γ ⊢[PRAAx] rectangle f g (K*Ld) zero u (rowCount (K*Sd) (K*Ld)) H ≐
      qadd (rectangle f g (K*Ld) zero u xl H)
        (qadd
          (qadd (rectangle f g A zero u w yb)
            (qadd (rectangle f g A B u w w) (rectangle f g A (squareUpper K y) u w yt)))
          (rectangle f g (squareUpper K x) zero u xr H)) := by
  let D := rawDen r
  let Sd := S*D
  let Ld := L*D
  let Ud := U*D
  let x := centerX J S r
  let y := centerY S U r
  let A := squareLower K x
  let B := squareLower K y
  let w := two*K
  let xl := before K Ld x
  let xr := after K x (two*Sd)
  let yb := before K zero y
  let yt := after K y (two*Ud)
  let H := two*(K*Ud)
  have h := center_bounds J S L U r hS hi
  have hx := axis_fill K Ld x (two*Sd) h.andE₁ h.andE₂.andE₁
  have hy := axis_fill K zero y (two*Ud) h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂
  have width : Γ ⊢[PRAAx] xl+(w+xr) ≐ rowCount (K*Sd) (K*Ld) :=
    hx.andE₂.andE₂.andE₂.eqTrans (congrMonus (by ipra_ring) (.eqRefl _))
  have height : Γ ⊢[PRAAx] yb+(w+yt) ≐ H :=
    hy.andE₂.andE₂.andE₂.eqTrans
      ((congrMonus (by unfold H; ipra_ring) (mul_zero K)).eqTrans (monus_zero _))
  have X : Γ ⊢[PRAAx] K*Ld+xl ≐ A := hx.andE₁
  have Y : Γ ⊢[PRAAx] zero+yb ≐ B :=
    (congrAdd (mul_zero K) (.eqRefl yb)).eqSymm.eqTrans hy.andE₁
  have X' : Γ ⊢[PRAAx] (K*Ld+xl)+w ≐ squareUpper K x :=
    (congrAdd X (.eqRefl _)).eqTrans hx.andE₂.andE₁
  have Y' : Γ ⊢[PRAAx] (zero+yb)+w ≐ squareUpper K y :=
    (congrAdd Y (.eqRefl _)).eqTrans hy.andE₂.andE₁
  have split := rectangle_trim (Γ := Γ) f g (K*Ld) zero u xl w xr yb w yt
  have rw₀ := rectangle_congr (Γ := Γ) f g (.eqRefl (K*Ld)) (.eqRefl zero) (.eqRefl u)
    width.eqSymm height.eqSymm
  have rw₁ := rectangle_congr (Γ := Γ) f g (.eqRefl (K*Ld)) (.eqRefl zero) (.eqRefl u)
    (.eqRefl xl) height
  have rw₂ := rectangle_congr (Γ := Γ) f g X (.eqRefl zero) (.eqRefl u) (.eqRefl w) (.eqRefl yb)
  have rw₃ := rectangle_congr (Γ := Γ) f g X Y (.eqRefl u) (.eqRefl w) (.eqRefl w)
  have rw₄ := rectangle_congr (Γ := Γ) f g X Y' (.eqRefl u) (.eqRefl w) (.eqRefl yt)
  have rw₅ := rectangle_congr (Γ := Γ) f g X' (.eqRefl zero) (.eqRefl u) (.eqRefl xr) height
  exact rw₀.eqTrans (split.eqTrans (qadd_congr rw₁
    (qadd_congr (qadd_congr rw₂ (qadd_congr rw₃ rw₄)) rw₅)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRootTrim
