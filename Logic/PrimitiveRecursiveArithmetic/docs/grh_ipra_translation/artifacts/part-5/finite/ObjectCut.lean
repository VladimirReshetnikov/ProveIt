import ClosedAdapter
/-! Signed crossing counts in the native iPRA proof calculus. -/
namespace DiskCut
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open scoped Fm
variable {n : Nat} {Γ : List (Fm PTm n)}

private theorem regroup (a b c d : PTm n) : Prf PRAAx Γ
    ((a+b)+(c+d) ≐ (a+c)+(b+d)) :=
  (add_assoc a b (c+d)).eqTrans <|
    (congrAdd (.eqRefl a) <| (add_assoc b c d).eqSymm.eqTrans <|
      (congrAdd (add_comm b c) (.eqRefl d)).eqTrans (add_assoc c b d)).eqTrans
    (add_assoc a c (b+d)).eqSymm

/-- A shared cut is counted in opposite orientations. The nonnegative
    crossing totals on the exterior paths and on the cut may be arbitrary. -/
theorem cutGlue (xp xm yp ym ep em : PTm n)
    (h₁ : Prf PRAAx Γ (xp+ep ≐ xm+em))
    (h₂ : Prf PRAAx Γ (yp+em ≐ ym+ep)) :
    Prf PRAAx Γ (xp+yp ≐ xm+ym) := by
  apply add_right_cancel (c := ep+em)
  exact (regroup xp yp ep em).eqTrans <| (congrAdd h₁ h₂).eqTrans <|
    (regroup xm em ym ep).eqTrans (congrAdd (.eqRefl _) (add_comm _ _))

/-- Nonzero exterior signed count gives an actual disjunction of child
    failures in the object language, using decidability of natural equality. -/
theorem cutSelect (xp xm yp ym ep em : PTm n) :
    Prf PRAAx Γ (neg (xp+yp ≐ xm+ym) ⟶
      (neg (xp+ep ≐ xm+em) ⋎ neg (yp+em ≐ ym+ep))) := by
  apply Prf.impI
  refine .orE (eq_or_ne (xp+ep) (xm+em)) (.orI₂ (.impI ?_)) (.orI₁ Prf.hyp0)
  exact .impE (Prf.hyp1.wk) (cutGlue _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)

abbrev weighted (a b z : PTm n) := (a*b)*z
abbrev four (a b c d : PTm n) := (a+b)+(c+d)

/-- Positive and negative endpoints of the oriented unit-cell index.
    Both endpoints can be one on an edge of zero signed contribution. -/
abbrev pos (a b c d u v w z : PTm n) :=
  four (weighted a b v) (weighted b c w) (weighted c d z) (weighted d a u)
abbrev negCount (a b c d u v w z : PTm n) :=
  four (weighted a b u) (weighted b c v) (weighted c d w) (weighted d a z)

private theorem fourCongr {a b c d u v w z : PTm n}
    (a₀ : Prf PRAAx Γ (a ≐ u)) (b₀ : Prf PRAAx Γ (b ≐ v))
    (c₀ : Prf PRAAx Γ (c ≐ w)) (d₀ : Prf PRAAx Γ (d ≐ z)) :
    Prf PRAAx Γ (four a b c d ≐ four u v w z) :=
  congrAdd (congrAdd a₀ b₀) (congrAdd c₀ d₀)

private theorem rotate (a b c d : PTm n) : Prf PRAAx Γ (four b c d a ≐ four a b c d) :=
  (add_assoc (b+c) d a).eqSymm.eqTrans <| (add_comm ((b+c)+d) a).eqTrans <|
    (congrAdd (.eqRefl _) (add_assoc b c d)).eqTrans (add_assoc a b (c+d)).eqSymm

private theorem changeWeight {a b t : PTm n}
    (ha : Prf PRAAx Γ (a ≐ t)) (hb : Prf PRAAx Γ (b ≐ t)) (z : PTm n) :
    Prf PRAAx Γ (weighted a b z ≐ weighted t t z) :=
  congrMul (congrMul ha hb) (.eqRefl z)

theorem flatFirst (a b c d u v w z : PTm n)
    (hb : Prf PRAAx Γ (b ≐ a)) (hc : Prf PRAAx Γ (c ≐ a)) (hd : Prf PRAAx Γ (d ≐ a)) :
    Prf PRAAx Γ (pos a b c d u v w z ≐ negCount a b c d u v w z) := by
  have ha : Prf PRAAx Γ (a ≐ a) := .eqRefl _
  exact (fourCongr (changeWeight ha hb v) (changeWeight hb hc w)
    (changeWeight hc hd z) (changeWeight hd ha u)).eqTrans <| (rotate _ _ _ _).eqTrans <|
    (fourCongr (changeWeight ha hb u) (changeWeight hb hc v)
      (changeWeight hc hd w) (changeWeight hd ha z)).eqSymm

theorem flatSecond (a b c d u v w z : PTm n)
    (hv : Prf PRAAx Γ (v ≐ u)) (hw : Prf PRAAx Γ (w ≐ u)) (hz : Prf PRAAx Γ (z ≐ u)) :
    Prf PRAAx Γ (pos a b c d u v w z ≐ negCount a b c d u v w z) :=
  fourCongr (congrMul (.eqRefl _) hv) (congrMul (.eqRefl _) (hw.eqTrans hv.eqSymm))
    (congrMul (.eqRefl _) (hz.eqTrans hw.eqSymm)) (congrMul (.eqRefl _) hz.eqSymm)

/-- The terminal coordinate-variation test is an object implication, uniform
    for arbitrary natural labels and therefore applicable to Boolean labels. -/
theorem cellVariation (a b c d u v w z : PTm n) :
    Prf PRAAx Γ (neg (pos a b c d u v w z ≐ negCount a b c d u v w z) ⟶
      (neg ((b ≐ a) ⋏ ((c ≐ a) ⋏ (d ≐ a))) ⋏
       neg ((v ≐ u) ⋏ ((w ≐ u) ⋏ (z ≐ u))))) := by
  apply Prf.impI
  apply Prf.andI
  · apply Prf.impI
    exact .impE Prf.hyp1 (flatFirst _ _ _ _ _ _ _ _
      Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂)
  · apply Prf.impI
    exact .impE Prf.hyp1 (flatSecond _ _ _ _ _ _ _ _
      Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂)

#print axioms cellVariation
#print axioms cutGlue
#print axioms cutSelect
end DiskCut
