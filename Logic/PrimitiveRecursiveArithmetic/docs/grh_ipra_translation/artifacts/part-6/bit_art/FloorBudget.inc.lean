/-! Supplement appended at build time to the unmodified pinned LogFloor module.
    Reuse its local power monotonicity and addition laws. -/
namespace GRHPort.LogFloor
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann RiemannIPRA
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open GRHPort.Scan
open scoped Fm
variable {n : Nat} {Γ : List (Fm PTm n)}

private theorem doubleUp {u v : PTm n} (h : Prf PRAAx Γ (le u v)) :
    Prf PRAAx Γ (le (u+u) (v+v)) :=
  le_trans (add_le_add_right u h) (add_le_add_left v h)

private theorem squareWeak {u v : PTm n} (h : Prf PRAAx Γ (le u v)) :
    Prf PRAAx Γ (le (u*u) (v*v)) :=
  le_trans (mul_le_mul_right u h) (mul_le_mul_left v h)

/-- Logarithmic allowances with two integer units of slack on both sides
    imply the raw asymmetric comparison. All four enclosures are object proofs. -/
theorem bufferedEnclosures (X Y a b e : PTm n)
    (XL : Prf PRAAx Γ (le (P a) X)) (XH : Prf PRAAx Γ (le (succ X) (P (succ a))))
    (YL : Prf PRAAx Γ (le (P b) Y)) (YH : Prf PRAAx Γ (le (succ Y) (P (succ b))))
    (plus : Prf PRAAx Γ (le (succ (succ a)) ((b+b)+e)))
    (minus : Prf PRAAx Γ (le (succ (succ (b+b))) (a+e))) :
    Prf PRAAx Γ ((le (X+X) ((Y*Y)*P e)) ⋏ (le (Y*Y) (X*P e))) := by
  have dblX : Prf PRAAx Γ (le (X+X) (P (succ (succ a)))) :=
    le_congr (.eqRefl _) (powStep _).eqSymm
      (doubleUp (le_trans (le_succ_self _) XH))
  have lowY : Prf PRAAx Γ (le (P ((b+b)+e)) ((Y*Y)*P e)) :=
    le_congr ((powAdd _ _).eqTrans (congrMul (powAdd _ _) (.eqRefl _))).eqSymm
      (.eqRefl _) (mul_le_mul_right (P e) (squareWeak YL))
  have index : Prf PRAAx Γ (succ b+succ b ≐ succ (succ (b+b))) :=
    (succ_add _ _).eqTrans (congrSucc (add_succ _ _))
  have highY : Prf PRAAx Γ (le (Y*Y) (P (succ (succ (b+b))))) :=
    le_congr (.eqRefl _) ((powAdd _ _).eqSymm.eqTrans (powCong index))
      (squareWeak (le_trans (le_succ_self _) YH))
  have lowX : Prf PRAAx Γ (le (P (a+e)) (X*P e)) :=
    le_congr (powAdd _ _).eqSymm (.eqRefl _) (mul_le_mul_right (P e) XL)
  exact .andI (le_trans (le_trans dblX (Pmono plus)) lowY)
    (le_trans (le_trans highY (Pmono minus)) lowX)

/-- The original compiled floor enclosures discharge all four scalar premises. -/
theorem bufferedProducts (T U : Env 5 n) (e : PTm n)
    (plus : Prf PRAAx Γ (le (succ (succ (app logProduct T)))
      ((app logProduct U+app logProduct U)+e)))
    (minus : Prf PRAAx Γ (le (succ (succ (app logProduct U+app logProduct U)))
      (app logProduct T+e))) :
    Prf PRAAx Γ
      ((le (app primeProduct T+app primeProduct T) ((app primeProduct U*app primeProduct U)*P e)) ⋏
        (le (app primeProduct U*app primeProduct U) (app primeProduct T*P e))) := by
  have hX := primeProductFloors (Γ := Γ) T
  have hY := primeProductFloors (Γ := Γ) U
  exact bufferedEnclosures _ _ _ _ e hX.andE₁ hX.andE₂ hY.andE₁ hY.andE₂ plus minus

#print axioms bufferedEnclosures
#print axioms bufferedProducts
end GRHPort.LogFloor
