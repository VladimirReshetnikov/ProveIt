import MonicSupport

namespace GRHPort.ResidualDivisor
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.Scan GRHPort.Kronecker GRHPort.MonicSupport GRHPort.PacketKronecker GRHPort.Horner
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev pOf (t : PTm n) := succ (succ t)
private theorem cSub {m : Nat} (σ : Fin n → PTm m) (p d w j : PTm n) :
    Syn.subst σ (C p d w j) = C (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ w) (Syn.subst σ j) := by
  change app _ _ = app _ _; congr 1; funext i; fin_cases i <;> rfl

def rawRows (z B p d w K : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    (rem (dig (Syn.shift z) (Syn.shift B) (var 0)) (Syn.shift p) ≐
      C (Syn.shift p) (Syn.shift d) (Syn.shift w) (var 0)))

private theorem upShift {m : Nat} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift x) = Syn.shift (Syn.subst σ x) := by
  simp [Syn.subst_shift,Syn.shift_subst]
private theorem matchesSub {m : Nat} (σ : Fin n → PTm m) (z B p d w K : PTm n) :
    (rawRows z B p d w K).subst σ = rawRows (Syn.subst σ z) (Syn.subst σ B) (Syn.subst σ p)
      (Syn.subst σ d) (Syn.subst σ w) (Syn.subst σ K) := by
  simp [rawRows,upShift,cSub,rem]
  funext i; fin_cases i <;> simp [env4,upShift]
theorem matchesAt {z B p d w K j : PTm n} (rows : Γ ⊢[PRAAx] rawRows z B p d w K) (jk : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rem (dig z B j) p ≐ C p d w j := by
  have atj := rows.allE j
  simp only [rawRows,Fm.subst_imp,Fm.subst_eq,subst_lt,rem,subst_ap2,subst_dig,cSub,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at atj
  exact Prf.impE atj jk

private theorem matchesShift {z B p d w K : PTm n} (rows : Γ ⊢[PRAAx] rawRows z B p d w K) :
    Γ.map Fm.shift ⊢[PRAAx] rawRows (Syn.shift z) (Syn.shift B) (Syn.shift p)
      (Syn.shift d) (Syn.shift w) (Syn.shift K) := by
  simpa only [Fm.shift,matchesSub,Syn.shift] using rows.shift

private theorem cArg {p d g w j : PTm n} (eq : Γ ⊢[PRAAx] d ≐ g) :
    Γ ⊢[PRAAx] C p d w j ≐ C p g w j := by
  apply congrApp; intro i; fin_cases i <;> first | exact eq | exact .eqRefl _

private theorem upper {x y s v e h l d w K : PTm n} (endFits : Γ ⊢[PRAAx] lt (e+(h+l)) K)
    (range : Γ ⊢[PRAAx] le d (e+h)) (rows : Γ ⊢[PRAAx] rawRows (x*y) (succ s) (succ v) d w K) :
    Γ ⊢[PRAAx] upperRows x y s v e h l K := by
  apply Prf.allI; apply Prf.impI
  let i : PTm (n+1) := var 0
  let E := Syn.shift e; let H := Syn.shift h; let L := Syn.shift l
  let j := E+succ (H+i)
  let Δ := lt i L::Γ.map Fm.shift
  have b : Δ ⊢[PRAAx] lt i L := Prf.hyp0
  have leJ : Δ ⊢[PRAAx] le j (E+(H+L)) := add_le_add_left E
    (le_congr (add_succ H i) (.eqRefl _) (add_le_add_left H b))
  have jk := lt_of_le_of_lt leJ (show Δ ⊢[PRAAx] lt (E+(H+L)) (Syn.shift K) by simpa [E,H,L,Syn.shift] using (Order.shift_lt endFits).wk)
  have h0 : Δ ⊢[PRAAx] le (Syn.shift d) (E+H) := by simpa [E,H,Syn.shift] using (Order.shift_le range).wk
  have strictJ : Δ ⊢[PRAAx] lt (E+H) j := by
    refine le_congr ?_ ?_ (add_le_add_left E (succ_le_succ (le_add_right H i)))
    · exact add_succ _ _
    · exact .eqRefl _
  have rd := (matchesAt (matchesShift rows).wk jk).eqTrans (coefficientAbove _ _ _ _ (lt_of_le_of_lt h0 strictJ))
  apply Prf.andI jk
  simpa [Δ,i,j,E,H,L,Syn.shift] using rd

/-- A uniform conversion from a packed cofactor to the source's literal divides bit.
    The product is checked at the exact coefficient rows of the target. -/
theorem residualDivides {y t s e a h l w K : PTm n} (bw : Γ ⊢[PRAAx] le (pOf t) (succ s)) :
    let p := pOf t; let B := succ s; let x := promote p e a B K
    (Γ ⊢[PRAAx] lt (e+(h+l)) K) →
    (Γ ⊢[PRAAx] lt y (pw B (succ (h+l)))) →
    (Γ ⊢[PRAAx] excess x B K (succ t) ≐ zero) →
    (Γ ⊢[PRAAx] excess y B K (succ t) ≐ zero) →
    (Γ ⊢[PRAAx] lt (K*p*p) B) →
    (Γ ⊢[PRAAx] rawRows (x*y) B p (e+h) w K) →
    (Γ ⊢[PRAAx] app divides (five p e a (e+h) w) ≐ one) := by
  intro p B x fit size cx cy wide rows
  have pivot := lt_of_le_of_lt (add_le_add_left e (le_add_right h l)) fit
  have eK := lt_of_le_of_lt (le_add_right e h) pivot
  have hK := lt_of_le_of_lt (le_add_left h e) pivot
  have pad := padding (a:=a) bw eK
  have x0 : Γ ⊢[PRAAx] lt x (pw B (succ e)) := lt_congr pad.eqSymm (.eqRefl _)
    (GRHPort.PackRows.wordBound _ _ _ _)
  have mo := (promoteDigit (a:=a) eK bw).eqTrans (coefficientLeading _ _ _)
  have sub : Γ ⊢[PRAAx] le (succ t) p := le_succ_self _
  have cost := lt_of_le_of_lt (Common.mul_le_mul (mul_le_mul_left K sub) sub) wide
  have top := (matchesAt rows pivot).eqTrans (coefficientLeading _ _ _)
  have ok := normalizeSupport x0 size mo cx cy cost (upper fit (le_refl _) rows) pivot top
  let q := narrow y B p h
  have pack := repackNormalized bw hK ok.andE₁ ok.andE₂ cy
  have all : Γ ⊢[PRAAx] allWide t s e a h q w K := by
    apply Prf.allI; apply Prf.impI
    let i : PTm (n+1) := var 0
    let D := Syn.shift e+Syn.shift h
    let Δ := le i D::Γ.map Fm.shift
    have inK : Δ ⊢[PRAAx] lt i (Syn.shift K) := lt_of_le_of_lt Prf.hyp0 (by simpa [D,Syn.shift] using (Order.shift_lt pivot).wk)
    have cg := (Order.shift_eq (congrMul (.eqRefl x) pack)).wk (ψ:=le i D)
    have eq := (congrAp2 remF (congrAp2 remF (congrAp2 quoF cg (.eqRefl _)) (.eqRefl _)) (.eqRefl _)).eqTrans (matchesAt (matchesShift rows).wk inK)
    simpa [Δ,D,i,allWide,Syn.shift,pOf,p,B,x,q,rem,dig,hi,quo] using eq
  have narrowB := narrowBound (Γ:=Γ) y B (succ t) h
  have product := productOfWide bw pivot (lt_of_le_of_lt (mul_le_mul_right p (mul_le_mul_right p pivot)) wide) all
  have h0 : Γ ⊢[PRAAx] monus (e+h) e ≐ h := add_monus' h e
  apply GRHPort.PolynomialMasks.divideIntro _ _ _ _ _ q (le_add_right _ _)
  · apply lt_congr (.eqRefl _) _ narrowB
    apply congrApp; intro i; fin_cases i <;> first | exact h0.eqSymm | exact .eqRefl _
  · apply Prf.eqTrans _ product
    apply congrApp; intro i; fin_cases i <;> first | exact h0 | exact .eqRefl _

private theorem redegree {z B p d f w K : PTm n} (eq : Γ ⊢[PRAAx] d ≐ f)
    (rows : Γ ⊢[PRAAx] rawRows z B p d w K) : Γ ⊢[PRAAx] rawRows z B p f w K := by
  apply Prf.allI; apply Prf.impI
  exact (Prf.impE rows.allOpen.wk Prf.hyp0).eqTrans (cArg (Order.shift_eq eq).wk)

private theorem fromSmallDegree {x y s v e d w J K : PTm n}
    (lower : Γ ⊢[PRAAx] lt d e)
    (hx : Γ ⊢[PRAAx] lt x (pw (succ s) (succ e)))
    (mo : Γ ⊢[PRAAx] dig x (succ s) e ≐ one)
    (fit : Γ ⊢[PRAAx] lt (e+J) K)
    (size : Γ ⊢[PRAAx] lt y (pw (succ s) (succ J)))
    (cx : Γ ⊢[PRAAx] excess x (succ s) K v ≐ zero)
    (cy : Γ ⊢[PRAAx] excess y (succ s) K v ≐ zero)
    (wide : Γ ⊢[PRAAx] lt (K*v*v) (succ s))
    (rows : Γ ⊢[PRAAx] rawRows (x*y) (succ s) (succ v) d w K) (φ : Fm PTm n) : Γ ⊢[PRAAx] φ := by
  let B := succ s
  have fit0 := lt_congr (congrAdd (.eqRefl e) (zero_add J).eqSymm) (.eqRefl _) fit
  have size0 := lt_congr (.eqRefl _) (congrAp2 powF (congrSucc (zero_add J).eqSymm) (.eqRefl B)) size
  have small := supportWidth hx size0 mo cx cy wide (upper fit0 (le_congr (.eqRefl _) (add_zero e).eqSymm (le_of_lt lower)) rows)
  have eK := lt_of_le_of_lt (le_add_right e J) fit
  have jK := lt_congr (add_zero e).eqSymm (.eqRefl _) eK
  have zrow := (matchesAt rows jK).eqTrans (coefficientAbove _ _ _ _ (lt_congr (.eqRefl _) (add_zero e).eqSymm lower))
  have yz := (observed hx small mo cx cy wide jK).eqTrans zrow
  have last := lt_congr (.eqRefl _) (pw_zero B) (widthDrop small yz)
  have y0 := le_antisymm (le_of_lt_succ last) (zero_le y)
  have prod0 := (congrMul (.eqRefl x) y0).eqTrans (mul_zero _)
  have dz : Γ ⊢[PRAAx] dig (x*y) B d ≐ zero :=
    (congrAp2 remF ((congrAp2 quoF prod0 (.eqRefl _)).eqTrans (quo_zero _)) (.eqRefl _)).eqTrans (rem_zero _)
  have pivot := (matchesAt rows (lt_of_le_of_lt (le_of_lt lower) eK)).eqTrans (coefficientLeading _ _ _)
  exact succ_ne_zero' _ (pivot.eqSymm.eqTrans ((congrAp2 remF dz (.eqRefl _)).eqTrans (rem_zero _)))

/-- The supplied raw quotient may have arbitrary leading zeros.  Its provisional
    degree bound J is allowed to exceed the target d; the divisor degree need not be known to fit. -/
theorem arbitraryDegree {y t s e a d J w K : PTm n} (bw : Γ ⊢[PRAAx] le (pOf t) (succ s)) :
    let p := pOf t; let B := succ s; let x := promote p e a B K
    (Γ ⊢[PRAAx] le d J) →
    (Γ ⊢[PRAAx] lt (e+J) K) →
    (Γ ⊢[PRAAx] lt y (pw B (succ J))) →
    (Γ ⊢[PRAAx] excess x B K (succ t) ≐ zero) →
    (Γ ⊢[PRAAx] excess y B K (succ t) ≐ zero) →
    (Γ ⊢[PRAAx] lt (K*p*p) B) →
    (Γ ⊢[PRAAx] rawRows (x*y) B p d w K) →
    (Γ ⊢[PRAAx] app divides (five p e a d w) ≐ one) := by
  intro p B x dJ fit size cx cy wide rows
  refine .orE (lt_or_le d e) ?_ ?_
  · have ek := lt_of_le_of_lt (le_add_right e J) fit
    have short := lt_congr (padding (a:=a) bw ek).eqSymm (.eqRefl _) (GRHPort.PackRows.wordBound _ _ _ _)
    have top := (promoteDigit (a:=a) ek bw).eqTrans (coefficientLeading _ _ _)
    have sub : Γ ⊢[PRAAx] le (succ t) p := le_succ_self _
    have cost := lt_of_le_of_lt (Common.mul_le_mul (mul_le_mul_left K sub) sub) wide
    exact fromSmallDegree Prf.hyp0 short.wk top.wk fit.wk size.wk cx.wk cy.wk cost.wk rows.wk _
  · let Δ := le e d::Γ
    have ed : Δ ⊢[PRAAx] le e d := Prf.hyp0
    let h := monus d e
    let l := monus J h
    have de := eq_add_of_le ed
    have hj : Δ ⊢[PRAAx] le h J := le_trans (monus_le_self _ _) dJ.wk
    have jl := eq_add_of_le hj
    have fit' := lt_congr (congrAdd (.eqRefl e) jl) (.eqRefl _) fit.wk
    have size' := lt_congr (.eqRefl _) (congrAp2 powF (congrSucc jl) (.eqRefl _)) size.wk
    have ok := residualDivides bw.wk fit' size' cx.wk cy.wk wide.wk (redegree de rows.wk)
    apply Prf.eqTrans _ ok
    apply congrApp; intro i; fin_cases i <;> first | exact de | exact .eqRefl _

#print axioms residualDivides
#print axioms arbitraryDegree
end GRHPort.ResidualDivisor
