import CertifiedTransfer

namespace GRHPort.CarryBudget
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open GRHPort.Kronecker
set_option maxRecDepth 26000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

abbrev Cap (x B K M : PTm n) := excess x B K M ≐ zero

private theorem capProductAt {x y s K U V j : PTm n}
    (hx : Γ ⊢[PRAAx] Cap x (succ s) K U) (hy : Γ ⊢[PRAAx] Cap y (succ s) K V)
    (space : Γ ⊢[PRAAx] lt (K*U*V) (succ s)) (inside : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] le (dig (x*y) (succ s) j) (K*U*V) := by
  have cut := partialCeiling hx hy inside space
  exact le_trans (le_congr (truncatedProduct x y s j).eqSymm (.eqRefl _) (ceilingAt cut inside))
    (mul_le_mul_right V (mul_le_mul_right U inside))

theorem capProduct {x y s K U V : PTm n}
    (hx : Γ ⊢[PRAAx] Cap x (succ s) K U) (hy : Γ ⊢[PRAAx] Cap y (succ s) K V)
    (space : Γ ⊢[PRAAx] lt (K*U*V) (succ s)) :
    Γ ⊢[PRAAx] Cap (x*y) (succ s) K (K*U*V) := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  have cx : Δ ⊢[PRAAx] Cap (Syn.shift x) (succ (Syn.shift s)) (Syn.shift K) (Syn.shift U) := by
    simpa [Syn.shift,Cap] using (Order.shift_eq hx).wk
  have cy : Δ ⊢[PRAAx] Cap (Syn.shift y) (succ (Syn.shift s)) (Syn.shift K) (Syn.shift V) := by
    simpa [Syn.shift,Cap] using (Order.shift_eq hy).wk
  have sp : Δ ⊢[PRAAx] lt (Syn.shift K * Syn.shift U * Syn.shift V) (succ (Syn.shift s)) := by
    simpa [Syn.shift] using (Order.shift_lt space).wk
  simpa [Syn.shift,Δ] using capProductAt cx cy sp (show Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) from Prf.hyp0)

theorem guardOfCaps {x y B K U V c : PTm n} (hx : Γ ⊢[PRAAx] Cap x B K U)
    (hy : Γ ⊢[PRAAx] Cap y B K V) (space : Γ ⊢[PRAAx] lt (U+c*V) B) :
    Γ ⊢[PRAAx] guard x y c B K := by
  apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  have cx : Δ ⊢[PRAAx] Cap (Syn.shift x) (Syn.shift B) (Syn.shift K) (Syn.shift U) := by
    simpa [Cap,Syn.shift] using (Order.shift_eq hx).wk
  have cy : Δ ⊢[PRAAx] Cap (Syn.shift y) (Syn.shift B) (Syn.shift K) (Syn.shift V) := by
    simpa [Cap,Syn.shift] using (Order.shift_eq hy).wk
  have sp : Δ ⊢[PRAAx] lt (Syn.shift U + Syn.shift c * Syn.shift V) (Syn.shift B) := by
    simpa [Syn.shift] using (Order.shift_lt space).wk
  exact lt_of_le_of_lt (Common.add_le_add (ceilingAt cx Prf.hyp0)
    (mul_le_mul_left _ (ceilingAt cy Prf.hyp0))) sp

private theorem addDigit {x y s K U V j : PTm n}
    (hx : Γ ⊢[PRAAx] Cap x (succ s) K U) (hy : Γ ⊢[PRAAx] Cap y (succ s) K V)
    (space : Γ ⊢[PRAAx] lt (U+V) (succ s)) (inside : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] le (dig (x+y) (succ s) j) (U+V) := by
  have cg := guardOfCaps (c:=one) (MonicSupport.ceilingShrink hx inside) (MonicSupport.ceilingShrink hy inside)
    (lt_congr (congrAdd (.eqRefl _) (one_mul _).eqSymm) (.eqRefl _) space)
  have xy := congrAdd (Γ:=Γ) (Prf.eqRefl x) (one_mul y).eqSymm
  have eq := (congrAp2 remF (congrAp2 quoF xy (Prf.eqRefl (pw (succ s) j))) (Prf.eqRefl (succ s))).eqTrans
    ((carryFreeDigit cg).eqTrans (congrAdd (.eqRefl _) (one_mul _)))
  exact le_congr eq.eqSymm (.eqRefl _) (Common.add_le_add (ceilingAt hx inside) (ceilingAt hy inside))

theorem capAdd {x y s K U V : PTm n}
    (hx : Γ ⊢[PRAAx] Cap x (succ s) K U) (hy : Γ ⊢[PRAAx] Cap y (succ s) K V)
    (space : Γ ⊢[PRAAx] lt (U+V) (succ s)) :
    Γ ⊢[PRAAx] Cap (x+y) (succ s) K (U+V) := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  have cx : Δ ⊢[PRAAx] Cap (Syn.shift x) (succ (Syn.shift s)) (Syn.shift K) (Syn.shift U) := by
    simpa [Cap,Syn.shift] using (Order.shift_eq hx).wk
  have cy : Δ ⊢[PRAAx] Cap (Syn.shift y) (succ (Syn.shift s)) (Syn.shift K) (Syn.shift V) := by
    simpa [Cap,Syn.shift] using (Order.shift_eq hy).wk
  have sp : Δ ⊢[PRAAx] lt (Syn.shift U+Syn.shift V) (succ (Syn.shift s)) := by
    simpa [Syn.shift] using (Order.shift_lt space).wk
  simpa [Syn.shift,Δ] using addDigit cx cy sp (show Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) from Prf.hyp0)

theorem capQuotient {x s t K U : PTm n} (hx : Γ ⊢[PRAAx] Cap x (succ s) K (succ t*U)) :
    Γ ⊢[PRAAx] Cap (slices quoF x (succ s) (succ t) K) (succ s) K U := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  let p := succ (Syn.shift t)
  have cx : Δ ⊢[PRAAx] Cap (Syn.shift x) (succ (Syn.shift s)) (Syn.shift K) (p*Syn.shift U) := by
    simpa [p,Cap,Syn.shift] using (Order.shift_eq hx).wk
  have idx : Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) := Prf.hyp0
  have eq := quotientDigit (Syn.shift x) (Syn.shift s) (Syn.shift t) (var 0) (Syn.shift K) idx
  have bound := quo_mono (d:=p) (.eqRefl p) (ceilingAt cx idx)
  have eb : Δ ⊢[PRAAx] quo (p*Syn.shift U) p ≐ Syn.shift U := quo_eq_mul (.eqRefl p) (.eqRefl _)
  simpa [p,Δ,Syn.shift] using le_congr eq.eqSymm eb bound

theorem capReduced (x s t K : PTm n) : Γ ⊢[PRAAx] Cap (slices remF x (succ s) (succ t) K) (succ s) K (succ t) := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  have eq := reducedDigit (Syn.shift x) (Syn.shift s) (Syn.shift t) (var 0) (Syn.shift K)
    (show Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) from Prf.hyp0)
  simpa [Δ,Syn.shift] using le_congr eq.eqSymm (.eqRefl _) (le_of_lt (div_mod _ _).andE₂)

private theorem capOneQuot (s t K : PTm n) :
    Γ ⊢[PRAAx] Cap (slices quoF one (succ s) (succ (succ t)) K) (succ s) K zero := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  let B := succ (Syn.shift s); let p := succ (succ (Syn.shift t))
  let j : PTm (n+1) := var 0
  have hq : Δ ⊢[PRAAx] le (hi one B j) one := quo_le_self (pos_pw (succ_pos _) j)
  have hr : Δ ⊢[PRAAx] le (dig one B j) (hi one B j) :=
    le_congr (.eqRefl _) (div_mod _ _).andE₁.eqSymm (le_add_left _ _)
  have hp : Δ ⊢[PRAAx] lt one p := succ_le_succ (succ_le_succ (zero_le _))
  have dz := (div_mod_of_lt (.eqRefl p) (lt_of_le_of_lt (le_trans hr hq) hp)).andE₁
  have eq := quotientDigit (one : PTm (n+1)) (Syn.shift s) (succ (Syn.shift t)) j (Syn.shift K)
    (show Δ ⊢[PRAAx] lt j (Syn.shift K) from Prf.hyp0)
  simpa [Syn.shift,one,j,Δ] using le_congr (eq.eqTrans dz).eqSymm (.eqRefl _) (le_refl zero)

private theorem recast {x s K U V : PTm n} (hx : Γ ⊢[PRAAx] Cap x (succ s) K U) (eq : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] Cap x (succ s) K V :=
  (congrAp2 _ (Prf.eqRefl K) (congrPairT (Prf.eqRefl (pairT x (succ s))) eq)).eqSymm.eqTrans hx

/-- Upper envelope for all intermediate coefficient costs. -/
def price (K p : PTm n) : PTm n :=
  let E := K*p*p; let F := K*p*(K*p)
  p + (E+E) + (F+F+F) + p*(F+F+F)

/-- Two independent Bézout normalization carry predicates, for the actual
    six words.  The comparison rows and whole-word widths play no role here. -/
theorem commonGuards (u v g H R w s t K : PTm n) :
    let B := succ s; let p := succ (succ t)
    let Q := fun z : PTm n => slices quoF z B p K
    let A := u*g+v*H; let Y := g*R; let Z := H*w; let T := u*w+v*R
    let C := slices remF T B p K
    (Γ ⊢[PRAAx] lt (price K p) B) →
    (Γ ⊢[PRAAx] Cap u B K p) → (Γ ⊢[PRAAx] Cap v B K p) →
    (Γ ⊢[PRAAx] Cap g B K p) → (Γ ⊢[PRAAx] Cap H B K p) →
    (Γ ⊢[PRAAx] Cap R B K p) → (Γ ⊢[PRAAx] Cap w B K p) →
    (Γ ⊢[PRAAx] guard (H*C) (H*Q T+u*Q Y+Q one*R) p B K ⋏ guard R (Q A*R+u*Q Z) p B K) := by
  intro B p Q A Y Z T C budget cu cv cg ch cr cw
  let E := K*p*p
  let M := K*p
  let F := K*p*M
  have spaceE : Γ ⊢[PRAAx] lt E B := lt_of_le_of_lt
    (le_of_eq_add (d:=p+E+(F+F+F)+p*(F+F+F)) (by dsimp [price,E,F,M]; ipra_ring)) budget
  have space2E : Γ ⊢[PRAAx] lt (E+E) B := lt_of_le_of_lt
    (le_of_eq_add (d:=p+(F+F+F)+p*(F+F+F)) (by dsimp [price,E,F,M]; ipra_ring)) budget
  have space3F : Γ ⊢[PRAAx] lt (F+F+F) B := lt_of_le_of_lt
    (le_of_eq_add (d:=p+(E+E)+p*(F+F+F)) (by dsimp [price,E,F,M]; ipra_ring)) budget
  have space2F : Γ ⊢[PRAAx] lt (F+F) B := lt_of_le_of_lt (le_add_right _ _) space3F
  have spaceF : Γ ⊢[PRAAx] lt F B := lt_of_le_of_lt (le_add_right _ _) space2F
  have boundL : Γ ⊢[PRAAx] lt (E+p*(F+F+F)) B := lt_of_le_of_lt
    (le_of_eq_add (d:=p+E+(F+F+F)) (by dsimp [price,E,F,M]; ipra_ring)) budget
  have boundR : Γ ⊢[PRAAx] lt (p+p*(F+F+F)) B := lt_of_le_of_lt
    (le_of_eq_add (d:=(E+E)+(F+F+F)) (by dsimp [price,E,F,M]; ipra_ring)) budget
  have qt : Γ ⊢[PRAAx] Cap (Q T) B K (M+M) := capQuotient
    (recast (capAdd (capProduct cu cw spaceE) (capProduct cv cr spaceE) space2E) (by dsimp [M,p]; ipra_ring))
  have qa : Γ ⊢[PRAAx] Cap (Q A) B K (M+M) := capQuotient
    (recast (capAdd (capProduct cu cg spaceE) (capProduct cv ch spaceE) space2E) (by dsimp [M,p]; ipra_ring))
  have qy : Γ ⊢[PRAAx] Cap (Q Y) B K M := capQuotient (recast (capProduct cg cr spaceE) (by dsimp [M,p]; ipra_ring))
  have qz : Γ ⊢[PRAAx] Cap (Q Z) B K M := capQuotient (recast (capProduct ch cw spaceE) (by dsimp [M,p]; ipra_ring))
  have hqt : Γ ⊢[PRAAx] Cap (H*Q T) B K (F+F) := by
    have eq : Γ ⊢[PRAAx] K*p*(M+M) ≐ F+F := by dsimp [F]; ipra_ring
    exact recast (capProduct ch qt (lt_congr eq.eqSymm (.eqRefl _) space2F)) eq
  have qar : Γ ⊢[PRAAx] Cap (Q A*R) B K (F+F) := by
    have eq : Γ ⊢[PRAAx] K*(M+M)*p ≐ F+F := by dsimp [F]; ipra_ring
    exact recast (capProduct qa cr (lt_congr eq.eqSymm (.eqRefl _) space2F)) eq
  have eq0 : Γ ⊢[PRAAx] K*zero*p ≐ zero := by ipra_ring
  have q1r : Γ ⊢[PRAAx] Cap (Q one * R) B K zero := recast
    (capProduct (capOneQuot s t K) cr (lt_congr eq0.eqSymm (.eqRefl _) (succ_le_succ (zero_le s)))) eq0
  have sumL := capAdd hqt (capProduct cu qy spaceF) space3F
  have augL := recast (capAdd sumL q1r (lt_congr (LeanProofs.IPRA.add_zero _).eqSymm (.eqRefl _) space3F)) (LeanProofs.IPRA.add_zero _)
  have sumR := capAdd qar (capProduct cu qz spaceF) space3F
  exact .andI (guardOfCaps (capProduct ch (capReduced T s (succ t) K) spaceE) augL boundL)
    (guardOfCaps cr sumR boundR)

#print axioms capProduct
#print axioms capAdd
#print axioms commonGuards

open GRHPort.Scan GRHPort.Horner GRHPort.PacketKronecker GRHPort.RadixWords
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial

private abbrev modp (t : PTm n) := succ (succ t)
private theorem coefficientBound (t e a i : PTm n) : Γ ⊢[PRAAx] lt (C (modp t) e a i) (modp t) := by
  refine .orE (lt_or_le i e) ?_ ?_
  · exact lt_congr (coefficientDigit (succ t) i e a Prf.hyp0).eqSymm (.eqRefl _) (div_mod _ (succ t)).andE₂
  · refine .orE (lt_or_eq_of_le (Prf.hyp0 : le e i::Γ ⊢[PRAAx] le e i)) ?_ ?_
    · exact lt_congr (coefficientAbove _ _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (Order.zero_lt_of_eq_succ (.eqRefl (modp t)))
    · have eq : ((e ≐ i)::le e i::Γ) ⊢[PRAAx] C (modp t) e a i ≐ C (modp t) e a e := by
        apply congrApp; intro z; fin_cases z <;> first | exact Prf.hyp0.eqSymm | exact .eqRefl _
      exact lt_congr (eq.eqTrans (coefficientLeading _ _ _)).eqSymm (.eqRefl _) (succ_le_succ (succ_le_succ (zero_le _)))

private theorem monicCap {t s : PTm n} (e a K : PTm n) (pb : Γ ⊢[PRAAx] le (modp t) (succ s)) :
    Γ ⊢[PRAAx] Cap (promote (modp t) e a (succ s) K) (succ s) K (modp t) := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  have pb' : Δ ⊢[PRAAx] le (modp (Syn.shift t)) (succ (Syn.shift s)) := by simpa [modp,Syn.shift] using (Order.shift_le pb).wk
  have eq := promoteDigit (e:=Syn.shift e) (a:=Syn.shift a) (show Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) from Prf.hyp0) pb'
  simpa [modp,Syn.shift,Δ] using le_congr eq.eqSymm (.eqRefl _) (le_of_lt (coefficientBound _ _ _ _))

private theorem monicSize {t s e a K m : PTm n} (pb : Γ ⊢[PRAAx] le (modp t) (succ s))
    (fit : Γ ⊢[PRAAx] lt e K) (em : Γ ⊢[PRAAx] le e m) :
    Γ ⊢[PRAAx] lt (promote (modp t) e a (succ s) K) (pw (succ s) (succ m)) := by
  have h := lt_congr (MonicSupport.padding (a:=a) pb fit).eqSymm (.eqRefl _) (GRHPort.PackRows.wordBound _ _ _ _)
  exact lt_of_lt_of_le h (pw_le_pw_exp (succ_le_succ (zero_le s)) (succ_le_succ em))

private theorem narrowSub {v : Nat} (σ : Fin n → PTm v) (x p B M : PTm n) :
    Syn.subst σ (narrow x p B M) = narrow (Syn.subst σ x) (Syn.subst σ p) (Syn.subst σ B) (Syn.subst σ M) := by
  simp [narrow]

/-- The same recoding operation also widens any string of m+1 base-p digits.
    Its cap remains valid when tested through a longer or a shorter horizon. -/
theorem plainCap {t s : PTm n} (x m K : PTm n) (pb : Γ ⊢[PRAAx] le (modp t) (succ s)) :
    Γ ⊢[PRAAx] Cap (narrow x (modp t) (succ s) (succ m)) (succ s) K (modp t) := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  let B := succ (Syn.shift s); let p := modp (Syn.shift t); let M := Syn.shift m
  let j : PTm (n+1) := var 0; let x' := Syn.shift x
  let z := narrow x' p B (succ M)
  have cap : Δ ⊢[PRAAx] le (dig z B j) p := by
    refine .orE (lt_or_le M j) ?_ ?_
    · have above := MonicSupport.digitAbove (Γ:=lt M j::Δ) (j:=j) (x:=z) (s:=Syn.shift s) (t:=M) (GRHPort.PackRows.wordBound _ _ _ _) Prf.hyp0
      exact le_congr above.eqSymm (.eqRefl _) (zero_le _)
    · have low : le j M::Δ ⊢[PRAAx] lt j (succ M) := lt_succ_of_le Prf.hyp0
      have eq := (coefficientDigit (Syn.shift s) j (succ M) z low).eqSymm.eqTrans
        (narrowCoefficient (x:=x') (B:=p) low)
      have dp : le j M::Δ ⊢[PRAAx] lt (dig x' p j) p := (div_mod _ _).andE₂
      have pbs : le j M::Δ ⊢[PRAAx] le p B := by
        simpa [Δ,p,B,modp,Syn.shift] using (Order.shift_le pb).wk.wk
      exact le_congr (eq.eqTrans (div_mod_of_lt (.eqRefl B) (lt_of_lt_of_le dp pbs)).andE₂).eqSymm (.eqRefl _) (le_of_lt dp)
  simpa [z,Δ,B,p,M,j,x',modp,Syn.shift,narrowSub] using cap

abbrev height (m : PTm n) := succ m + succ m
abbrev horizon (m : PTm n) := succ (m+height m)

private theorem oneProduct {x y s m : PTm n}
    (hx : Γ ⊢[PRAAx] lt x (pw (succ s) (succ m))) (hy : Γ ⊢[PRAAx] lt y (pw (succ s) (succ m))) :
    Γ ⊢[PRAAx] lt (x*y) (pw (succ s) (height m)) := by
  let L := pw (succ s) (succ m)
  have first := mul_le_mul_right y (le_of_lt hx)
  have strict := Order.mul_lt_mul_left (c:=L) (pw_one_le (succ_le_succ (zero_le s)) _) hy
  exact lt_congr (.eqRefl _) (pw_add _ _ _).eqSymm (lt_of_le_of_lt first strict)

private theorem twoProducts {x y z w s m : PTm n} (bw : Γ ⊢[PRAAx] le two (succ s))
    (hx : Γ ⊢[PRAAx] lt x (pw (succ s) (succ m))) (hy : Γ ⊢[PRAAx] lt y (pw (succ s) (succ m)))
    (hz : Γ ⊢[PRAAx] lt z (pw (succ s) (succ m))) (hw : Γ ⊢[PRAAx] lt w (pw (succ s) (succ m))) :
    Γ ⊢[PRAAx] lt (x*y+z*w) (pw (succ s) (succ (height m))) := by
  let L := pw (succ s) (height m)
  have bound := add_le_add (oneProduct hx hy) (le_of_lt (oneProduct hz hw))
  have endB := mul_le_mul_left L bw
  have core := le_trans (le_congr (succ_add _ _) (by change Γ ⊢[PRAAx] L+L ≐ L*two; ipra_ring) bound) endB
  exact le_congr (.eqRefl _) (pw_succ _ _).eqSymm core

/-- Every non-monic input is a lower coefficient string of length m+1.  The
    leading coefficients of H and R are supplied by the actual source program. -/
def transferBody (t m x y z l e a d b : PTm n) : Fm PTm n :=
  let p := modp t; let K := horizon m; let B := succ (price K p)
  let fieldWord := fun c : PTm n => narrow c p B (succ m)
  let u := fieldWord x; let v := fieldWord y; let g := fieldWord z; let w := fieldWord l
  let H := promote p e a B K; let R := promote p d b B K
  le e m ⟶ le d m ⟶ digitMatches (u*g+v*H) one B p K ⟶
    digitMatches (g*R) (H*w) B p K ⟶ (app divides (five p e a d b) ≐ one)

theorem transfer (t m x y z l e a d b : PTm n) : Γ ⊢[PRAAx] transferBody t m x y z l e a d b := by
  let p := modp t; let K := horizon m; let J := height m; let s := price K p; let B := succ s
  let raw := fun c : PTm n => narrow c p B (succ m)
  let u := raw x; let v := raw y; let g := raw z; let w := raw l
  let H := promote p e a B K; let R := promote p d b B K
  apply Prf.impI; apply Prf.impI; apply Prf.impI; apply Prf.impI
  let Δ := digitMatches (g*R) (H*w) B p K::digitMatches (u*g+v*H) one B p K::le d m::le e m::Γ
  have dm : Δ ⊢[PRAAx] le d m := Prf.hyp0.wk.wk
  have em : Δ ⊢[PRAAx] le e m := Prf.hyp0.wk.wk.wk
  have fee : Δ ⊢[PRAAx] lt (price K p) B := le_refl _
  have pb : Δ ⊢[PRAAx] le p B := le_of_lt <| lt_of_le_of_lt
    (le_of_eq_add (d:=(K*p*p+K*p*p)+(K*p*(K*p)+K*p*(K*p)+K*p*(K*p))+p*(K*p*(K*p)+K*p*(K*p)+K*p*(K*p)))
      (by dsimp [price]; ipra_ring)) fee
  have p2 : Δ ⊢[PRAAx] le two p := succ_le_succ (succ_le_succ (zero_le t))
  have w2 := le_trans p2 pb
  have dJ : Δ ⊢[PRAAx] le d J := le_trans dm (le_of_eq_add (d:=succ (succ m)) (by dsimp [J,height]; ipra_ring))
  have fit : Δ ⊢[PRAAx] lt (e+J) K := lt_succ_of_le (add_le_add_right J em)
  have mK : Δ ⊢[PRAAx] lt m K := lt_succ_of_le (le_add_right m J)
  have jk : Δ ⊢[PRAAx] le (succ J) K := succ_le_succ (le_add_left J m)
  have hh := monicSize (a:=a) pb (lt_of_le_of_lt em mK) em
  have rr := monicSize (a:=b) pb (lt_of_le_of_lt dm mK) dm
  have ww (c : PTm n) : Δ ⊢[PRAAx] lt (raw c) (pw B (succ m)) := GRHPort.PackRows.wordBound _ _ _ _
  have up {a b : PTm n} (ab : Δ ⊢[PRAAx] le a b) : Δ ⊢[PRAAx] le (pw B a) (pw B b) :=
    pw_le_pw_exp (succ_le_succ (zero_le s)) ab
  have xT := twoProducts w2 (ww x) (ww l) (ww y) rr
  have xA := lt_of_lt_of_le (twoProducts w2 (ww x) (ww z) (ww y) hh) (up jk)
  have xY := lt_of_lt_of_le (oneProduct (ww z) rr) (up (le_trans (le_succ_self J) jk))
  have xZ := lt_of_lt_of_le (oneProduct hh (ww l)) (up (le_trans (le_succ_self J) jk))
  have x1 : Δ ⊢[PRAAx] lt one (pw B K) := by
    have oneK : Δ ⊢[PRAAx] le one K := le_trans (succ_le_succ (zero_le m)) mK
    exact lt_of_lt_of_le w2 (le_congr (LeanProofs.IPRA.pw_one B) (.eqRefl _) (up oneK))
  have guards := commonGuards u v g H R w s t K fee (plainCap x m K pb) (plainCap y m K pb)
    (plainCap z m K pb) (monicCap e a K pb) (monicCap d b K pb) (plainCap l m K pb)
  have wide : Δ ⊢[PRAAx] lt (K*p*p) B := lt_of_le_of_lt
    (le_of_eq_add (d:=p+K*p*p+(K*p*(K*p)+K*p*(K*p)+K*p*(K*p))+p*(K*p*(K*p)+K*p*(K*p)+K*p*(K*p)))
      (by dsimp [price]; ipra_ring)) fee
  exact CertifiedTransfer.bezoutDivides u v g w s t e a d J b K pb dJ fit wide xT Prf.hyp1 Prf.hyp0 xA x1 xY xZ guards.andE₁ guards.andE₂

abbrev matrix : Fm PTm 10 := transferBody (var 0) (var 1) (var 2) (var 3) (var 4)
  (var 5) (var 6) (var 7) (var 8) (var 9)

theorem transferClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10 matrix := by
  apply closeUniv
  exact transfer _ _ _ _ _ _ _ _ _ _

#print axioms capQuotient
#print axioms plainCap
#print axioms transferClosed
end GRHPort.CarryBudget

namespace GRHPort.CarryBudget
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open GRHPort.Kronecker GRHPort.PacketKronecker GRHPort.PolynomialMasks GRHPort.Scan GRHPort.Horner
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
set_option maxRecDepth 28000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

private theorem monicLeadingSize {t s e a K : PTm n}
    (pb : Γ ⊢[PRAAx] le (modp t) (succ s)) (fit : Γ ⊢[PRAAx] lt e K) :
    Γ ⊢[PRAAx] lt (promote (modp t) e a (succ s) K) (two*pw (succ s) e) := by
  let B := succ s; let x := promote (modp t) e a B K; let L := pw B e
  have width := monicSize (a:=a) pb fit (le_refl e)
  have qlt := quo_lt_of_lt_mul (pos_pw (succ_pos s) e) (lt_congr (.eqRefl _) (pw_succ _ _) width)
  have q1 : Γ ⊢[PRAAx] quo x L ≐ one :=
    ((div_mod_of_lt (.eqRefl B) qlt).andE₂.eqSymm.eqTrans (promoteDigit (a:=a) fit pb)).eqTrans (coefficientLeading _ _ _)
  have dec := (div_mod_at (Γ:=Γ) (x:=x) (pos_pw (succ_pos s) e))
  have shape := dec.andE₁.eqTrans (congrAdd ((congrMul (Prf.eqRefl L) q1).eqTrans (by ipra_ring)) (.eqRefl _))
  have h := add_le_add_left L dec.andE₂
  exact le_congr ((add_succ _ _).eqTrans (congrSucc shape.eqSymm)) (by change Γ ⊢[PRAAx] L+L ≐ two*L; ipra_ring) h

private theorem pairSize {t s e a h b K : PTm n}
    (pb : Γ ⊢[PRAAx] le (modp t) (succ s)) (bw : Γ ⊢[PRAAx] le (num 4) (succ s))
    (fit : Γ ⊢[PRAAx] lt (e+h) K) :
    Γ ⊢[PRAAx] lt (promote (modp t) e a (succ s) K * promote (modp t) h b (succ s) K)
      (pw (succ s) (succ (e+h))) := by
  let B := succ s; let X := pw B e; let Y := pw B h
  have ex := monicLeadingSize (a:=a) pb (lt_of_le_of_lt (le_add_right e h) fit)
  have ey := monicLeadingSize (a:=b) pb (lt_of_le_of_lt (le_add_left h e) fit)
  have x1 : Γ ⊢[PRAAx] le one (two*X) := le_trans (pw_one_le (succ_le_succ (zero_le s)) e)
    (le_of_eq_add (d:=X) (by ipra_ring))
  have z := lt_of_le_of_lt (mul_le_mul_right _ (le_of_lt ex)) (Order.mul_lt_mul_left x1 ey)
  have m4 := mul_le_mul_left (X*Y) bw
  have expand : Γ ⊢[PRAAx] X*Y*num 4 ≐ (two*X)*(two*Y) := by ipra_ring
  have up := le_congr expand
    (congrMul (pw_add B e h).eqSymm (Prf.eqRefl B)) m4
  exact lt_congr (.eqRefl _) (pw_succ _ _).eqSymm (lt_of_lt_of_le z up)

private theorem atMarked {t s f a D b j K : PTm n}
    (hit : Γ ⊢[PRAAx] app divides (five (modp t) f a D b) ≐ one)
    (pb : Γ ⊢[PRAAx] le (modp t) (succ s)) (bw : Γ ⊢[PRAAx] le (num 4) (succ s))
    (wide : Γ ⊢[PRAAx] lt (K*modp t*modp t) (succ s)) (dk : Γ ⊢[PRAAx] lt D K) (jk : Γ ⊢[PRAAx] lt j K) :
    let p := modp t; let B := succ s; let h := monus D f; let q := quotientWord p f a D b
    Γ ⊢[PRAAx] rem (dig (promote p f a B K * promote p h q B K) B j) p ≐ C p D b j := by
  intro p B h q
  refine .orE (lt_or_le D j) ?_ ?_
  · let Δ := lt D j::Γ
    have de := eq_add_of_le (divideElim _ _ _ _ _ hit).andE₁
    have sz := pairSize (a:=a) (b:=q) pb bw (lt_congr de (.eqRefl _) dk)
    have bh : Δ ⊢[PRAAx] lt (f+h) j := lt_congr de.wk (.eqRefl _) Prf.hyp0
    have z := MonicSupport.digitAbove sz.wk bh
    exact ((congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero p)).eqTrans (coefficientAbove _ _ _ _ Prf.hyp0).eqSymm
  · exact markedColumn jk.wk pb.wk (lt_of_le_of_lt (mul_le_mul_right p (mul_le_mul_right p jk.wk)) wide.wk) Prf.hyp0 hit.wk

private theorem subDiv {r : Nat} (σ : Fin n → PTm r) (p f a D b : PTm n) :
    Syn.subst σ (app divides (five p f a D b)) = app divides (five (Syn.subst σ p) (Syn.subst σ f) (Syn.subst σ a) (Syn.subst σ D) (Syn.subst σ b)) := by
  change app _ _ = app _ _; congr 1; funext i; fin_cases i <;> rfl

private theorem subQuotient {r : Nat} (σ : Fin n → PTm r) (p f a D b : PTm n) :
    Syn.subst σ (quotientWord p f a D b) =
      quotientWord (Syn.subst σ p) (Syn.subst σ f) (Syn.subst σ a) (Syn.subst σ D) (Syn.subst σ b) := by
  change app _ _ = app _ _
  congr 1; funext i; fin_cases i <;> first | rfl | (change app _ _ = app _ _; congr 1; funext j; fin_cases j <;> first | rfl | exact PTm.subst_monus _ _ _)

/-- Two literal divisor bits being one supplies the entire widened product match
    for the extracted cofactors, even above the old dividend degree. -/
theorem markedBalance {t s f a e b D c K : PTm n}
    (hitG : Γ ⊢[PRAAx] app divides (five (modp t) f a D c) ≐ one)
    (hitH : Γ ⊢[PRAAx] app divides (five (modp t) e b D c) ≐ one)
    (pb : Γ ⊢[PRAAx] le (modp t) (succ s)) (bw : Γ ⊢[PRAAx] le (num 4) (succ s))
    (wide : Γ ⊢[PRAAx] lt (K*modp t*modp t) (succ s)) (dk : Γ ⊢[PRAAx] lt D K) :
    let p := modp t; let B := succ s
    let P := fun z a => promote p z a B K
    let Y := P f a * P (monus D f) (quotientWord p f a D c)
    let Z := P e b * P (monus D e) (quotientWord p e b D c)
    Γ ⊢[PRAAx] digitMatches Y Z B p K := by
  intro p B P Y Z
  apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  let p' := modp (Syn.shift t); let D' := Syn.shift D; let c' := Syn.shift c
  have hg : Δ ⊢[PRAAx] app divides (five p' (Syn.shift f) (Syn.shift a) D' c') ≐ one := by
    simpa only [Δ,p',D',c',modp,Syn.shift,subDiv,PTm.subst_succ,PTm.subst_zero,one] using (Order.shift_eq hitG).wk
  have hh : Δ ⊢[PRAAx] app divides (five p' (Syn.shift e) (Syn.shift b) D' c') ≐ one := by
    simpa only [Δ,p',D',c',modp,Syn.shift,subDiv,PTm.subst_succ,PTm.subst_zero,one] using (Order.shift_eq hitH).wk
  have pbs : Δ ⊢[PRAAx] le p' (succ (Syn.shift s)) := by simpa [Δ,p',modp,Syn.shift] using (Order.shift_le pb).wk
  have bws : Δ ⊢[PRAAx] le (num 4) (succ (Syn.shift s)) := by simpa [Δ,Syn.shift] using (Order.shift_le bw).wk
  have sw : Δ ⊢[PRAAx] lt (Syn.shift K*p'*p') (succ (Syn.shift s)) := by simpa [Δ,p',modp,Syn.shift] using (Order.shift_lt wide).wk
  have idk : Δ ⊢[PRAAx] lt D' (Syn.shift K) := (Order.shift_lt dk).wk
  have ij : Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) := Prf.hyp0
  have yy := atMarked hg pbs bws sw idk ij
  have zz := atMarked hh pbs bws sw idk ij
  simpa only [Y,Z,P,p,B,p',D',c',modp,Syn.shift,subQuotient,Δ,subst_promote,PTm.subst_mul,PTm.subst_monus,PTm.subst_succ] using yy.eqTrans zz.eqSymm

#print axioms markedBalance
end GRHPort.CarryBudget

namespace GRHPort.CarryBudget
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open GRHPort.Kronecker GRHPort.PacketKronecker GRHPort.PolynomialMasks GRHPort.Scan GRHPort.Horner
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
set_option maxRecDepth 28000
set_option maxHeartbeats 6500000
variable {n : Nat} {Γ : List (Fm PTm n)}

def markedBody (t D c f a e b x y : PTm n) : Fm PTm n :=
  let p := modp t; let K := horizon D; let B := succ (price K p+num 4)
  let G := promote p f a B K; let H := promote p e b B K
  let u := narrow x p B (succ D); let v := narrow y p B (succ D)
  (app divides (five p f a D c) ≐ one) ⟶ (app divides (five p e b D c) ≐ one) ⟶
    digitMatches (u*G+v*H) one B p K ⟶
    (app divides (five p e b (monus D f) (quotientWord p f a D c)) ≐ one)

theorem markedTransfer (t D c f a e b x y : PTm n) : Γ ⊢[PRAAx] markedBody t D c f a e b x y := by
  let p := modp t; let K := horizon D; let J := height D
  let s := price K p+num 4; let B := succ s
  let u := narrow x p B (succ D); let v := narrow y p B (succ D)
  let G := promote p f a B K; let H := promote p e b B K
  let d := monus D f; let r := quotientWord p f a D c
  let h := monus D e; let w := quotientWord p e b D c
  let R := promote p d r B K; let W := promote p h w B K
  apply Prf.impI; apply Prf.impI; apply Prf.impI
  let Δ := digitMatches (u*G+v*H) one B p K::(app divides (five p e b D c) ≐ one)::(app divides (five p f a D c) ≐ one)::Γ
  have gh : Δ ⊢[PRAAx] app divides (five p f a D c) ≐ one := Prf.hyp0.wk.wk
  have hh : Δ ⊢[PRAAx] app divides (five p e b D c) ≐ one := Prf.hyp1
  have em := (divideElim _ _ _ _ _ hh).andE₁
  have fm := (divideElim _ _ _ _ _ gh).andE₁
  let E := K*p*p; let F := K*p*(K*p)
  have fee : Δ ⊢[PRAAx] lt (price K p) B := lt_succ_of_le (le_add_right _ _)
  have bw4 : Δ ⊢[PRAAx] le (num 4) B := le_trans (le_add_left _ _) (le_succ_self s)
  have w2 : Δ ⊢[PRAAx] le two B := le_trans (show Δ ⊢[PRAAx] le two (num 4) from le_of_eq_add (d:=two) (by ipra_ring)) bw4
  have pb : Δ ⊢[PRAAx] le p B := le_of_lt <| lt_of_le_of_lt
    (le_of_eq_add (d:=(E+E)+(F+F+F)+p*(F+F+F)) (by dsimp [price,E,F]; ipra_ring)) fee
  have wide : Δ ⊢[PRAAx] lt E B := lt_of_le_of_lt
    (le_of_eq_add (d:=p+E+(F+F+F)+p*(F+F+F)) (by dsimp [price,E,F]; ipra_ring)) fee
  have mk : Δ ⊢[PRAAx] lt D K := lt_succ_of_le (le_add_right _ _)
  have jk : Δ ⊢[PRAAx] le (succ J) K := succ_le_succ (le_add_left J D)
  have fit : Δ ⊢[PRAAx] lt (e+J) K := lt_succ_of_le (add_le_add_right J em)
  have dJ : Δ ⊢[PRAAx] le d J := le_trans (monus_le_self _ _) (le_of_eq_add (d:=succ (succ D)) (by dsimp [J,height]; ipra_ring))
  have up {a b : PTm n} (ab : Δ ⊢[PRAAx] le a b) : Δ ⊢[PRAAx] le (pw B a) (pw B b) :=
    pw_le_pw_exp (succ_le_succ (zero_le s)) ab
  have plainSz (x : PTm n) : Δ ⊢[PRAAx] lt (narrow x p B (succ D)) (pw B (succ D)) := GRHPort.PackRows.wordBound _ _ _ _
  have gs := monicSize (a:=a) pb (lt_of_le_of_lt fm mk) fm
  have hs := monicSize (a:=b) pb (lt_of_le_of_lt em mk) em
  have rs := monicSize (a:=r) pb (lt_of_le_of_lt (monus_le_self D f) mk) (monus_le_self D f)
  have ws := monicSize (a:=w) pb (lt_of_le_of_lt (monus_le_self D e) mk) (monus_le_self D e)
  have zT := twoProducts w2 (plainSz x) ws (plainSz y) rs
  have zA := lt_of_lt_of_le (twoProducts w2 (plainSz x) gs (plainSz y) hs) (up jk)
  have zY := lt_of_lt_of_le (oneProduct gs rs) (up (le_trans (le_succ_self J) jk))
  have zZ := lt_of_lt_of_le (oneProduct hs ws) (up (le_trans (le_succ_self J) jk))
  have oneK := le_trans (succ_le_succ (zero_le D)) mk
  have z1 : Δ ⊢[PRAAx] lt one (pw B K) :=
    lt_of_lt_of_le w2 (le_congr (LeanProofs.IPRA.pw_one B) (.eqRefl _) (up oneK))
  have mcap (e a : PTm n) := monicCap e a K pb
  have check := commonGuards u v G H R W s t K fee (plainCap x D K pb) (plainCap y D K pb)
    (mcap f a) (mcap e b) (mcap d r) (mcap h w)
  exact CertifiedTransfer.bezoutDivides u v G W s t e b d J r K pb dJ fit wide zT Prf.hyp0
    (markedBalance gh hh pb bw4 wide mk) zA z1 zY zZ check.andE₁ check.andE₂

abbrev markedMatrix : Fm PTm 9 := markedBody (var 0) (var 1) (var 2) (var 3)
  (var 4) (var 5) (var 6) (var 7) (var 8)

theorem markedTransferClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9 markedMatrix := by
  apply closeUniv
  exact markedTransfer _ _ _ _ _ _ _ _ _

#print axioms markedTransferClosed
end GRHPort.CarryBudget
