import ResidualDivisor

namespace GRHPort.CertifiedTransfer
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.Scan GRHPort.Kronecker GRHPort.Horner GRHPort.PacketKronecker GRHPort.ResidualDivisor
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev pOf (t : PTm n) := succ (succ t)

private theorem coefficientSmall (t e a i : PTm n) : Γ ⊢[PRAAx] lt (C (pOf t) e a i) (pOf t) := by
  let p := pOf t
  refine .orE (lt_or_le i e) ?_ ?_
  · exact lt_congr (GRHPort.RadixWords.coefficientDigit (succ t) i e a Prf.hyp0).eqSymm (.eqRefl _) (div_mod _ (succ t)).andE₂
  · refine .orE (lt_or_eq_of_le (Prf.hyp0 : le e i::Γ ⊢[PRAAx] le e i)) ?_ ?_
    · exact lt_congr (coefficientAbove _ _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (Order.zero_lt_of_eq_succ (.eqRefl p))
    · have eq : ((e ≐ i)::le e i::Γ) ⊢[PRAAx] C p e a i ≐ C p e a e := by
        apply congrApp; intro z; fin_cases z <;> first | exact Prf.hyp0.eqSymm | exact .eqRefl _
      exact lt_congr (eq.eqTrans (coefficientLeading _ _ _)).eqSymm (.eqRefl _) (succ_le_succ (succ_le_succ (zero_le _)))

private theorem monicCeiling {t s e a K : PTm n} (bw : Γ ⊢[PRAAx] le (pOf t) (succ s)) :
    Γ ⊢[PRAAx] excess (promote (pOf t) e a (succ s) K) (succ s) K (succ t) ≐ zero := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift K)::Γ.map Fm.shift
  have bw' : Δ ⊢[PRAAx] le (pOf (Syn.shift t)) (succ (Syn.shift s)) := by simpa [pOf,Syn.shift] using (Order.shift_le bw).wk
  have eq := promoteDigit (e:=Syn.shift e) (a:=Syn.shift a) (show Δ ⊢[PRAAx] lt i (Syn.shift K) from Prf.hyp0) bw'
  have le := le_of_lt_succ (lt_congr eq.eqSymm (.eqRefl _) (coefficientSmall _ _ _ _))
  simpa [pOf,i,Δ,Syn.shift] using le

private theorem reducedCeiling (t s T K : PTm n) :
    Γ ⊢[PRAAx] excess (slices remF T (succ s) (pOf t) K) (succ s) K (succ t) ≐ zero := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  have eq := reducedDigit (Syn.shift T) (Syn.shift s) (succ (Syn.shift t)) (var 0) (Syn.shift K)
    (show Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) from Prf.hyp0)
  have le := le_of_lt_succ (lt_congr eq.eqSymm (.eqRefl _) (div_mod _ _).andE₂)
  simpa [Δ,pOf,Syn.shift] using le

private theorem reducedLe (T s t K : PTm n) :
    Γ ⊢[PRAAx] le (slices remF T (succ s) (pOf t) K) T := by
  have identity := euclideanPrefix (Γ:=Γ) T s (succ t) K
  have lowLe : Γ ⊢[PRAAx] le (low T (succ s) K) T :=
    le_congr (.eqRefl _) (div_mod_at (x:=T) (pos_pw (succ_pos s) K)).andE₁.eqSymm (le_add_left _ _)
  exact le_trans (le_congr (.eqRefl _) identity.eqSymm (le_add_right _ _)) lowLe

private theorem rawMatching {z t s d w K : PTm n} (bw : Γ ⊢[PRAAx] le (pOf t) (succ s))
    (mt : Γ ⊢[PRAAx] digitMatches z (promote (pOf t) d w (succ s) K) (succ s) (pOf t) K) :
    Γ ⊢[PRAAx] rawRows z (succ s) (pOf t) d w K := by
  apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift K)::Γ.map Fm.shift
  let p := pOf (Syn.shift t)
  have bw' : Δ ⊢[PRAAx] le p (succ (Syn.shift s)) := by simpa [p,pOf,Syn.shift] using (Order.shift_le bw).wk
  have col := promoteDigit (e:=Syn.shift d) (a:=Syn.shift w) (show Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) from Prf.hyp0) bw'
  have eq := (congrAp2 remF col (.eqRefl p)).eqTrans (div_mod_of_lt (.eqRefl p) (coefficientSmall _ _ _ _)).andE₂
  have raw := Prf.impE (Γ:=Δ) mt.allOpen.wk Prf.hyp0
  simp only [Syn.shift,subst_promote,pOf,PTm.subst_succ] at raw
  simpa [p,pOf,Δ,Syn.shift] using raw.eqTrans eq

/-- Matching a packed reduced cofactor product with the actual promoted residual
    is enough to return the literal mask. No degree test e<=d and no independently
    supplied leading or support certificate for the cofactor is required. -/
theorem canonicalDivides {T t s e a d J w K : PTm n} (bw : Γ ⊢[PRAAx] le (pOf t) (succ s)) :
    let p := pOf t; let B := succ s
    let H := promote p e a B K; let R := promote p d w B K
    let C := slices remF T B p K
    (Γ ⊢[PRAAx] le d J) →
    (Γ ⊢[PRAAx] lt (e+J) K) →
    (Γ ⊢[PRAAx] lt T (pw B (succ J))) →
    (Γ ⊢[PRAAx] lt (K*p*p) B) →
    (Γ ⊢[PRAAx] digitMatches (H*C) R B p K) →
    (Γ ⊢[PRAAx] app divides (five p e a d w) ≐ one) := by
  intro p B H R C dJ fit size wide mt
  exact arbitraryDegree bw dJ fit (lt_of_le_of_lt (reducedLe _ _ _ _) size)
    (monicCeiling bw) (reducedCeiling _ _ _ _) wide (rawMatching bw mt)

private theorem upShift {m : Nat} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift x) = Syn.shift (Syn.subst σ x) := by simp [Syn.subst_shift,Syn.shift_subst]
private theorem matchSub {m : Nat} (σ : Fin n → PTm m) (x y B p K : PTm n) :
    (digitMatches x y B p K).subst σ = digitMatches (Syn.subst σ x) (Syn.subst σ y)
      (Syn.subst σ B) (Syn.subst σ p) (Syn.subst σ K) := by simp [digitMatches,upShift,rem]
private theorem guardSub {m : Nat} (σ : Fin n → PTm m) (x y p B K : PTm n) :
    (guard x y p B K).subst σ = guard (Syn.subst σ x) (Syn.subst σ y)
      (Syn.subst σ p) (Syn.subst σ B) (Syn.subst σ K) := by simp [Kronecker.guard,upShift]

private theorem shorten {x y p B K j : PTm n} (G : Γ ⊢[PRAAx] guard x y p B K) (len : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] guard x y p B (succ j) := by
  apply Prf.allI; apply Prf.impI; apply Prf.impE G.allOpen.wk
  exact le_trans Prf.hyp0 (Order.shift_le len).wk

/-- Apply the packed transfer identity to every column under a single pair of
    whole-word carry guards, retaining the exact coefficientwise divisibility data. -/
theorem sweep (u v g H R w s t K : PTm n) :
    let B := succ s; let p := succ t; let Q := fun z : PTm n => slices quoF z B p K
    let A := u*g+v*H; let Y := g*R; let Z := H*w; let T := u*w+v*R
    let C := slices remF T B p K
    (Γ ⊢[PRAAx] digitMatches A one B p K) →
    (Γ ⊢[PRAAx] digitMatches Y Z B p K) →
    (Γ ⊢[PRAAx] lt A (pw B K)) → (Γ ⊢[PRAAx] lt one (pw B K)) →
    (Γ ⊢[PRAAx] lt Y (pw B K)) → (Γ ⊢[PRAAx] lt Z (pw B K)) → (Γ ⊢[PRAAx] lt T (pw B K)) →
    (Γ ⊢[PRAAx] guard (H*C) (H*Q T+u*Q Y+Q one*R) p B K) →
    (Γ ⊢[PRAAx] guard R (Q A*R+u*Q Z) p B K) →
    (Γ ⊢[PRAAx] digitMatches (H*C) R B p K) := by
  intro B p Q A Y Z T C mb mr ab ob yb zb tb lg rg
  apply Prf.allI; apply Prf.impI
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift K)::Γ.map Fm.shift
  have bound : Δ ⊢[PRAAx] lt i (Syn.shift K) := Prf.hyp0
  have left : Δ ⊢[PRAAx] guard (Syn.shift (H*C)) (Syn.shift (H*Q T+u*Q Y+Q one*R))
      (Syn.shift p) (Syn.shift B) (Syn.shift K) := by simpa only [Fm.shift,guardSub,Syn.shift] using lg.shift.wk
  have right : Δ ⊢[PRAAx] guard (Syn.shift R) (Syn.shift (Q A*R+u*Q Z))
      (Syn.shift p) (Syn.shift B) (Syn.shift K) := by simpa only [Fm.shift,guardSub,Syn.shift] using rg.shift.wk
  simp only [Syn.shift,C,T,B,p,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,subst_slices]
  apply transferCanonical (Syn.shift u) (Syn.shift v) (Syn.shift g) (Syn.shift H) (Syn.shift R) (Syn.shift w)
    (Syn.shift s) (Syn.shift t) (Syn.shift K) i
  · simpa [Δ,i,Fm.shift,matchSub,Syn.shift,A,B,p,one] using mb.shift.wk (ψ:=lt i (Syn.shift K))
  · simpa [Δ,i,Fm.shift,matchSub,Syn.shift,Y,Z,B,p] using mr.shift.wk (ψ:=lt i (Syn.shift K))
  · simpa [Δ,i,A,B,pw,Syn.shift] using (Order.shift_lt ab).wk (ψ:=lt i (Syn.shift K))
  · simpa [Δ,i,one,B,pw,Syn.shift] using (Order.shift_lt ob).wk (ψ:=lt i (Syn.shift K))
  · simpa [Δ,i,Y,B,pw,Syn.shift] using (Order.shift_lt yb).wk (ψ:=lt i (Syn.shift K))
  · simpa [Δ,i,Z,B,pw,Syn.shift] using (Order.shift_lt zb).wk (ψ:=lt i (Syn.shift K))
  · simpa [Δ,i,T,B,pw,Syn.shift] using (Order.shift_lt tb).wk (ψ:=lt i (Syn.shift K))
  · simpa [Δ,i,A,Y,Z,T,C,Q,B,p,Syn.shift,one] using shorten left bound
  · simpa [Δ,i,A,Y,Z,T,C,Q,B,p,Syn.shift,one] using shorten right bound


/-- End-to-end signed Bezout transfer.  The target is the literal source mask
    on the residual word b, and no residual-degree comparison is a premise. -/
theorem bezoutDivides (u v g w s t e a d J b K : PTm n)
    (bw : Γ ⊢[PRAAx] le (pOf t) (succ s)) :
    let B := succ s; let p := pOf t
    let H := promote p e a B K; let R := promote p d b B K
    let Q := fun z : PTm n => slices quoF z B p K
    let A := u*g+v*H; let Y := g*R; let Z := H*w; let T := u*w+v*R
    let C := slices remF T B p K
    (Γ ⊢[PRAAx] le d J) → (Γ ⊢[PRAAx] lt (e+J) K) → (Γ ⊢[PRAAx] lt (K*p*p) B) →
    (Γ ⊢[PRAAx] lt T (pw B (succ J))) →
    (Γ ⊢[PRAAx] digitMatches A one B p K) → (Γ ⊢[PRAAx] digitMatches Y Z B p K) →
    (Γ ⊢[PRAAx] lt A (pw B K)) → (Γ ⊢[PRAAx] lt one (pw B K)) →
    (Γ ⊢[PRAAx] lt Y (pw B K)) → (Γ ⊢[PRAAx] lt Z (pw B K)) →
    (Γ ⊢[PRAAx] guard (H*C) (H*Q T+u*Q Y+Q one*R) p B K) →
    (Γ ⊢[PRAAx] guard R (Q A*R+u*Q Z) p B K) →
    (Γ ⊢[PRAAx] app divides (five p e a d b) ≐ one) := by
  intro B p H R Q A Y Z T C dJ fit wide size mb mr xA x1 xY xZ left right
  have kj : Γ ⊢[PRAAx] lt J K := lt_of_le_of_lt (le_add_left J e) fit
  have tK := lt_of_lt_of_le size (pw_le_pw_exp (succ_le_succ (zero_le s)) kj)
  exact canonicalDivides bw dJ fit size wide (sweep u v g H R w s (succ t) K mb mr xA x1 xY xZ tK left right)

private abbrev canonSentence : Fm PTm 9 :=
  let T := var 0; let t := var 1; let s := var 2; let e := var 3; let a := var 4
  let d := var 5; let J := var 6; let w := var 7; let K := var 8
  let B := succ s; let p := pOf t; let H := promote p e a B K; let R := promote p d w B K
  let C := slices remF T B p K
  le p B ⟶ le d J ⟶ lt (e+J) K ⟶ lt T (pw B (succ J)) ⟶ lt (K*p*p) B ⟶
    digitMatches (H*C) R B p K ⟶ app divides (five p e a d w) ≐ one

theorem canonicalClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9 canonSentence := by
  apply closeUniv
  apply Prf.impI; apply Prf.impI; apply Prf.impI; apply Prf.impI; apply Prf.impI; apply Prf.impI
  exact canonicalDivides Prf.hyp0.wk.wk.wk.wk.wk Prf.hyp0.wk.wk.wk.wk Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp1 Prf.hyp0

#print axioms bezoutDivides
#print axioms canonicalDivides
#print axioms canonicalClosed
#print axioms sweep
end GRHPort.CertifiedTransfer
