import PacketKronecker

namespace GRHPort.MonicSupport
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open GRHPort.Kronecker
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

private theorem widthMono {x s k j : PTm n} (w : Γ ⊢[PRAAx] lt x (pw (succ s) k))
    (kj : Γ ⊢[PRAAx] le k j) : Γ ⊢[PRAAx] lt x (pw (succ s) j) :=
  lt_of_lt_of_le w (pw_le_pw_exp (succ_le_succ (zero_le _)) kj)

theorem digitAbove {x s t j : PTm n} (w : Γ ⊢[PRAAx] lt x (pw (succ s) (succ t)))
    (ij : Γ ⊢[PRAAx] lt t j) : Γ ⊢[PRAAx] dig x (succ s) j ≐ zero :=
  (congrAp2 remF (div_mod_of_lt (pos_pw (succ_pos s) j) (widthMono w ij)).andE₁ (.eqRefl _)).eqTrans (rem_zero _)

private theorem early {i e t : PTm n} (ie : Γ ⊢[PRAAx] lt i e) :
    Γ ⊢[PRAAx] lt t (monus (e+t) i) := by
  let d := monus e (succ i)
  have shape : Γ ⊢[PRAAx] e+t ≐ i+(succ t+d) :=
    (congrAdd (eq_add_of_le ie) (.eqRefl _)).eqTrans (by dsimp [d]; ipra_ring)
  exact le_congr (.eqRefl _) (monus_of_eq shape).eqSymm (le_add_right _ _)

private theorem below {x y s e t : PTm n} (w : Γ ⊢[PRAAx] lt y (pw (succ s) (succ t))) :
    Γ ⊢[PRAAx] convolution x y (succ s) (e+t) e ≐ zero := by
  let P : Fm PTm (n+1) := convolution (Syn.shift x) (Syn.shift y) (succ (Syn.shift s))
    (Syn.shift e+Syn.shift t) (var 0) ≐ zero
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst e) := by
    apply qfIndUpTo e (P:=P) trivial
    · simp only [P,Fm.subst_eq,subst_convolution,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact sum_zero _ _
    · simp only [P,Fm.subst_eq,subst_convolution,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      let Δ := lt (var 0) (Syn.shift e)::P::Γ.map Fm.shift
      have w' : Δ ⊢[PRAAx] lt (Syn.shift y) (pw (succ (Syn.shift s)) (succ (Syn.shift t))) := by
        simpa [Syn.shift,pw] using (Order.shift_lt w).wk.wk
      have dt := digitAbove w' (early (t:=Syn.shift t) (show Δ ⊢[PRAAx] lt (var 0) (Syn.shift e) from Prf.hyp0))
      exact (rowStep _ _ _ _ _).eqTrans ((congrAdd Prf.hyp1 ((congrMul (.eqRefl _) dt).eqTrans (mul_zero _))).eqTrans (zero_add _))
  simpa only [P,Fm.subst_eq,subst_convolution,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using result

private theorem cIndex {x y B j k l : PTm n} (eq : Γ ⊢[PRAAx] k ≐ l) :
    Γ ⊢[PRAAx] convolution x y B j k ≐ convolution x y B j l := congrAp2 _ eq (.eqRefl _)

private theorem after {x y s e t : PTm n} (w : Γ ⊢[PRAAx] lt x (pw (succ s) (succ e))) :
    Γ ⊢[PRAAx] convolution x y (succ s) (e+t) (succ e+t) ≐ convolution x y (succ s) (e+t) (succ e) := by
  let P : Fm PTm (n+1) := convolution (Syn.shift x) (Syn.shift y) (succ (Syn.shift s))
    (Syn.shift e+Syn.shift t) (succ (Syn.shift e)+var 0) ≐ convolution (Syn.shift x) (Syn.shift y) (succ (Syn.shift s))
    (Syn.shift e+Syn.shift t) (succ (Syn.shift e))
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst t) := by
    apply qfIndUpTo t (P:=P) trivial
    · simp only [P,Fm.subst_eq,subst_convolution,PTm.subst_add,PTm.subst_succ,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact cIndex (add_zero _)
    · simp only [P,Fm.subst_eq,subst_convolution,PTm.subst_add,PTm.subst_succ,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      let Δ := lt (var 0) (Syn.shift t)::P::Γ.map Fm.shift
      have w' : Δ ⊢[PRAAx] lt (Syn.shift x) (pw (succ (Syn.shift s)) (succ (Syn.shift e))) := by
        simpa [Syn.shift,pw] using (Order.shift_lt w).wk.wk
      have dz := digitAbove w' (le_add_right (Γ:=Δ) (succ (Syn.shift e)) (var 0))
      exact (cIndex (add_succ _ _)).eqTrans ((rowStep _ _ _ _ _).eqTrans ((congrAdd (.eqRefl _)
        ((congrMul dz (.eqRefl _)).eqTrans (zero_mul _))).eqTrans ((add_zero _).eqTrans Prf.hyp1)))
  simpa only [P,Fm.subst_eq,subst_convolution,PTm.subst_add,PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using result

private theorem dIndex {x B k l : PTm n} (eq : Γ ⊢[PRAAx] k ≐ l) :
    Γ ⊢[PRAAx] dig x B k ≐ dig x B l :=
  congrAp2 remF (congrAp2 quoF (.eqRefl _) (congrAp2 powF eq (.eqRefl _))) (.eqRefl _)

theorem topColumn {x y s e t : PTm n} (hx : Γ ⊢[PRAAx] lt x (pw (succ s) (succ e)))
    (hy : Γ ⊢[PRAAx] lt y (pw (succ s) (succ t)))
    (monic : Γ ⊢[PRAAx] dig x (succ s) e ≐ one) :
    Γ ⊢[PRAAx] convolution x y (succ s) (e+t) (succ (e+t)) ≐ dig y (succ s) t := by
  have endrow := (congrMul monic (dIndex (x:=y) (B:=succ s) (add_monus' t e))).eqTrans (one_mul _)
  exact (cIndex (succ_add e t).eqSymm).eqTrans ((after hx).eqTrans ((rowStep _ _ _ _ _).eqTrans
    ((congrAdd (below hy) endrow).eqTrans (zero_add _))))

private theorem subPower {m : Nat} (σ : Fin n → PTm m) (B k : PTm n) :
    Syn.subst σ (pw B k) = pw (Syn.subst σ B) (Syn.subst σ k) := subst_ap2 _ _ _ _

theorem widthDrop {y s k : PTm n} (size : Γ ⊢[PRAAx] lt y (pw (succ s) (succ k)))
    (dz : Γ ⊢[PRAAx] dig y (succ s) k ≐ zero) : Γ ⊢[PRAAx] lt y (pw (succ s) k) := by
  let B := succ s
  let D := pw B k
  have low := quo_lt_of_lt_mul (pos_pw (succ_pos s) k) (lt_congr (.eqRefl _) (pw_succ _ _) size)
  have qz := (div_mod_of_lt (x:=hi y B k) (.eqRefl B) low).andE₂.eqSymm.eqTrans dz
  have de := (div_mod_at (Γ:=Γ) (x:=y) (pos_pw (succ_pos s) k)).andE₁
  have yl := de.eqTrans ((congrAdd ((congrMul (.eqRefl _) qz).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans (zero_add _))
  exact lt_congr yl.eqSymm (.eqRefl _) (div_mod_at (x:=y) (pos_pw (succ_pos s) k)).andE₂

theorem ceilingShrink {x B K k M : PTm n} (cap : Γ ⊢[PRAAx] excess x B K M ≐ zero)
    (len : Γ ⊢[PRAAx] le k K) : Γ ⊢[PRAAx] excess x B k M ≐ zero := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  have cap' : (lt (var 0) (Syn.shift k)::Γ.map Fm.shift) ⊢[PRAAx]
      excess (Syn.shift x) (Syn.shift B) (Syn.shift K) (Syn.shift M) ≐ zero := by
    simpa [Syn.shift] using (Order.shift_eq cap).wk
  exact ceilingAt cap' (lt_of_lt_of_le Prf.hyp0 (Order.shift_le len).wk)

theorem observed {x y s v e k K : PTm n} (hx : Γ ⊢[PRAAx] lt x (pw (succ s) (succ e)))
    (hy : Γ ⊢[PRAAx] lt y (pw (succ s) (succ k))) (monic : Γ ⊢[PRAAx] dig x (succ s) e ≐ one)
    (cx : Γ ⊢[PRAAx] excess x (succ s) K v ≐ zero)
    (cy : Γ ⊢[PRAAx] excess y (succ s) K v ≐ zero)
    (wide : Γ ⊢[PRAAx] lt (K*v*v) (succ s)) (jK : Γ ⊢[PRAAx] lt (e+k) K) :
    Γ ⊢[PRAAx] dig y (succ s) k ≐ rem (dig (x*y) (succ s) (e+k)) (succ v) := by
  have kr := lt_of_le_of_lt (le_add_left k e) jK
  have sm := succ_le_succ (ceilingAt cy kr)
  have budget := lt_of_le_of_lt (mul_le_mul_right v (mul_le_mul_right v jK)) wide
  have eq := (wideProductColumn (ceilingShrink cx jK) (ceilingShrink cy jK) budget).eqTrans
    (topColumn hx hy monic)
  exact (div_mod_of_lt (.eqRefl (succ v)) sm).andE₂.eqSymm.eqTrans (congrAp2 remF eq.eqSymm (.eqRefl _))

/-- All output columns strictly above degree e+h, parametrized by their offset.
    K is the number of columns with width certificates. -/
def upperRows (x y s v e h l K : PTm n) : Fm PTm n :=
  let k := succ (Syn.shift h+var 0)
  let j := Syn.shift e+k
  Fm.all (lt (var 0) (Syn.shift l) ⟶
    lt j (Syn.shift K) ⋏
    (rem (dig (Syn.shift x*Syn.shift y) (succ (Syn.shift s)) j) (succ (Syn.shift v)) ≐ zero))

theorem supportWidth {x y s v e h l K : PTm n}
    (hx : Γ ⊢[PRAAx] lt x (pw (succ s) (succ e)))
    (start : Γ ⊢[PRAAx] lt y (pw (succ s) (succ (h+l))))
    (monic : Γ ⊢[PRAAx] dig x (succ s) e ≐ one)
    (cx : Γ ⊢[PRAAx] excess x (succ s) K v ≐ zero)
    (cy : Γ ⊢[PRAAx] excess y (succ s) K v ≐ zero)
    (wide : Γ ⊢[PRAAx] lt (K*v*v) (succ s))
    (above : Γ ⊢[PRAAx] upperRows x y s v e h l K)
    : Γ ⊢[PRAAx] lt y (pw (succ s) (succ h)) := by
  let P : Fm PTm (n+1) := lt (Syn.shift y) (pw (succ (Syn.shift s)) (succ (Syn.shift h+var 0))) ⟶
    lt (Syn.shift y) (pw (succ (Syn.shift s)) (succ (Syn.shift h)))
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst l) := by
    apply qfIndUpTo l (P:=P) (And.intro (le_QF _ _) (le_QF _ _))
    · simp only [P,Fm.subst_imp,subst_lt,subPower,PTm.subst_add,PTm.subst_succ,Syn.subst_var,
        Syn.inst_zero,Syn.subst_inst_shift]
      apply Prf.impI
      exact lt_congr (.eqRefl _) (congrAp2 powF (congrSucc (add_zero h)) (.eqRefl _)) Prf.hyp0
    · simp only [P,Fm.subst_imp,subst_lt,subPower,PTm.subst_add,PTm.subst_succ,Syn.subst_var,
        Syn.repl_zero,subst_repl_shift]
      apply Prf.impI; apply Prf.impI
      let i : PTm (n+1) := var 0
      let H := Syn.shift h
      let E := Syn.shift e
      let B := succ (Syn.shift s)
      let Y := Syn.shift y
      let Δ := lt Y (pw B (succ (H+succ i))) :: lt i (Syn.shift l) :: P :: Γ.map Fm.shift
      have rows := Prf.impE (Γ:=Δ) above.allOpen.wk.wk.wk Prf.hyp1
      have hx' : Δ ⊢[PRAAx] lt (Syn.shift x) (pw B (succ E)) := by simpa [B,E,Syn.shift,pw] using (Order.shift_lt hx).wk.wk.wk
      have mo' : Δ ⊢[PRAAx] dig (Syn.shift x) B E ≐ one := by simpa [B,E,Syn.shift,one] using (Order.shift_eq monic).wk.wk.wk
      have cx' : Δ ⊢[PRAAx] excess (Syn.shift x) B (Syn.shift K) (Syn.shift v) ≐ zero := by simpa [B,Syn.shift] using (Order.shift_eq cx).wk.wk.wk
      have cy' : Δ ⊢[PRAAx] excess Y B (Syn.shift K) (Syn.shift v) ≐ zero := by simpa [B,Y,Syn.shift] using (Order.shift_eq cy).wk.wk.wk
      have wide' : Δ ⊢[PRAAx] lt (Syn.shift K*Syn.shift v*Syn.shift v) B := by simpa [B,Syn.shift] using (Order.shift_lt wide).wk.wk.wk
      have active := lt_congr (.eqRefl _) (congrAp2 powF (congrSucc (add_succ H i)) (.eqRefl _)) (show Δ ⊢[PRAAx] lt Y (pw B (succ (H+succ i))) from Prf.hyp0)
      have dz := (observed hx' active mo' cx' cy' wide' rows.andE₁).eqTrans rows.andE₂
      exact Prf.impE (show Δ ⊢[PRAAx] P from Prf.hyp0.wk.wk) (widthDrop active dz)
  simp only [P,Fm.subst_imp,subst_lt,subPower,PTm.subst_add,PTm.subst_succ,Syn.subst_var,
        Syn.inst_zero,Syn.subst_inst_shift] at result
  exact Prf.impE result start

theorem normalizeSupport {x y s v e h l K : PTm n}
    (hx : Γ ⊢[PRAAx] lt x (pw (succ s) (succ e)))
    (start : Γ ⊢[PRAAx] lt y (pw (succ s) (succ (h+l))))
    (monic : Γ ⊢[PRAAx] dig x (succ s) e ≐ one)
    (cx : Γ ⊢[PRAAx] excess x (succ s) K v ≐ zero)
    (cy : Γ ⊢[PRAAx] excess y (succ s) K v ≐ zero)
    (wide : Γ ⊢[PRAAx] lt (K*v*v) (succ s))
    (above : Γ ⊢[PRAAx] upperRows x y s v e h l K)
    (pivot : Γ ⊢[PRAAx] lt (e+h) K)
    (target : Γ ⊢[PRAAx] rem (dig (x*y) (succ s) (e+h)) (succ v) ≐ one) :
    Γ ⊢[PRAAx] (lt y (pw (succ s) (succ h)) ⋏ (dig y (succ s) h ≐ one)) := by
  have small := supportWidth hx start monic cx cy wide above
  exact .andI small ((observed hx small monic cx cy wide pivot).eqTrans target)

open GRHPort.PacketKronecker GRHPort.Horner GRHPort.Scan
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial

private theorem wideExt {x y s K : PTm n}
    (hx : Γ ⊢[PRAAx] lt x (pw (succ s) K)) (hy : Γ ⊢[PRAAx] lt y (pw (succ s) K))
    (cols : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift K) ⟶
      (dig (Syn.shift x) (succ (Syn.shift s)) (var 0) ≐ dig (Syn.shift y) (succ (Syn.shift s)) (var 0))) :
    Γ ⊢[PRAAx] x ≐ y := by
  apply GRHPort.RadixWords.wordExt _ _ _ _ hx hy; apply Prf.impI
  exact (GRHPort.RadixWords.coefficientDigit _ _ _ _ Prf.hyp0).eqTrans
    ((Prf.impE cols.wk Prf.hyp0).eqTrans (GRHPort.RadixWords.coefficientDigit _ _ _ _ Prf.hyp0).eqSymm)

private theorem promoteBound (p d a s K : PTm n) :
    Γ ⊢[PRAAx] lt (promote p d a (succ s) K) (pw (succ s) K) :=
  GRHPort.PackRows.wordBound _ _ _ _

private theorem coeffIndex {p d w i j : PTm n} (eq : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] C p d w i ≐ C p d w j := by
  apply congrApp; intro z; fin_cases z <;> first | exact eq | exact .eqRefl _

/-- Padding a promoted monic beyond its leading coefficient preserves the word. -/
theorem padding {t s e a K : PTm n} (bw : Γ ⊢[PRAAx] le (succ (succ t)) (succ s))
    (fits : Γ ⊢[PRAAx] lt e K) : Γ ⊢[PRAAx]
      promote (succ (succ t)) e a (succ s) K ≐ promote (succ (succ t)) e a (succ s) (succ e) := by
  let x := promote (succ (succ t)) e a (succ s) K
  let y := promote (succ (succ t)) e a (succ s) (succ e)
  apply wideExt (promoteBound _ _ _ _ _) (widthMono (promoteBound _ _ _ _ _) fits)
  apply Prf.impI
  let i : PTm (n+1) := var 0
  let E := Syn.shift e; let B := succ (Syn.shift s); let T := Syn.shift t
  let A := Syn.shift a; let p := succ (succ T)
  let Δ := lt i (Syn.shift K)::Γ.map Fm.shift
  have bw' : Δ ⊢[PRAAx] le p B := by simpa [B,p,T,Syn.shift] using (Order.shift_le bw).wk
  have rd := promoteDigit (e:=E) (a:=A) (show Δ ⊢[PRAAx] lt i (Syn.shift K) from Prf.hyp0) bw'
  have eq : Δ ⊢[PRAAx] C p E A i ≐ dig (promote p E A B (succ E)) B i := by
    refine .orE (lt_or_le E i) ?_ ?_
    · exact (coefficientAbove _ _ _ _ Prf.hyp0).eqTrans (digitAbove (promoteBound _ _ _ _ _) Prf.hyp0).eqSymm
    · exact (promoteDigit (a:=A) (lt_succ_of_le Prf.hyp0) bw'.wk).eqSymm
  simpa [x,y,E,B,T,A,p,i,Δ,Syn.shift] using rd.eqTrans eq

private theorem narrowSub {m : Nat} (σ : Fin n → PTm m) (x B p h : PTm n) :
    Syn.subst σ (narrow x B p h) = narrow (Syn.subst σ x) (Syn.subst σ B) (Syn.subst σ p) (Syn.subst σ h) := by
  simp [narrow,GRHPort.PackRows.subst_pack]

/-- Convert the normalized wide cofactor to the packet's monic coefficient word. -/
theorem repackNormalized {y t s h K : PTm n} (bw : Γ ⊢[PRAAx] le (succ (succ t)) (succ s))
    (fits : Γ ⊢[PRAAx] lt h K)
    (size : Γ ⊢[PRAAx] lt y (pw (succ s) (succ h))) (lc : Γ ⊢[PRAAx] dig y (succ s) h ≐ one)
    (cap : Γ ⊢[PRAAx] excess y (succ s) K (succ t) ≐ zero) :
    Γ ⊢[PRAAx] promote (succ (succ t)) h (narrow y (succ s) (succ (succ t)) h) (succ s) K ≐ y := by
  apply wideExt (promoteBound _ _ _ _ _) (widthMono size fits)
  apply Prf.impI
  let i : PTm (n+1) := var 0
  let H := Syn.shift h; let Y := Syn.shift y; let T := Syn.shift t
  let B := succ (Syn.shift s); let p := succ (succ T); let q := narrow Y B p H
  let Δ := lt i (Syn.shift K)::Γ.map Fm.shift
  have jj : Δ ⊢[PRAAx] lt i (Syn.shift K) := Prf.hyp0
  have bw' : Δ ⊢[PRAAx] le p B := by simpa [B,p,T,Syn.shift] using (Order.shift_le bw).wk
  have cf : Δ ⊢[PRAAx] excess Y B (Syn.shift K) (succ T) ≐ zero := by simpa [B,Y,T,Syn.shift] using (Order.shift_eq cap).wk
  have size' : Δ ⊢[PRAAx] lt Y (pw B (succ H)) := by simpa [B,Y,H,Syn.shift,pw] using (Order.shift_lt size).wk
  have lc' : Δ ⊢[PRAAx] dig Y B H ≐ one := by simpa [Y,B,H,Syn.shift,one] using (Order.shift_eq lc).wk
  have sm := succ_le_succ (ceilingAt cf jj)
  have coeff : Δ ⊢[PRAAx] C p H q i ≐ dig Y B i := by
    refine .orE (lt_or_le i H) ?_ ?_
    · exact (narrowCoefficient Prf.hyp0).eqTrans (div_mod_of_lt (.eqRefl p) sm.wk).andE₂
    · refine .orE (lt_or_eq_of_le (show le H i::Δ ⊢[PRAAx] le H i from Prf.hyp0)) ?_ ?_
      · exact (coefficientAbove _ _ _ _ Prf.hyp0).eqTrans (digitAbove size'.wk.wk Prf.hyp0).eqSymm
      · exact (coeffIndex Prf.hyp0.eqSymm).eqTrans ((coefficientLeading _ _ _).eqTrans
          (lc'.eqSymm.wk.wk.eqTrans (dIndex Prf.hyp0)))
  have eq := (promoteDigit (e:=H) (a:=q) jj bw').eqTrans coeff
  simpa [H,Y,B,p,q,i,T,Δ,Syn.shift,narrowSub] using eq

#print axioms supportWidth
#print axioms topColumn
#print axioms normalizeSupport
#print axioms padding
#print axioms repackNormalized
end GRHPort.MonicSupport
