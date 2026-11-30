import ExactWindow

namespace GRHPort.SieveAssembly
open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage RiemannIPRA
open GRHPort.Scan GRHPort.Compiler GRHPort.StockFermat
set_option maxRecDepth 48000
set_option maxHeartbeats 9000000
variable {n : Nat} {Γ : List (Fm PTm n)}

abbrev quart (v : PTm n) := v*v*v*v
abbrev sq (v : PTm n) := v*v
abbrev ylog (x : PTm n) := app logCode (fun _ => x)
abbrev ell (X : PTm n) := succ (ylog X)
abbrev cost (m : PTm n) := (num 1000*quart (succ m))*num 4
abbrev scale (m L : PTm n) := quart (succ m)*(L*L)
private theorem fourth (v : PTm n) : Γ ⊢[PRAAx] pw v (num 4) ≐ quart v := by
  refine (pw_succ v (num 3)).eqTrans ((congrMul (pw_succ v (num 2)) (.eqRefl _)).eqTrans ?_)
  refine (congrMul (congrMul (pw_succ v one) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  exact congrMul (congrMul (congrMul (pw_one v) (.eqRefl _)) (.eqRefl _)) (.eqRefl _)

private theorem exact_allowance (m y : PTm n) : Γ ⊢[PRAAx]
    allowTm m y ≐ cost m * sq (ell (two*y)) := by
  let env := three m zero y
  have b0 : reads (ctx := ["d","H","n"]) (Γ := Γ) (powE (v "d"+1) 4) env (quart (succ m)) :=
    (call2 powR ((exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)
      (numRead 4 _)).eqTrans ((powersAgree _ _).eqTrans (fourth _))
  have b1 : reads (ctx := ["d","H","n"]) (Γ := Γ) (powE (v "H"+2) 2) env (num 4) :=
    (call2 powR ((exprAdd (PRA.proj 1 _) (numRead 2 _)).eqTrans (zero_add _))
      (numRead 2 _)).eqTrans ((powersAgree _ _).eqTrans (pw_numeral 2 2))
  let v := ell (two*y)
  have arg : reads (ctx := ["d","H","n"]) (Γ := Γ) (1+call logCode [2*PacketLanguage.v "n"]) env v :=
    (exprAdd (numRead 1 _) (call1 logCode (exprMul (numRead 2 _) (PRA.proj 2 _)))).eqTrans (by change Γ ⊢[PRAAx] one + ylog (two*y) ≐ succ (ylog (two*y)); ipra_ring)
  have b2 : reads (ctx := ["d","H","n"]) (Γ := Γ) (powE (1+call logCode [2*PacketLanguage.v "n"]) 2)
      env (sq v) :=
    (call2 powR arg (numRead 2 _)).eqTrans ((powersAgree _ _).eqTrans ((pw_succ v one).eqTrans
      (congrMul (pw_one _) (.eqRefl _))))
  exact exprMul (exprMul (exprMul (numRead 1000 _) b0) b1) b2

/-- Add two root-scale comparisons with their full cross term. -/
theorem squareSum {u v y a b : PTm n}
    (u0 : Γ ⊢[PRAAx] le (sq u) (y*sq a)) (v0 : Γ ⊢[PRAAx] le (sq v) (y*sq b)) :
    Γ ⊢[PRAAx] le (sq (u+v)) (y*sq (a+b)) := by
  have cross : Γ ⊢[PRAAx] le (u*v) (y*a*b) := by
    apply Common.le_of_sq_le
    exact le_congr (by dsimp [sq]; ipra_ring) (by dsimp [sq]; ipra_ring) (Common.mul_le_mul u0 v0)
  have sum := Common.add_le_add (Common.add_le_add u0 (Common.add_le_add cross cross)) v0
  exact le_congr (by dsimp [sq]; ipra_ring) (by dsimp [sq]; ipra_ring) sum

/-- If b<=a, the actual dyadic gap is <=a. -/
theorem gapOfMonotone {a b : PTm n} (h : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] le (gapTm a b) a := by
  refine .orE (le_total a (b+b)) ?_ ?_
  · exact le_congr (add_eq_of_left_zero Prf.hyp0).eqSymm (.eqRefl _)
      (Order.monus_le_of_le_add (Common.add_le_add h.wk h.wk))
  · exact le_congr (add_eq_of_right_zero Prf.hyp0).eqSymm (.eqRefl _) (Common.monus_le_self _ _)

private theorem growth (v w : PTm n) (pw1 : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] le v (v*w) := le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left v pw1)

private theorem scaleDom (m l : PTm n) : Γ ⊢[PRAAx] le (m*succ l) (scale m (succ l)) := by
  let z := succ m
  have z1 : Γ ⊢[PRAAx] le one z := Common.succ_le_succ (zero_le _)
  have m4 := le_trans (le_succ_self m) (le_trans (growth z z z1) (le_trans (growth (z*z) z z1) (growth (z*z*z) z z1)))
  exact Common.mul_le_mul m4 (growth _ _ (Common.succ_le_succ (zero_le _)))

theorem sieveSquare {m y τ l : PTm n} (guard : Γ ⊢[PRAAx]
    le (τ*τ*y) (sq (num 111*scale m (succ l)))) :
    let L := succ l; let F := scale m L; let H := isqrt (two*y)
    Γ ⊢[PRAAx] le (sq (num 36*y*τ + m*H*L)) (y*sq (num 4000*F)) := by
  intro L F H
  have first : Γ ⊢[PRAAx] le (sq (num 36*y*τ)) (y*sq (num 3996*F)) := by
    apply le_congr _ _ (mul_le_mul_right ((num 36*num 36)*y) guard)
    · dsimp [sq]; ipra_ring
    · dsimp [F,L,sq]; ipra_ring
  have lo := isqrt_le (Γ:=Γ) (two*y)
  have dom := scaleDom (Γ:=Γ) m l
  have sec : Γ ⊢[PRAAx] le (sq (m*H*L)) (y*sq (two*F)) := by
    have rhs := Common.mul_le_mul lo (Common.mul_le_mul dom dom)
    refine le_trans (le_congr (by dsimp [sq,H,L]; ipra_ring) (Prf.eqRefl _) rhs) ?_
    exact le_of_eq_add (d:=two*y*F*F) (by dsimp [sq,F,L]; ipra_ring)
  have add := squareSum first sec
  have uv : Γ ⊢[PRAAx] le (num 3996*F+two*F) (num 4000*F) :=
    le_of_eq_add (d:=two*F) (by ipra_ring)
  exact le_trans add (mul_le_mul_left y (Common.mul_le_mul uv uv))

abbrev bitCap (m y τ : PTm n) := num 36*y*τ + m*isqrt (two*y)*ell (two*y)
abbrev test (m y τ : PTm n) := le (τ*τ*y) (sq (num 111*scale m (ell (two*y))))

theorem sieveReceiver (d t τ : PTm n)
    (mono : Γ ⊢[PRAAx] le (loTm d t) (hiTm d t))
    (bit : Γ ⊢[PRAAx] le (hiTm d t) (bitCap (degreeTm d) (cutoffTm t) τ))
    (guard : Γ ⊢[PRAAx] test (degreeTm d) (cutoffTm t) τ) :
    Γ ⊢[PRAAx] app excess (five d zero zero one t) ≐ zero := by
  let m := degreeTm d; let y := cutoffTm t; let L := ell (two*y)
  have bd := le_trans (gapOfMonotone mono) bit
  have adjust : Γ ⊢[PRAAx] num 4000*scale m L ≐ budgetTm d t :=
    (by dsimp [cost,scale,sq,m,L]; ipra_ring :
      Γ ⊢[PRAAx] num 4000*scale m L ≐ cost m*sq (ell (two*y))).eqTrans (exact_allowance m y).eqSymm
  have budget := le_congr (.eqRefl _) (congrMul (.eqRefl y) (congrMul adjust adjust)) (sieveSquare guard)
  exact (readExcess _ _).eqTrans (le_trans (Common.mul_le_mul bd bd) budget)

abbrev matrix : Fm PTm 3 :=
  let d := var 0; let t := var 1; let τ := var 2
  le (loTm d t) (hiTm d t) ⟶ le (hiTm d t) (bitCap (degreeTm d) (cutoffTm t) τ) ⟶
    test (degreeTm d) (cutoffTm t) τ ⟶ (app excess (five d zero zero one t) ≐ zero)

theorem sieveReceiverClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 matrix :=
  closeUniv 3 (.impI (.impI (.impI (sieveReceiver _ _ _ Prf.hyp0.wk.wk Prf.hyp1 Prf.hyp0))))


abbrev seventh (z : PTm n) := quart z*z*z*z
abbrev conductor (m y L : PTm n) :=
  le (num 4*y) ((num 111*num 111)*seventh (succ m)*quart L)

theorem conductorTest {m y L τ : PTm n} (tau : Γ ⊢[PRAAx] le (τ*τ) (num 4*m))
    (cond : Γ ⊢[PRAAx] conductor m y L) :
    Γ ⊢[PRAAx] le (τ*τ*y) (sq (num 111*scale m L)) := by
  have head := mul_le_mul_right y tau
  have inc := mul_le_mul_right y (mul_le_mul_left (num 4) (le_succ_self (Γ:=Γ) m))
  have mul := mul_le_mul_right (succ m) cond
  exact le_trans (le_trans head inc)
    (le_congr (by ipra_ring) (by dsimp [sq,scale,seventh,quart]; ipra_ring) mul)

abbrev conductorMatrix : Fm PTm 3 :=
  let d := var 0; let t := var 1; let τ := var 2
  let m := degreeTm d; let y := cutoffTm t
  le (loTm d t) (hiTm d t) ⟶ le (hiTm d t) (bitCap m y τ) ⟶
  le (τ*τ) (num 4*m) ⟶ conductor m y (ell (two*y)) ⟶ app excess (five d zero zero one t) ≐ zero

theorem conductorReceiverClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 conductorMatrix := by
  apply closeUniv
  apply Prf.impI; apply Prf.impI; apply Prf.impI; apply Prf.impI
  exact sieveReceiver _ _ _ Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk (conductorTest Prf.hyp1 Prf.hyp0)

#print axioms conductorReceiverClosed
#print axioms squareSum
#print axioms gapOfMonotone
#print axioms sieveSquare
#print axioms sieveReceiverClosed
end GRHPort.SieveAssembly
