import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.LinearCombination

namespace GRHPort.Kronecker
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

def hi (x B j : PTm n) := quo x (pw B j)
ipra_subst hi
def dig (x B j : PTm n) := rem (hi x B j) B
ipra_subst dig

theorem hiZero (x B : PTm n) : Γ ⊢[PRAAx] hi x B zero ≐ x :=
  (congrAp2 quoF (.eqRefl x) (pw_zero B)).eqTrans
    (div_mod_unique_at (d:=one) (c:=zero) (x:=x) (q:=x) (r:=zero)
      (.eqRefl _) ((add_zero _).eqTrans (one_mul _)).eqSymm (le_refl _)).andE₁

theorem hiStep (x s j : PTm n) : Γ ⊢[PRAAx]
    hi x (succ s) (succ j) ≐ quo (hi x (succ s) j) (succ s) :=
  (congrAp2 quoF (.eqRefl _) (pw_succ _ _)).eqTrans
    (div_mod_mul (x:=x) (pos_pw (succ_pos s) j) (.eqRefl (succ s))).andE₁

private theorem linearStep (x y c s : PTm n)
    (small : Γ ⊢[PRAAx] lt (rem x (succ s) + c * rem y (succ s)) (succ s)) :
    Γ ⊢[PRAAx] ((quo (x+c*y) (succ s) ≐ quo x (succ s)+c*quo y (succ s)) ⋏
      (rem (x+c*y) (succ s) ≐ rem x (succ s)+c*rem y (succ s))) := by
  apply div_mod_unique _ small
  ipra_lc natEq (div_mod (Γ:=Γ) x s).andE₁ + 𝔞 c * natEq (div_mod (Γ:=Γ) y s).andE₁

/-- The caller supplies an object universal statement about the digits through N-1. -/
def guard (x y c B N : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    lt (dig (Syn.shift x) (Syn.shift B) (var 0) +
      Syn.shift c * dig (Syn.shift y) (Syn.shift B) (var 0)) (Syn.shift B))

theorem guardAt {x y c B N j : PTm n} (ok : Γ ⊢[PRAAx] guard x y c B N)
    (bound : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (dig x B j+c*dig y B j) B := by
  have atj := ok.allE j
  simp only [guard, Fm.subst_imp, subst_lt, subst_dig, PTm.subst_add, PTm.subst_mul,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at atj
  exact .impE atj bound

private theorem advance {x y c s j : PTm n}
    (ih : Γ ⊢[PRAAx] hi (x+c*y) (succ s) j ≐ hi x (succ s) j + c*hi y (succ s) j)
    (small : Γ ⊢[PRAAx] lt (dig x (succ s) j+c*dig y (succ s) j) (succ s)) :
    Γ ⊢[PRAAx] hi (x+c*y) (succ s) (succ j) ≐
      hi x (succ s) (succ j)+c*hi y (succ s) (succ j) := by
  let b := succ s
  have l := linearStep (hi x b j) (hi y b j) c s small
  exact (hiStep _ _ _).eqTrans ((congrAp2 quoF ih (.eqRefl _)).eqTrans (l.andE₁.eqTrans
    (congrAdd (hiStep x s j).eqSymm (congrMul (.eqRefl c) (hiStep y s j).eqSymm))))

theorem carryFreeHigh {x y c s N : PTm n} (ok : Γ ⊢[PRAAx] guard x y c (succ s) N) :
    Γ ⊢[PRAAx] hi (x+c*y) (succ s) N ≐ hi x (succ s) N + c*hi y (succ s) N := by
  let P : Fm PTm (n+1) :=
    hi (Syn.shift x + Syn.shift c * Syn.shift y) (succ (Syn.shift s)) (var 0) ≐
    hi (Syn.shift x) (succ (Syn.shift s)) (var 0) +
      Syn.shift c * hi (Syn.shift y) (succ (Syn.shift s)) (var 0)
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    apply qfIndUpTo N (P:=P) trivial
    · simp only [P,Fm.subst_eq,subst_hi,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact (hiZero _ _).eqTrans (congrAdd (hiZero _ _).eqSymm (congrMul (.eqRefl _) (hiZero _ _).eqSymm))
    · simp only [P,Fm.subst_eq,subst_hi,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      apply advance Prf.hyp1
      have row := Prf.impE (Γ:=lt (var 0) (Syn.shift N)::P::Γ.map Fm.shift) ok.allOpen.wk.wk Prf.hyp0
      simpa [P, Syn.shift] using row
  simpa only [P,Fm.subst_eq,subst_hi,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using result

theorem carryFreeDigit {x y c s j : PTm n} (ok : Γ ⊢[PRAAx] guard x y c (succ s) (succ j)) :
    Γ ⊢[PRAAx] dig (x+c*y) (succ s) j ≐ dig x (succ s) j + c*dig y (succ s) j := by
  have pre : Γ ⊢[PRAAx] guard x y c (succ s) j := by
    apply Prf.allI; apply Prf.impI
    apply Prf.impE ok.allOpen.wk
    have e : Syn.shift (succ j) = succ (Syn.shift j) := by simp [Syn.shift]
    rw [e]; exact le_trans Prf.hyp0 (le_succ_self _)
  have h := carryFreeHigh pre
  exact (congrAp2 remF h (.eqRefl _)).eqTrans
    (linearStep _ _ _ _ (guardAt ok (le_refl (succ j)))).andE₂

theorem transferIdentity {u v g h r w p e dm dp : PTm n}
    (bez : Γ ⊢[PRAAx] u*g+v*h ≐ one+p*e)
    (res : Γ ⊢[PRAAx] g*r+p*dm ≐ h*w+p*dp) :
    Γ ⊢[PRAAx] h*(u*w+v*r)+p*(u*dp) ≐ r+p*(e*r+u*dm) := by
  ipra_lc 𝔞 r * natEq bez - 𝔞 u * natEq res

/-- Exact equality of the residues of two digits follows from the two packed
    natural identities and carry guards at every position through j. -/
theorem transferColumn {u v g h r w t e dm dp s j : PTm n}
    (bez : Γ ⊢[PRAAx] u*g+v*h ≐ one+succ t*e)
    (res : Γ ⊢[PRAAx] g*r+succ t*dm ≐ h*w+succ t*dp)
    (left : Γ ⊢[PRAAx] guard (h*(u*w+v*r)) (u*dp) (succ t) (succ s) (succ j))
    (right : Γ ⊢[PRAAx] guard r (e*r+u*dm) (succ t) (succ s) (succ j)) :
    Γ ⊢[PRAAx] rem (dig (h*(u*w+v*r)) (succ s) j) (succ t) ≐ rem (dig r (succ s) j) (succ t) := by
  have transfer := transferIdentity bez res
  have deq := (carryFreeDigit left).eqSymm.eqTrans <|
    (congrAp2 remF (congrAp2 quoF transfer (.eqRefl _)) (.eqRefl _)).eqTrans (carryFreeDigit right)
  exact (div_mod_add_mul (Γ:=Γ) (x:=dig (h*(u*w+v*r)) (succ s) j)
     (k:=dig (u*dp) (succ s) j) (.eqRefl (succ t))).andE₂.eqSymm.eqTrans <|
    (congrAp2 remF deq (.eqRefl _)).eqTrans (div_mod_add_mul (.eqRefl (succ t))).andE₂


def low (x B k : PTm n) := rem x (pw B k)
ipra_subst low

private theorem lowZero (x B : PTm n) : Γ ⊢[PRAAx] low x B zero ≐ zero :=
  (congrAp2 remF (.eqRefl x) (pw_zero B)).eqTrans
    (div_mod_unique_at (d:=one) (c:=zero) (x:=x) (q:=x) (r:=zero)
      (.eqRefl _) ((add_zero _).eqTrans (one_mul _)).eqSymm (le_refl _)).andE₂

private theorem lowStep (x s i : PTm n) : Γ ⊢[PRAAx]
    low x (succ s) (succ i) ≐ low x (succ s) i + dig x (succ s) i*pw (succ s) i :=
  (congrAp2 remF (.eqRefl _) (pw_succ _ _)).eqTrans
    ((div_mod_mul (x:=x) (pos_pw (succ_pos s) i) (.eqRefl (succ s))).andE₂.eqTrans (by dsimp only [low,dig,hi]; ipra_ring))

theorem shiftDigit {s i j y : PTm n} (inside : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] dig (pw (succ s) i*y) (succ s) j ≐ dig y (succ s) (monus j i) := by
  let B := succ s
  have powerSplit := (congrAp2 powF (eq_add_of_le inside) (Prf.eqRefl B)).eqTrans (pw_add _ _ _)
  exact congrAp2 remF ((congrAp2 quoF (.eqRefl _) powerSplit).eqTrans
    (quo_mul_mul (pos_pw (succ_pos s) _) (pos_pw (succ_pos s) i))) (.eqRefl _)

private theorem digitPlus (x k s j : PTm n) : Γ ⊢[PRAAx]
    dig (x+pw (succ s) (succ j)*k) (succ s) j ≐ dig x (succ s) j := by
  let B := succ s
  have forme : Γ ⊢[PRAAx] x+pw B (succ j)*k ≐ x+pw B j*(B*k) :=
    congrAdd (.eqRefl _) ((congrMul (pw_succ _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _))
  exact (congrAp2 remF ((congrAp2 quoF forme (.eqRefl _)).eqTrans
    (div_mod_add_mul (pos_pw (succ_pos s) j)).andE₁) (.eqRefl _)).eqTrans
    (div_mod_add_mul (.eqRefl B)).andE₂

theorem truncatedProduct (x y s j : PTm n) : Γ ⊢[PRAAx]
    dig (x*y) (succ s) j ≐ dig (low x (succ s) (succ j)*y) (succ s) j := by
  let B := succ s
  let H := hi x B (succ j)
  let L := low x B (succ j)
  have split := (div_mod_at (x:=x) (Γ:=Γ) (pos_pw (succ_pos s) (succ j))).andE₁
  have f : Γ ⊢[PRAAx] x*y ≐ L*y+pw B (succ j)*(H*y) :=
    (congrMul split (.eqRefl y)).eqTrans (by dsimp [L,H,hi,low]; ipra_ring)
  exact (congrAp2 remF (congrAp2 quoF f (.eqRefl _)) (.eqRefl _)).eqTrans (digitPlus _ _ _ _)

private abbrev data4 (a b c d : PTm n) := pairT (pairT a b) (pairT c d)
private abbrev row : PTm 2 :=
    let params := var 1
    let i := var 0
    let x := fstT (fstT params)
    let y := sndT (fstT params)
    let B := fstT (sndT params)
    let j := sndT (sndT params)
    dig x B i * dig y B (monus j i)

def convolution (x y B j k : PTm n) := ap2 (sumF row) k (data4 x y B j)
ipra_subst convolution

theorem rowStep (x y B j k : PTm n) : Γ ⊢[PRAAx]
    convolution x y B j (succ k) ≐ convolution x y B j k+
      dig x B k*dig y B (monus j k) := by
  refine (sum_succ' row k _).eqTrans (congrAdd (.eqRefl _) ?_)
  simp only [inst2,row,PTm.subst_mul,subst_dig,subst_fstT,subst_sndT,PTm.subst_monus,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  have a := fst_pair (Γ:=Γ) (pairT x y) (pairT B j)
  have b := snd_pair (Γ:=Γ) (pairT x y) (pairT B j)
  have xb := (congrFst a).eqTrans (fst_pair x y)
  have yb := (congrSnd a).eqTrans (snd_pair x y)
  have bb := (congrFst b).eqTrans (fst_pair B j)
  have jb := (congrSnd b).eqTrans (snd_pair B j)
  refine congrMul (congrAp2 remF (congrAp2 quoF xb (congrAp2 powF (.eqRefl _) bb)) bb) ?_
  exact congrAp2 remF (congrAp2 quoF yb (congrAp2 powF (congrMonus jb (.eqRefl _)) bb)) bb

def productGuard (x y B j : PTm n) : Fm PTm n :=
  Fm.all (le (var 0) (Syn.shift j) ⟶ guard
    (low (Syn.shift x) (Syn.shift B) (var 0) * Syn.shift y)
    (pw (Syn.shift B) (var 0) * Syn.shift y) (dig (Syn.shift x) (Syn.shift B) (var 0))
    (Syn.shift B) (succ (Syn.shift j)))

private theorem appendProduct (x y s i : PTm n) : Γ ⊢[PRAAx]
    low x (succ s) (succ i)*y ≐ low x (succ s) i*y+dig x (succ s) i*(pw (succ s) i*y) :=
  (congrMul (lowStep x s i) (.eqRefl _)).eqTrans (by ipra_ring)

private theorem advanceProduct {x y s i j : PTm n}
    (idx : Γ ⊢[PRAAx] le i j)
    (safe : Γ ⊢[PRAAx] guard (low x (succ s) i*y) (pw (succ s) i*y)
      (dig x (succ s) i) (succ s) (succ j))
    (ih : Γ ⊢[PRAAx] dig (low x (succ s) i*y) (succ s) j ≐ convolution x y (succ s) j i) :
    Γ ⊢[PRAAx] dig (low x (succ s) (succ i)*y) (succ s) j ≐ convolution x y (succ s) j (succ i) := by
  have changeWord := congrAp2 (Γ:=Γ) remF (congrAp2 quoF (appendProduct x y s i) (Prf.eqRefl (pw (succ s) j))) (Prf.eqRefl (succ s))
  exact changeWord.eqTrans ((carryFreeDigit safe).eqTrans
    ((congrAdd ih (congrMul (.eqRefl _) (shiftDigit idx))).eqTrans (rowStep _ _ _ _ _).eqSymm))

/-- The grade j of ordinary integer multiplication is the raw polynomial
    convolution, provided each packed row operation is carry-free through j. -/
theorem productColumn {x y s j : PTm n} (safe : Γ ⊢[PRAAx] productGuard x y (succ s) j) :
    Γ ⊢[PRAAx] dig (x*y) (succ s) j ≐ convolution x y (succ s) j (succ j) := by
  let P : Fm PTm (n+1) :=
    dig (low (Syn.shift x) (succ (Syn.shift s)) (var 0)*Syn.shift y) (succ (Syn.shift s)) (Syn.shift j) ≐
      convolution (Syn.shift x) (Syn.shift y) (succ (Syn.shift s)) (Syn.shift j) (var 0)
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst (succ j)) := by
    apply qfIndUpTo (succ j) (P:=P) trivial
    · simp only [P,Fm.subst_eq,subst_low,subst_dig,subst_convolution,PTm.subst_mul,PTm.subst_succ,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      have z := (congrMul (Γ:=Γ) (lowZero x (succ s)) (Prf.eqRefl y)).eqTrans (zero_mul _)
      exact (congrAp2 remF ((congrAp2 quoF z (.eqRefl _)).eqTrans (quo_zero _)) (.eqRefl _)).eqTrans
        ((rem_zero _).eqTrans (sum_zero _ _).eqSymm)
    · simp only [P,Fm.subst_eq,subst_low,subst_dig,subst_convolution,PTm.subst_mul,PTm.subst_succ,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      have bound : (lt (var 0) (Syn.shift (succ j))::P::Γ.map Fm.shift) ⊢[PRAAx] le (var 0) (Syn.shift j) := by
        apply (succ_monus_succ _ _).eqSymm.eqTrans
        simpa [Syn.shift,lt,le] using (Prf.hyp0 :
          (lt (var 0) (Syn.shift (succ j))::P::Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift (succ j)))
      apply advanceProduct bound _ Prf.hyp1
      have h := Prf.impE safe.allOpen.wk.wk bound
      simpa [Syn.shift] using h
  apply (truncatedProduct x y s j).eqTrans
  simpa only [P,Fm.subst_eq,subst_low,subst_dig,subst_convolution,PTm.subst_mul,PTm.subst_succ,
     Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using result
#print axioms productColumn


/-- An equation expressing a bounded conjunction of upper digit bounds. -/
private abbrev disc : PTm 2 :=
  monus (dig (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (sndT (var 1))
def excess (x B N M : PTm n) := ap2 (sumF disc) N (pairT (pairT x B) M)
ipra_subst excess

private theorem excessRow (i x B M : PTm n) : Γ ⊢[PRAAx]
    inst2 disc i (pairT (pairT x B) M) ≐ monus (dig x B i) M := by
  simp only [inst2,disc,PTm.subst_monus,subst_dig,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  have base := fst_pair (Γ:=Γ) (pairT x B) M
  have xc := (congrFst base).eqTrans (fst_pair _ _)
  have bc := (congrSnd base).eqTrans (snd_pair _ _)
  exact congrMonus (congrAp2 remF (congrAp2 quoF xc (congrAp2 powF (.eqRefl i) bc)) bc) (snd_pair _ _)

theorem ceilingAt {x B N M j : PTm n} (cap : Γ ⊢[PRAAx] excess x B N M ≐ zero)
    (inside : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] le (dig x B j) M :=
  (excessRow _ _ _ _).eqSymm.eqTrans (sum_zero_elim disc cap inside)

theorem ceilingOfDigits {x B N M : PTm n}
    (caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (dig (Syn.shift x) (Syn.shift B) (var 0)) (Syn.shift M))) :
    Γ ⊢[PRAAx] excess x B N M ≐ zero := by
  apply sum_zero_of_bounded
  apply Prf.allI; apply Prf.impI
  simp only [Syn.shift, subst_pairT]
  exact (excessRow _ _ _ _).eqTrans (Prf.impE caps.allOpen.wk Prf.hyp0)

private theorem digCong {x y : PTm n} (B j : PTm n) (eq : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] dig x B j ≐ dig y B j := congrAp2 remF (congrAp2 quoF eq (.eqRefl _)) (.eqRefl _)
private theorem digZero (B j : PTm n) : Γ ⊢[PRAAx] dig zero B j ≐ zero :=
  (congrAp2 remF (quo_zero _) (.eqRefl _)).eqTrans (rem_zero _)

theorem shiftedCeiling {y s N M i j : PTm n} (cap : Γ ⊢[PRAAx] excess y (succ s) N M ≐ zero)
    (inside : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] le (dig (pw (succ s) i*y) (succ s) j) M := by
  let B := succ s
  refine .orE (lt_or_le j i) ?_ ?_
  · let Δ := lt j i :: Γ
    have split := (congrAp2 powF (eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] lt j i)) (Prf.eqRefl B)).eqTrans (pw_add _ _ _)
    let k := pw B (monus i (succ j))*y
    have shape : Δ ⊢[PRAAx] pw B i*y ≐ zero+pw B (succ j)*k :=
      (congrMul split (.eqRefl y)).eqTrans ((mul_assoc _ _ _).eqTrans (zero_add _).eqSymm)
    have z := (digCong B j shape).eqTrans ((digitPlus zero k s j).eqTrans (digZero _ _))
    exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr (shiftDigit Prf.hyp0).eqSymm (.eqRefl _) (ceilingAt cap.wk
      (lt_of_le_of_lt (monus_le_self j i) inside.wk))

private theorem termBudget {x y s N U V i l : PTm n}
    (ca : Γ ⊢[PRAAx] excess x (succ s) N U ≐ zero)
    (cb : Γ ⊢[PRAAx] excess y (succ s) N V ≐ zero)
    (old : Γ ⊢[PRAAx] excess (low x (succ s) i*y) (succ s) N (i*U*V) ≐ zero)
    (hin : Γ ⊢[PRAAx] lt i N) (lin : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] le (dig (low x (succ s) i*y) (succ s) l +
      dig x (succ s) i * dig (pw (succ s) i*y) (succ s) l) (succ i*U*V) := by
  have z := le_trans (mul_le_mul_right _ (ceilingAt ca hin)) (mul_le_mul_left U (shiftedCeiling (i:=i) cb lin))
  have budget := le_trans (add_le_add_right _ (ceilingAt old lin)) (add_le_add_left (i*U*V) z)
  exact le_congr (.eqRefl _) (by ipra_ring) budget

private theorem rowGuard {x y s N U V i : PTm n}
    (ca : Γ ⊢[PRAAx] excess x (succ s) N U ≐ zero)
    (cb : Γ ⊢[PRAAx] excess y (succ s) N V ≐ zero)
    (old : Γ ⊢[PRAAx] excess (low x (succ s) i*y) (succ s) N (i*U*V) ≐ zero)
    (hin : Γ ⊢[PRAAx] lt i N) (space : Γ ⊢[PRAAx] lt (N*U*V) (succ s)) :
    Γ ⊢[PRAAx] guard (low x (succ s) i*y) (pw (succ s) i*y) (dig x (succ s) i) (succ s) N := by
  apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift N)::Γ.map Fm.shift
  let I := Syn.shift i; let U' := Syn.shift U; let V' := Syn.shift V
  have hl : Δ ⊢[PRAAx] lt I (Syn.shift N) := (Order.shift_lt hin).wk
  have sz : Δ ⊢[PRAAx] lt (Syn.shift N*U'*V') (succ (Syn.shift s)) := by
    simpa [Δ,U',V',Syn.shift] using (Order.shift_lt space).wk (ψ:=lt (var 0) (Syn.shift N))
  have budget := termBudget (x:=Syn.shift x) (y:=Syn.shift y) (s:=Syn.shift s) (U:=U') (V:=V')
      (by simpa [U',Syn.shift] using (Order.shift_eq ca).wk)
      (by simpa [V',Syn.shift] using (Order.shift_eq cb).wk)
      (by simpa [I,U',V',Syn.shift] using (Order.shift_eq old).wk)
      hl (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N))
  have endB := lt_of_le_of_lt budget (lt_of_le_of_lt (mul_le_mul_right V' (mul_le_mul_right U' hl)) sz)
  simpa [Δ,I,U',V',pw,Syn.shift] using endB

private theorem shrinkGuard {x y c B N j : PTm n} (ok : Γ ⊢[PRAAx] guard x y c B N)
    (inside : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] guard x y c B (succ j) := by
  apply Prf.allI; apply Prf.impI; apply Prf.impE ok.allOpen.wk
  apply lt_of_lt_of_le Prf.hyp0
  exact (Order.shift_lt inside).wk

private theorem advanceCeiling {x y s N U V i : PTm n}
    (ca : Γ ⊢[PRAAx] excess x (succ s) N U ≐ zero)
    (cb : Γ ⊢[PRAAx] excess y (succ s) N V ≐ zero)
    (old : Γ ⊢[PRAAx] excess (low x (succ s) i*y) (succ s) N (i*U*V) ≐ zero)
    (hin : Γ ⊢[PRAAx] lt i N) (space : Γ ⊢[PRAAx] lt (N*U*V) (succ s)) :
    Γ ⊢[PRAAx] excess (low x (succ s) (succ i)*y) (succ s) N (succ i*U*V) ≐ zero := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift N)::Γ.map Fm.shift
  let I := Syn.shift i; let U' := Syn.shift U; let V' := Syn.shift V; let S := Syn.shift s
  let X := Syn.shift x; let Y := Syn.shift y; let N' := Syn.shift N
  have ia : Δ ⊢[PRAAx] excess X (succ S) N' U' ≐ zero := by simpa [X,S,N',U',Syn.shift] using (Order.shift_eq ca).wk
  have ib : Δ ⊢[PRAAx] excess Y (succ S) N' V' ≐ zero := by simpa [Y,S,N',V',Syn.shift] using (Order.shift_eq cb).wk
  have ih : Δ ⊢[PRAAx] excess (low X (succ S) I*Y) (succ S) N' (I*U'*V') ≐ zero := by
    simpa [X,Y,S,I,N',U',V',Syn.shift] using (Order.shift_eq old).wk
  have idx : Δ ⊢[PRAAx] lt I N' := (Order.shift_lt hin).wk
  have sp : Δ ⊢[PRAAx] lt (N'*U'*V') (succ S) := by simpa [N',U',V',S,Syn.shift] using (Order.shift_lt space).wk
  have jl : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  have dg := carryFreeDigit (shrinkGuard (rowGuard ia ib ih idx sp) jl)
  have bound := le_congr ((digCong _ (var 0) (appendProduct X Y S I)).eqTrans dg).eqSymm
    (Prf.eqRefl _) (termBudget ia ib ih idx jl)
  simpa [Δ,I,U',V',S,X,Y,N',Syn.shift] using bound

theorem partialCeiling {x y s N U V k : PTm n}
    (ca : Γ ⊢[PRAAx] excess x (succ s) N U ≐ zero)
    (cb : Γ ⊢[PRAAx] excess y (succ s) N V ≐ zero)
    (inside : Γ ⊢[PRAAx] le k N) (space : Γ ⊢[PRAAx] lt (N*U*V) (succ s)) :
    Γ ⊢[PRAAx] excess (low x (succ s) k*y) (succ s) N (k*U*V) ≐ zero := by
  let P : Fm PTm (n+1) := excess (low (Syn.shift x) (succ (Syn.shift s)) (var 0)*Syn.shift y)
    (succ (Syn.shift s)) (Syn.shift N) (var 0*Syn.shift U*Syn.shift V) ≐ zero
  have atK : Γ ⊢[PRAAx] P.subst (Syn.inst k) := by
    apply qfIndUpTo k (P:=P) trivial
    · simp only [P,Fm.subst_eq,subst_excess,subst_low,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,
          Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
      have z := (congrMul (Γ:=lt (var 0) (Syn.shift N)::Γ.map Fm.shift)
        (lowZero (Syn.shift x) (succ (Syn.shift s))) (Prf.eqRefl (Syn.shift y))).eqTrans (zero_mul _)
      have bz := le_congr ((digCong _ (var 0) z).eqTrans (digZero (succ (Syn.shift s)) (var 0))).eqSymm
         (Prf.eqRefl (zero*Syn.shift U*Syn.shift V)) (zero_le _)
      simpa [Syn.shift] using bz
    · simp only [P,Fm.subst_eq,subst_excess,subst_low,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      let Δ := lt (var 0) (Syn.shift k)::P::Γ.map Fm.shift
      have h : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := lt_of_lt_of_le Prf.hyp0 (Order.shift_le inside).wk.wk
      refine advanceCeiling (Γ:=Δ) ?_ ?_ Prf.hyp1 h ?_
      · simpa [Syn.shift] using (Order.shift_eq ca).wk.wk
      · simpa [Syn.shift] using (Order.shift_eq cb).wk.wk
      · simpa [Syn.shift] using (Order.shift_lt space).wk.wk
  simpa only [P,Fm.subst_eq,subst_excess,subst_low,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using atK

/-- Elementary input digit bounds and one scalar width inequality suffice for
    literal convolution at every variable position. -/
theorem wideProductColumn {x y s j U V : PTm n}
    (ca : Γ ⊢[PRAAx] excess x (succ s) (succ j) U ≐ zero)
    (cb : Γ ⊢[PRAAx] excess y (succ s) (succ j) V ≐ zero)
    (space : Γ ⊢[PRAAx] lt (succ j*U*V) (succ s)) :
    Γ ⊢[PRAAx] dig (x*y) (succ s) j ≐ convolution x y (succ s) j (succ j) := by
  apply productColumn; apply Prf.allI; apply Prf.impI
  let S := Syn.shift s; let J := Syn.shift j; let U' := Syn.shift U; let V' := Syn.shift V
  let X := Syn.shift x; let Y := Syn.shift y
  let Δ := le (var 0) J::Γ.map Fm.shift
  have ia : Δ ⊢[PRAAx] excess X (succ S) (succ J) U' ≐ zero := by simpa [X,S,J,U',Syn.shift] using (Order.shift_eq ca).wk
  have ib : Δ ⊢[PRAAx] excess Y (succ S) (succ J) V' ≐ zero := by simpa [Y,S,J,V',Syn.shift] using (Order.shift_eq cb).wk
  have sp : Δ ⊢[PRAAx] lt (succ J*U'*V') (succ S) := by simpa [J,U',V',S,Syn.shift] using (Order.shift_lt space).wk
  have bound : Δ ⊢[PRAAx] lt (var 0) (succ J) := lt_succ_of_le Prf.hyp0
  have raw := rowGuard ia ib (partialCeiling ia ib (le_of_lt bound) sp) bound sp
  simpa [Δ,X,Y,S,J,U',V',Syn.shift] using raw

#print axioms ceilingOfDigits
#print axioms partialCeiling
#print axioms wideProductColumn


private abbrev sliceBody (f : PR 2) : PTm 2 :=
  let x := fstT (fstT (var 1))
  let B := sndT (fstT (var 1))
  let p := sndT (var 1)
  ap2 f (dig x B (var 0)) p * pw B (var 0)

def slices (f : PR 2) (x B p k : PTm n) :=
  ap2 (sumF (sliceBody f)) k (pairT (pairT x B) p)
ipra_subst slices

private theorem nextSlice (f : PR 2) (x B p k : PTm n) : Γ ⊢[PRAAx]
    slices f x B p (succ k) ≐ slices f x B p k + ap2 f (dig x B k) p*pw B k := by
  refine (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) ?_)
  simp only [inst2,sliceBody,PTm.subst_mul,subst_ap2,pw,subst_dig,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  have a := fst_pair (Γ:=Γ) (pairT x B) p
  have xb := (congrFst a).eqTrans (fst_pair x B)
  have bb := (congrSnd a).eqTrans (snd_pair x B)
  exact congrMul (congrAp2 f
    (congrAp2 remF (congrAp2 quoF xb (congrAp2 powF (.eqRefl k) bb)) bb) (snd_pair _ _))
    (congrAp2 powF (.eqRefl k) bb)

private abbrev splitF : Fm PTm 4 :=
  let k := var 0
  let x := var 1
  let B := succ (var 2)
  let p := succ (var 3)
  low x B k ≐ slices remF x B p k + p*slices quoF x B p k

private theorem split0 : ([] : List (Fm PTm 4)) ⊢[PRAAx] splitF := by
  ipra_ind [splitF,subst_low,subst_slices]
  · exact (lowZero _ _).eqTrans
      (((congrAdd (sum_zero _ _) (congrMul (.eqRefl _) (sum_zero _ _))).eqTrans
       ((congrAdd (.eqRefl _) (mul_zero _)).eqTrans (add_zero _))).eqSymm)
  · let k : PTm 4 := var 0
    let x : PTm 4 := var 1
    let s : PTm 4 := var 2
    let t : PTm 4 := var 3
    let B := succ s
    let p := succ t
    refine (lowStep _ _ _).eqTrans ?_
    apply Prf.eqTrans _ (congrAdd (nextSlice remF x B p k) (congrMul (.eqRefl p) (nextSlice quoF x B p k))).eqSymm
    have digId := (div_mod (Γ:=[splitF]) (dig x B k) t).andE₁
    have prev : [splitF] ⊢[PRAAx] low x B k ≐ slices remF x B p k+p*slices quoF x B p k := Prf.hyp0
    exact (congrAdd prev (congrMul digId (.eqRefl (pw B k)))).eqTrans (by dsimp only [p,rem,quo]; ipra_ring)

theorem euclideanPrefix (x s t k : PTm n) : Γ ⊢[PRAAx]
    low x (succ s) k ≐ slices remF x (succ s) (succ t) k + succ t*slices quoF x (succ s) (succ t) k := by
  simpa [splitF] using inst (Γ:=Γ) split0 (![k,x,s,t] : Fin 4 → PTm n)

def digitMatches (x y B p K : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ (rem (dig (Syn.shift x) (Syn.shift B) (var 0)) (Syn.shift p) ≐
    rem (dig (Syn.shift y) (Syn.shift B) (var 0)) (Syn.shift p)))

private theorem matchingSlices {x y B p K : PTm n} (h : Γ ⊢[PRAAx] digitMatches x y B p K) :
    Γ ⊢[PRAAx] slices remF x B p K ≐ slices remF y B p K := by
  let P : Fm PTm (n+1) := slices remF (Syn.shift x) (Syn.shift B) (Syn.shift p) (var 0) ≐
      slices remF (Syn.shift y) (Syn.shift B) (Syn.shift p) (var 0)
  have res : Γ ⊢[PRAAx] P.subst (Syn.inst K) := by
    apply qfIndUpTo K (P:=P) trivial
    · simp only [P,Fm.subst_eq,subst_slices,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact (sum_zero _ _).eqTrans (sum_zero _ _).eqSymm
    · simp only [P,Fm.subst_eq,subst_slices,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      have point := Prf.impE (Γ:=lt (var 0) (Syn.shift K)::P::Γ.map Fm.shift) h.allOpen.wk.wk Prf.hyp0
      exact (nextSlice remF _ _ _ _).eqTrans ((congrAdd Prf.hyp1 (congrMul point (.eqRefl _))).eqTrans
        (nextSlice remF _ _ _ _).eqSymm)
  simpa only [P,Fm.subst_eq,subst_slices,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using res

/-- Construct the two nonnegative packed correction words directly from all
    the decoded congruences, using digitwise Euclidean quotients. -/
theorem liftBalance {x y s t K : PTm n}
    (h : Γ ⊢[PRAAx] digitMatches x y (succ s) (succ t) K)
    (sx : Γ ⊢[PRAAx] lt x (pw (succ s) K)) (sy : Γ ⊢[PRAAx] lt y (pw (succ s) K)) :
    Γ ⊢[PRAAx] x+succ t*slices quoF y (succ s) (succ t) K ≐
      y+succ t*slices quoF x (succ s) (succ t) K := by
  let B := succ s; let p := succ t
  have dx := (div_mod_of_lt (pos_pw (succ_pos s) K) sx).andE₂.eqSymm.eqTrans (euclideanPrefix x s t K)
  have dy := (div_mod_of_lt (pos_pw (succ_pos s) K) sy).andE₂.eqSymm.eqTrans (euclideanPrefix y s t K)
  have rr := matchingSlices h
  ipra_lc natEq dx - natEq dy + natEq rr

/-- The complete degree-independent product statement as an empty-context
    universal formula inside iPRA. -/
def wideMatrix : Fm PTm 6 :=
  let x := var 0; let y := var 1; let s := var 2
  let j := var 3; let U := var 4; let V := var 5; let B := succ s
  ((excess x B (succ j) U ≐ zero) ⋏ ((excess y B (succ j) V ≐ zero) ⋏ lt (succ j*U*V) B)) ⟶
    (dig (x*y) B j ≐ convolution x y B j (succ j))

theorem wideClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6 wideMatrix := by
  apply closeUniv; apply Prf.impI
  exact wideProductColumn Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂

#print axioms euclideanPrefix
#print axioms liftBalance
#print axioms wideClosed


/-- Simultaneously lift both input congruences, reduce the proposed quotient,
    and produce the output congruence at the requested grade. -/
theorem transferCanonical (u v g h r w s t K j : PTm n) :
    let B := succ s; let p := succ t
    let Q := fun z : PTm n => slices quoF z B p K
    let A := u*g+v*h; let Y := g*r; let Z := h*w; let T := u*w+v*r
    let C := slices remF T B p K
    let plusBill := h*Q T+u*Q Y+Q one*r
    let minusBill := Q A*r+u*Q Z
    (Γ ⊢[PRAAx] digitMatches A one B p K) →
    (Γ ⊢[PRAAx] digitMatches Y Z B p K) →
    (Γ ⊢[PRAAx] lt A (pw B K)) → (Γ ⊢[PRAAx] lt one (pw B K)) →
    (Γ ⊢[PRAAx] lt Y (pw B K)) → (Γ ⊢[PRAAx] lt Z (pw B K)) →
    (Γ ⊢[PRAAx] lt T (pw B K)) →
    (Γ ⊢[PRAAx] guard (h*C) plusBill p B (succ j)) →
    (Γ ⊢[PRAAx] guard r minusBill p B (succ j)) →
    (Γ ⊢[PRAAx] rem (dig (h*C) B j) p ≐ rem (dig r B j) p) := by
  intro B p Q A Y Z T C plusBill minusBill mb mr aBound oneBound yBound zBound tBound left right
  have bez := liftBalance mb aBound oneBound
  have residual := liftBalance mr yBound zBound
  have redT := (div_mod_of_lt (pos_pw (succ_pos s) K) tBound).andE₂.eqSymm.eqTrans (euclideanPrefix T s t K)
  have cleared : Γ ⊢[PRAAx] h*C+p*plusBill ≐ r+p*minusBill := by
    dsimp only [plusBill,minusBill,Q,A,Y,Z,C,T,p,B] at bez residual redT ⊢
    ipra_lc 𝔞 r * natEq bez - 𝔞 u * natEq residual - 𝔞 h * natEq redT
  have digitsEq := (carryFreeDigit left).eqSymm.eqTrans ((digCong B j cleared).eqTrans (carryFreeDigit right))
  exact (div_mod_add_mul (Γ:=Γ) (x:=dig (h*C) B j) (k:=dig plusBill B j) (.eqRefl p)).andE₂.eqSymm.eqTrans
    ((congrAp2 remF digitsEq (.eqRefl _)).eqTrans (div_mod_add_mul (.eqRefl p)).andE₂)
#print axioms transferCanonical


private def divisionOp : Bool → PR 2
  | false => remF
  | true => quoF

private theorem sliceSmall (choose : Bool) (x s t k : PTm n) :
    Γ ⊢[PRAAx] lt (ap2 (divisionOp choose) (dig x (succ s) k) (succ t)) (succ s) := by
  let d := dig x (succ s) k
  have small := (div_mod (Γ:=Γ) (hi x (succ s) k) s).andE₂
  apply lt_of_le_of_lt _ small
  cases choose with
  | true => exact quo_le_self (.eqRefl (succ t))
  | false =>
    have dec := (div_mod (Γ:=Γ) d t).andE₁
    exact le_congr (.eqRefl _) dec.eqSymm (le_add_left _ _)

private abbrev widthF (f : PR 2) : Fm PTm 4 :=
  let k := var 0; let x := var 1; let B := succ (var 2); let p := succ (var 3)
  lt (slices f x B p k) (pw B k)
private theorem width0 (choose : Bool) : ([] : List (Fm PTm 4)) ⊢[PRAAx] widthF (divisionOp choose) := by
  ipra_ind [widthF,lt,le,subst_slices,pw,subst_ap2]
  · exact lt_congr (sum_zero _ _).eqSymm (pw_zero _).eqSymm (le_refl _)
  · let k : PTm 4 := var 0; let x : PTm 4 := var 1; let s : PTm 4 := var 2; let t : PTm 4 := var 3
    let B := succ s; let p := succ t; let f := divisionOp choose
    have old : [widthF f] ⊢[PRAAx] lt (slices f x B p k) (pw B k) := Prf.hyp0
    exact lt_congr ((add_comm _ _).eqTrans (nextSlice f x B p k).eqSymm)
      ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm)
      (Order.mul_add_lt_mul (sliceSmall choose x s t k) old)

private theorem sliceWidth (choose : Bool) (x s t k : PTm n) : Γ ⊢[PRAAx]
    lt (slices (divisionOp choose) x (succ s) (succ t) k) (pw (succ s) k) := by
  simpa [widthF] using inst (Γ:=Γ) (width0 choose) (![k,x,s,t] : Fin 4 → PTm n)

private theorem sliceTop (choose : Bool) (x s t j : PTm n) :
    Γ ⊢[PRAAx] dig (slices (divisionOp choose) x (succ s) (succ t) (succ j)) (succ s) j ≐
      ap2 (divisionOp choose) (dig x (succ s) j) (succ t) := by
  let B := succ s; let p := succ t; let f := divisionOp choose
  have shape := (nextSlice (Γ:=Γ) f x B p j).eqTrans
    ((add_comm _ _).eqTrans (congrAdd (mul_comm _ _) (.eqRefl _)))
  have q := (div_mod_unique_at (pos_pw (succ_pos s) j) shape (sliceWidth choose x s t j)).andE₁
  exact (congrAp2 remF q (.eqRefl _)).eqTrans
    (div_mod_of_lt (.eqRefl B) (sliceSmall choose x s t j)).andE₂

private theorem higherTerm (f : PR 2) (x s t j l : PTm n) :
    Γ ⊢[PRAAx] dig (slices f x (succ s) (succ t) (succ (succ j+l))) (succ s) j ≐
      dig (slices f x (succ s) (succ t) (succ j+l)) (succ s) j := by
  let B := succ s; let p := succ t; let k := succ j+l
  let coeff := ap2 f (dig x B k) p
  let w := slices f x B p k
  have shape : Γ ⊢[PRAAx] slices f x B p (succ k) ≐ w + pw B (succ j)*(pw B l*coeff) :=
    (nextSlice f x B p k).eqTrans (congrAdd (.eqRefl _) ((congrMul (.eqRefl _) (pw_add _ _ _)).eqTrans (by ipra_ring)))
  exact (digCong B j shape).eqTrans (digitPlus _ _ _ _)

private abbrev readF (f : PR 2) : Fm PTm 5 :=
  let l := var 0; let j := var 1; let x := var 2; let B := succ (var 3); let p := succ (var 4)
  dig (slices f x B p (succ j+l)) B j ≐ ap2 f (dig x B j) p

private theorem read0 (choose : Bool) : ([] : List (Fm PTm 5)) ⊢[PRAAx] readF (divisionOp choose) := by
  ipra_ind [readF,subst_slices,subst_dig,subst_ap2]
  · apply Prf.eqTrans _ (sliceTop choose _ _ _ _)
    exact digCong _ _ (congrAp2 (sumF (sliceBody _)) (add_zero _) (.eqRefl _))
  · let l : PTm 5 := var 0; let j : PTm 5 := var 1; let x : PTm 5 := var 2
    let s : PTm 5 := var 3; let t : PTm 5 := var 4; let f := divisionOp choose
    exact (digCong _ _ (congrAp2 (sumF (sliceBody f)) (add_succ _ _) (.eqRefl _))).eqTrans
      ((higherTerm f x s t j l).eqTrans Prf.hyp0)

private theorem sliceRead (choose : Bool) (x s t j K : PTm n) (inside : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] dig (slices (divisionOp choose) x (succ s) (succ t) K) (succ s) j ≐
      ap2 (divisionOp choose) (dig x (succ s) j) (succ t) := by
  let f := divisionOp choose; let l := monus K (succ j)
  apply (digCong _ _ (congrAp2 (sumF (sliceBody f)) (eq_add_of_le inside) (Prf.eqRefl _))).eqTrans
  simpa [readF,slices,l,f] using inst (Γ:=Γ) (read0 choose) (![l,j,x,s,t] : Fin 5 → PTm n)

theorem reducedDigit (x s t j K : PTm n) (inside : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] dig (slices remF x (succ s) (succ t) K) (succ s) j ≐ rem (dig x (succ s) j) (succ t) :=
  sliceRead false x s t j K inside
theorem quotientDigit (x s t j K : PTm n) (inside : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] dig (slices quoF x (succ s) (succ t) K) (succ s) j ≐ quo (dig x (succ s) j) (succ t) :=
  sliceRead true x s t j K inside
#print axioms reducedDigit
#print axioms quotientDigit

#print axioms carryFreeHigh
#print axioms carryFreeDigit
#print axioms transferIdentity
#print axioms transferColumn
end GRHPort.Kronecker
