import IPRADerivations.DiophantineNumberTheory.FermatTwoSquares
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalSplitPrimeNorm

/-!
# Compute a split Gaussian root at the required numerical precision

Starting from a square root a of minus one modulo an odd prime p,
a * floor(p/2) inverts the initial derivative 2a modulo p.
The fixed positive correction a * floor(p/2) * (p-1) then raises the
precision of the natural Newton update by one at every step. The
recursion length is an object-language term. Use the existing bounded
seed search at split primes and take precisely the computed norm cutoff.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianSplitRootLift

open_ipra
open GaussianRationalSplitPrimeNorm (precision)
open GaussianRationalReciprocal (normNumerator)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_mul' dvd_add' dvd_trans')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2 rem_add_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (rt root_minus_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def polynomial (u : PTm n) : PTm n := u*u+one
private def correction (p a : PTm n) : PTm n := (a*half p)*pred p
private def advance (u c : PTm n) : PTm n := u+c*polynomial u
ipra_subst polynomial
ipra_subst correction [half]
ipra_subst advance

private def seedBody : PTm 1 := fstT (var 0)
private def advanceBody : PTm 3 := advance (var 1) (sndT (var 2))
private def liftF : PR 2 := rec2 seedBody advanceBody

/-- One original seed and one fixed correction are carried for the
whole variable-length lift. -/
def liftRoot (p a N : PTm n) : PTm n := ap2 liftF N (pairT a (correction p a))
ipra_subst liftRoot

private theorem lift_zero (p a : PTm n) : Γ ⊢[PRAAx] liftRoot p a zero ≐ a := by
  refine (rec2_zero (Γ := Γ) seedBody advanceBody _).eqTrans ?_
  simpa only [seedBody,subst_fstT,Syn.subst_var,Matrix.cons_val_zero] using fst_pair a (correction p a)

private theorem lift_succ (p a N : PTm n) :
    Γ ⊢[PRAAx] liftRoot p a (succ N) ≐ advance (liftRoot p a N) (correction p a) := by
  refine (rec2_succ (Γ := Γ) seedBody advanceBody N _).eqTrans ?_
  simp only [advanceBody,subst_advance,subst_sndT,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_congr (advance (var 0) (var 1) : PTm 2) with [.eqRefl (liftRoot p a N),snd_pair a (correction p a)]
    using [liftRoot,liftF,advanceBody]

private theorem inverse_at_seed (p a : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (ho : Γ ⊢[PRAAx] par p ≐ one) (h : Γ ⊢[PRAAx] dvd p (polynomial a)) :
    Γ ⊢[PRAAx] rem (two*a*(a*half p)) p ≐ rem one p := by
  let v := two*a*(a*half p)
  let q := quo (polynomial a) p
  have decomp := (half_par p).eqTrans (congrAdd (.eqRefl _) ho)
  have e : Γ ⊢[PRAAx] v + p*q ≐ one+p*(a*a) := by
    have hd := natEq (eq_of_dvd' hp h)
    have hpar := natEq decomp
    apply deriveNat
    simp only [v,q,polynomial,Q.mk_add,map_add,Q.mk_mul,map_mul,Q.mk_one,map_one] at hd hpar ⊢
    linear_combination -hd - (𝔞 a)^2 * hpar
  exact (Division.div_mod_add_mul (x := v) (k := q) hp).andE₂.eqSymm.eqTrans
    ((congrAp2 remF e (.eqRefl p)).eqTrans (Division.div_mod_add_mul (x := one) (k := a*a) hp).andE₂)

private theorem derivative_charge (p a u : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hi : Γ ⊢[PRAAx] rem (two*a*(a*half p)) p ≐ rem one p)
    (hr : Γ ⊢[PRAAx] rem u p ≐ rem a p) : Γ ⊢[PRAAx] dvd p (one+two*u*correction p a) := by
  have ha := rem_mul_congr2 hp (rem_mul_congr2 hp (.eqRefl (rem two p)) hr) (.eqRefl (rem (a*half p) p))
  have hb := rem_mul_congr2 hp (ha.eqTrans hi) (.eqRefl (rem (pred p) p))
  have e : Γ ⊢[PRAAx] two*u*correction p a ≐ (two*u*(a*half p))*pred p := (mul_assoc _ _ _).eqSymm
  have hr' := (congrAp2 remF e (.eqRefl p)).eqTrans
    (hb.eqTrans (congrAp2 remF (one_mul (pred p)) (.eqRefl p)))
  have hsum : Γ ⊢[PRAAx] one+pred p ≐ p := (add_comm _ _).eqTrans ((succ_eq_add_one _).eqSymm.eqTrans hp.eqSymm)
  exact (rem_add_congr hp (.eqRefl _) hr').eqTrans
    ((congrAp2 remF hsum (.eqRefl p)).eqTrans (dvd_of_eq' hp (w := one) (Common.mul_one_right _).eqSymm))

private def invariant (p a N : PTm n) : Fm PTm n :=
  (rem (liftRoot p a N) p ≐ rem a p) ⋏ dvd (pw p (succ N)) (polynomial (liftRoot p a N))
ipra_subst invariant [dvd]

private theorem lift_step (p a k : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hi : Γ ⊢[PRAAx] rem (two*a*(a*half p)) p ≐ rem one p)
    (h : Γ ⊢[PRAAx] invariant p a k) : Γ ⊢[PRAAx] invariant p a (succ k) := by
  let u := liftRoot p a k
  let c := correction p a
  let M := pw p (succ k)
  let M' := pw p (succ (succ k))
  have hM : Γ ⊢[PRAAx] M ≐ succ (pred M) := pw_pos' hp _
  have hM' : Γ ⊢[PRAAx] M' ≐ succ (pred M') := pw_pos' hp _
  let d := quo (polynomial u) M
  have base : Γ ⊢[PRAAx] polynomial u ≐ M*d := eq_of_dvd' hM h.andE₂
  have divP : Γ ⊢[PRAAx] polynomial u ≐ p*(pw p k*d) :=
    base.eqTrans ((congrMul ((pw_succ p k).eqTrans (mul_comm _ _)) (.eqRefl d)).eqTrans (mul_assoc _ _ _))
  have unfoldAdvance : Γ ⊢[PRAAx] advance u c ≐ u+p*((pw p k*d)*c) := by
    unfold advance
    exact (congrAdd (.eqRefl u) ((congrMul (.eqRefl c) divP).eqTrans (mul_comm _ _))).eqTrans
      (congrAdd (.eqRefl u) (mul_assoc _ _ _))
  have read := lift_succ (Γ := Γ) p a k
  have res := (congrAp2 remF (read.eqTrans unfoldAdvance) (.eqRefl p)).eqTrans (Division.div_mod_add_mul hp).andE₂
  refine .andI (res.eqTrans h.andE₁) ?_
  let tail := one+two*u*c + polynomial u*(c*c)
  have dtail : Γ ⊢[PRAAx] dvd p tail :=
    dvd_add' hp (derivative_charge p a u hp hi h.andE₁)
      (dvd_mul' hp (c*c) (dvd_of_eq' hp divP))
  have tailEq := eq_of_dvd' hp dtail
  have algebra : Γ ⊢[PRAAx] polynomial (advance u c) ≐ polynomial u * tail := by
    unfold tail advance polynomial
    ipra_ring
  have dv : Γ ⊢[PRAAx] polynomial (advance u c) ≐ M'*(d*quo tail p) := by
    exact algebra.eqTrans ((congrMul base tailEq).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (M*d)*(p*quo tail p) ≐ (M*p)*(d*quo tail p)).eqTrans
        (congrMul (pw_succ p (succ k)).eqSymm (.eqRefl _))))
  exact dvd_congr (by
    ipra_congr (polynomial (var 0) : PTm 1) with [read.eqSymm]) (dvd_of_eq' hM' dv)

/-- The numerical iteration certifies a root at every positive power of p. -/
theorem lift_root (p a N : PTm n) (h₂ : Γ ⊢[PRAAx] le two p) (ho : Γ ⊢[PRAAx] par p ≐ one)
    (h : Γ ⊢[PRAAx] dvd p (polynomial a)) : Γ ⊢[PRAAx] invariant p a N := by
  have hp := Common.pos_of_two_le h₂
  have hi := inverse_at_seed p a hp ho h
  have all : Γ ⊢[PRAAx] .all (invariant (Syn.shift p) (Syn.shift a) (var 0)) := by
    ipra_qfind (⟨trivial,trivial⟩) [subst_invariant]
    · have e := lift_zero (Γ := Γ) p a
      refine .andI (congrAp2 remF e (.eqRefl p)) ?_
      have e' : Γ ⊢[PRAAx] polynomial (liftRoot p a zero) ≐ polynomial a := by
        ipra_congr (polynomial (var 0) : PTm 1) with [e]
      exact (congrAp2 remF e' (pw_one p)).eqTrans h
    · let p' := Syn.shift p
      let a' := Syn.shift a
      let k : PTm (n+1) := var 0
      let Δ := invariant p' a' k :: Γ.map Fm.shift
      have hP : Δ ⊢[PRAAx] p' ≐ succ (pred p') := (Common.pos_shift hp).wk
      have hI : Δ ⊢[PRAAx] rem (two*a'*(a'*half p')) p' ≐ rem one p' := by
        simpa only [Δ,p',a',Fm.shift,Syn.shift,Fm.subst_eq,subst_ap2,subst_ap1,PTm.subst_mul,
          PTm.subst_succ,PTm.subst_zero] using hi.shift.wk
      exact lift_step p' a' k hP hI Prf.hyp0
  ipra_simpa_inst [subst_invariant] using all.allE N

/-- The actual bounded seed search is followed by the required number
of numerical lifts for the same cleared norm. -/
def splitRoot (p q : PTm n) : PTm n := liftRoot p (rt p) (val p (normNumerator q))

theorem split_root_at_precision (p q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ho : Γ ⊢[PRAAx] par p ≐ one) (he : Γ ⊢[PRAAx] par (half p) ≐ zero) :
    Γ ⊢[PRAAx] dvd (precision p q) (splitRoot p q * splitRoot p q + one) :=
  (lift_root p (rt p) (val p (normNumerator q)) hp.andE₁ ho (root_minus_one hp ho he)).andE₂

theorem split_root_at_precision_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (prime (var 0) ⟶ par (var 0) ≐ one ⟶ par (half (var 0)) ≐ zero ⟶
      dvd (precision (var 0) (var 1)) (splitRoot (var 0) (var 1) * splitRoot (var 0) (var 1) + one)) :=
  closeUniv 2 (.impI (.impI (.impI (split_root_at_precision _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

/-- Read a numerical lift at an earlier prime-power precision. -/
def rootResidue (p a K J : PTm n) : PTm n := rem (liftRoot p a J) (pw p (succ K))
ipra_subst rootResidue

private theorem residue_depth_congr (p a K : PTm n) {J I : PTm n}
    (h : Γ ⊢[PRAAx] J ≐ I) : Γ ⊢[PRAAx] rootResidue p a K J ≐ rootResidue p a K I :=
  congrAp2 remF (congrAp2 liftF h (.eqRefl _)) (.eqRefl _)

private theorem adjacent_roots_congruent (p a K J : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hK : Γ ⊢[PRAAx] le K J) (h : Γ ⊢[PRAAx] dvd (pw p (succ J)) (polynomial (liftRoot p a J))) :
    Γ ⊢[PRAAx] rootResidue p a K (succ J) ≐ rootResidue p a K J := by
  let c := correction p a
  let u := liftRoot p a J
  let M := pw p (succ K)
  have hM : Γ ⊢[PRAAx] M ≐ succ (pred M) := pw_pos' hp _
  have factor := LeanProofs.IPRA.Combinatorics.LegendreFact.pw_dvd_pw hp (Order.succ_le_succ hK)
  have div := dvd_trans' hM (pw_pos' hp (succ J)) factor h
  have hc : Γ ⊢[PRAAx] dvd M (c * polynomial u) :=
    dvd_congr (mul_comm _ _) (dvd_mul' hM c div)
  have update : Γ ⊢[PRAAx] liftRoot p a (succ J) ≐ u + M * quo (c * polynomial u) M :=
    (lift_succ p a J).eqTrans (congrAdd (.eqRefl u) (eq_of_dvd' hM hc))
  exact (congrAp2 remF update (.eqRefl M)).eqTrans (Division.div_mod_add_mul hM).andE₂

/-- Any later approximation has the same residue as the original
approximation at the queried earlier precision. -/
theorem roots_coherent (p a K J : PTm n) (h₂ : Γ ⊢[PRAAx] le two p)
    (ho : Γ ⊢[PRAAx] par p ≐ one) (hr : Γ ⊢[PRAAx] dvd p (polynomial a)) (hK : Γ ⊢[PRAAx] le K J) :
    Γ ⊢[PRAAx] rootResidue p a K J ≐ rootResidue p a K K := by
  have hp := Common.pos_of_two_le h₂
  have all : Γ ⊢[PRAAx] .all (rootResidue (Syn.shift p) (Syn.shift a) (Syn.shift K) (Syn.shift K + var 0) ≐
      rootResidue (Syn.shift p) (Syn.shift a) (Syn.shift K) (Syn.shift K)) := by
    ipra_qfind (by trivial) [subst_rootResidue]
    · exact residue_depth_congr _ _ _ (add_zero _)
    · let p' := Syn.shift p
      let a' := Syn.shift a
      let K' := Syn.shift K
      let j : PTm (n+1) := var 0
      let Δ := (rootResidue p' a' K' (K'+j) ≐ rootResidue p' a' K' K') :: Γ.map Fm.shift
      have h₂' : Δ ⊢[PRAAx] le two p' := by
        simpa only [Δ,p',Fm.shift,Syn.shift,subst_le,PTm.subst_succ,PTm.subst_zero] using h₂.shift.wk
      have ho' : Δ ⊢[PRAAx] par p' ≐ one := by
        simpa only [Δ,p',Fm.shift,Syn.shift,Fm.subst_eq,subst_ap1,PTm.subst_succ,PTm.subst_zero] using ho.shift.wk
      have hr' : Δ ⊢[PRAAx] dvd p' (polynomial a') := by
        simpa only [Δ,p',a',Fm.shift,Syn.shift,dvd,Fm.subst_eq,subst_ap2,subst_polynomial,PTm.subst_zero]
          using hr.shift.wk
      have measured := lift_root p' a' (K'+j) h₂' ho' hr'
      have step := adjacent_roots_congruent p' a' K' (K'+j) (Common.pos_shift hp).wk
        (le_add_right K' j) measured.andE₂
      exact (residue_depth_congr _ _ _ (add_succ K' j)).eqTrans (step.eqTrans Prf.hyp0)
  have atJ : Γ ⊢[PRAAx] rootResidue p a K (K + monus J K) ≐ rootResidue p a K K := by
    ipra_simpa_inst [Fm.subst_eq,subst_rootResidue,PTm.subst_add] using all.allE (monus J K)
  exact (residue_depth_congr p a K (eq_add_of_le hK)).eqTrans atJ

/-- The computed branch for a split prime is coherent independently of
which norm will determine its query precision. -/
theorem split_seed_roots_coherent_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (prime (var 0) ⟶ par (var 0) ≐ one ⟶ par (half (var 0)) ≐ zero ⟶ le (var 1) (var 2) ⟶
      rootResidue (var 0) (rt (var 0)) (var 1) (var 2) ≐ rootResidue (var 0) (rt (var 0)) (var 1) (var 1)) :=
  closeUniv 3 (.impI (.impI (.impI (.impI (roots_coherent _ _ _ _
    Prf.hyp1.wk.wk.andE₁ Prf.hyp1.wk
    (root_minus_one Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1) Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianSplitRootLift
