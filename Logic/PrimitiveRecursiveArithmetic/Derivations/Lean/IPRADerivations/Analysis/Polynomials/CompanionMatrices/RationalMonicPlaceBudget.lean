import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPlaceIntegralCertificate
import IPRADerivations.Foundations.SignedSumScale

/-!
# The signed finite-place bound after weighting by the residue degrees

At one rational prime supply one row per place of the coefficient
field, with ramification index, residue degree and signed valuation.
A local bound `-D v_w ≤ B e_w` implies the same bound on the normalized
global valuation once the computed sums `Σ f_w v_w` and `Σ e_w f_w`
agree with the finite norm profile and the degree. The proof multiplies
by the residue degrees before summation, keeping both signs.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMonicPlaceBudget

open_ipra
open RationalPrimeValuation (value nonzero)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalMonicPlaceProfile (profileCheck exponentSum determinant_profile_value)
open RationalMonicPlaceIntegralCertificate (unitCertificate unit_certificate_sound)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SignedSumScale (sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramification (L i : PTm n) : PTm n := fstT (entry L i)
def residue (L i : PTm n) : PTm n := fstT (sndT (entry L i))
def valuation (L i : PTm n) : ZT n :=
  ⟨fstT (sndT (sndT (entry L i))), sndT (sndT (sndT (entry L i)))⟩

ipra_subst ramification
ipra_subst residue
ipra_subst valuation [ZT.subst]

def degreeBody : PTm 2 := ramification (var 1) (var 0) * residue (var 1) (var 0)
def exponentBody : ZB :=
  let f := residue (var 1) (var 0)
  let v := valuation (var 1) (var 0)
  ⟨f * v.pos, f * v.neg⟩

def degree (L N : PTm n) : PTm n := ap2 (sumF degreeBody) N L
def exponent (L N : PTm n) : ZT n := exponentBody.sum N L
ipra_subst degree
ipra_subst exponent [ZT.subst,ZB.sum]

def localBound (L N D : PTm n) (B : ZT n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    zle (- (ZT.ofNat (Syn.shift D) * valuation (Syn.shift L) (var 0)))
      (B.subst (fun i => var i.succ) * ZT.ofNat (ramification (Syn.shift L) (var 0))))

private def data (L D : PTm n) (B : ZT n) : PTm n := pairT L (pairT D (pairT B.pos B.neg))
private def leftBody : ZB :=
  let z := var 1
  let v := valuation (fstT z) (var 0)
  let f := residue (fstT z) (var 0)
  let D := fstT (sndT z)
  ⟨D * (f * v.neg), D * (f * v.pos)⟩
private def rightBody : ZB :=
  let z := var 1
  let e := ramification (fstT z) (var 0)
  let f := residue (fstT z) (var 0)
  let b := sndT (sndT z)
  ⟨fstT b * (e * f), sndT b * (e * f)⟩

private theorem exponent_at (L i : PTm n) : exponentBody.val i L =
    (⟨residue L i * (valuation L i).pos,residue L i * (valuation L i).neg⟩ : ZT n) := by
  simp only [exponentBody, ZB.val, inst2, PTm.subst_mul, subst_residue, valuation, subst_entry,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem degree_at (L i : PTm n) : (ZB.ofNat degreeBody).val i L =
    ZT.ofNat (ramification L i * residue L i) := by
  simp only [ZB.ofNat,degreeBody,ZB.val,inst2,PTm.subst_mul,PTm.subst_zero,subst_ramification,subst_residue,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,ZT.ofNat]

private theorem left_at (L D i : PTm n) (B : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (leftBody.val i (data L D B)) (- (ZT.ofNat D * exponentBody.val i L)) := by
  let z := data L D B
  have dl : Γ ⊢[PRAAx] fstT z ≐ L := fst_pair _ _
  have dd : Γ ⊢[PRAAx] fstT (sndT z) ≐ D := (snd_pair _ _).fstE
  have row := Foundations.SequenceComposition.entry_congr dl (.eqRefl i)
  have vp : Γ ⊢[PRAAx] (valuation (fstT z) i).pos ≐ (valuation L i).pos := by
    ipra_congr (fstT (sndT (sndT (var 0))) : PTm 1) with [row] using [valuation]
  have vn : Γ ⊢[PRAAx] (valuation (fstT z) i).neg ≐ (valuation L i).neg := by
    ipra_congr (sndT (sndT (sndT (var 0))) : PTm 1) with [row] using [valuation]
  have f : Γ ⊢[PRAAx] residue (fstT z) i ≐ residue L i := by
    ipra_congr (fstT (sndT (var 0)) : PTm 1) with [row] using [residue]
  have p : Γ ⊢[PRAAx] inst2 leftBody.pos i z ≐ D * (residue L i * (valuation L i).neg) := by
    simp only [leftBody,inst2,PTm.subst_mul,subst_residue,valuation,subst_entry,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrMul dd (congrMul f vn)
  have q : Γ ⊢[PRAAx] inst2 leftBody.neg i z ≐ D * (residue L i * (valuation L i).pos) := by
    simp only [leftBody,inst2,PTm.subst_mul,subst_residue,valuation,subst_entry,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrMul dd (congrMul f vp)
  apply ZT.derive
  rw [ZB.toZ_val,ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_ofNat,exponent_at,natEq p,natEq q]
  simp only [ZT.toZ,Q.mk_mul,map_mul]
  ring

private theorem right_at (L D i : PTm n) (B : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (rightBody.val i (data L D B)) (B * (ZB.ofNat degreeBody).val i L) := by
  let z := data L D B
  have dl : Γ ⊢[PRAAx] fstT z ≐ L := fst_pair _ _
  have db : Γ ⊢[PRAAx] sndT (sndT z) ≐ pairT B.pos B.neg := (snd_pair _ _).sndE
  have dbp : Γ ⊢[PRAAx] fstT (sndT (sndT z)) ≐ B.pos := db.fstE
  have dbn : Γ ⊢[PRAAx] sndT (sndT (sndT z)) ≐ B.neg := db.sndE
  have row := Foundations.SequenceComposition.entry_congr dl (.eqRefl i)
  have e : Γ ⊢[PRAAx] ramification (fstT z) i ≐ ramification L i := by
    ipra_congr (fstT (var 0) : PTm 1) with [row] using [ramification]
  have f : Γ ⊢[PRAAx] residue (fstT z) i ≐ residue L i := by
    ipra_congr (fstT (sndT (var 0)) : PTm 1) with [row] using [residue]
  have p : Γ ⊢[PRAAx] inst2 rightBody.pos i z ≐ B.pos * (ramification L i * residue L i) := by
    simp only [rightBody,inst2,PTm.subst_mul,subst_ramification,subst_residue,subst_sndT,subst_fstT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrMul dbp (congrMul e f)
  have q : Γ ⊢[PRAAx] inst2 rightBody.neg i z ≐ B.neg * (ramification L i * residue L i) := by
    simp only [rightBody,inst2,PTm.subst_mul,subst_ramification,subst_residue,subst_sndT,subst_fstT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrMul dbn (congrMul e f)
  apply ZT.derive
  rw [ZB.toZ_val,ZT.toZ_mul,degree_at,ZT.toZ_ofNat,natEq p,natEq q]
  simp only [ZT.toZ,Q.mk_mul,map_mul]
  ring

private theorem scale_order (f : PTm n) {a b : ZT n} (h : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat f * a) (ZT.ofNat f * b) := by
  have gap := zle_toZ h
  apply zle_of_toZ (f * monus (b.pos+a.neg) (a.pos+b.neg))
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  linear_combination Groth.ι (Q.mk Γ f) * gap

private theorem transport_order {a b c d : ZT n} (ha : ZT.toZ Γ a = ZT.toZ Γ c)
    (hb : ZT.toZ Γ b = ZT.toZ Γ d) (h : Γ ⊢[PRAAx] zle a b) : Γ ⊢[PRAAx] zle c d := by
  apply zle_of_toZ (monus (b.pos+a.neg) (a.pos+b.neg))
  rw [← ha, ← hb]
  exact zle_toZ h

theorem weighted_place_bound (L N D : PTm n) (B : ZT n) (h : Γ ⊢[PRAAx] localBound L N D B) :
    Γ ⊢[PRAAx] zle (- (ZT.ofNat D * exponent L N)) (B * ZT.ofNat (degree L N)) := by
  let z := data L D B
  let K := -(ZT.ofNat D)
  have shiftData : Syn.shift z =
      data (Syn.shift L) (Syn.shift D) (B.subst fun i => var i.succ) := by
    simp only [z,data,Syn.shift,ZT.subst,subst_pairT]
  have left := sum_scale (Γ := Γ) leftBody exponentBody N L z K (.allI (.impI (by
    rw [shiftData]
    apply ZT.derive
    rw [show K = -ZT.ofNat D from rfl, ZT.subst_neg, ZT.subst_ofNat]
    have h := ZT.toZ_eq (left_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
      (Syn.shift L) (Syn.shift D) (var 0) (B.subst fun i => var i.succ))
    simpa only [Syn.shift,ZT.toZ_mul,ZT.toZ_neg,_root_.neg_mul] using h)))
  have right := sum_scale (Γ := Γ) rightBody (ZB.ofNat degreeBody) N L z B (.allI (.impI (by
    simpa only [z,data,Syn.shift,subst_pairT,ZT.subst] using
      right_at (Syn.shift L) (Syn.shift D) (var 0) (B.subst fun i => var i.succ))))
  have ord := ZB.sum_zle (Γ := Γ) leftBody rightBody z N (.allI (.impI (by
    let L' := Syn.shift L
    let D' := Syn.shift D
    let B' := B.subst fun i => var i.succ
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have hit : Δ ⊢[PRAAx] zle (- (ZT.ofNat D' * valuation L' i))
        (B' * ZT.ofNat (ramification L' i)) := .impE h.allOpen.wk Prf.hyp0
    have scaled := scale_order (residue L' i) hit
    have el := ZT.toZ_eq (left_at (Γ := Δ) L' D' i B')
    have er := ZT.toZ_eq (right_at (Γ := Δ) L' D' i B')
    have a : ZT.toZ Δ (ZT.ofNat (residue L' i) * - (ZT.ofNat D' * valuation L' i)) =
        ZT.toZ Δ (leftBody.val i (data L' D' B')) := by
      rw [el,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_mul,exponent_at]
      simp only [ZT.toZ_ofNat,ZT.toZ,ZT.ofNat,Q.mk_zero,map_zero,Q.mk_mul,map_mul]
      ring
    have b : ZT.toZ Δ (ZT.ofNat (residue L' i) * (B' * ZT.ofNat (ramification L' i))) =
        ZT.toZ Δ (rightBody.val i (data L' D' B')) := by
      rw [er]
      simp only [ZT.toZ_mul,degree_at,ZT.toZ_ofNat,Q.mk_mul,map_mul]
      ring
    simpa only [Δ,z,data,L',D',B',i,Syn.shift,subst_pairT,ZT.subst] using transport_order a b scaled)))
  apply transport_order _ _ ord
  · simpa only [K,exponent,ZT.toZ_neg,ZT.toZ_mul,_root_.neg_mul] using left
  · simpa only [degree,ZB.toZ_sum_ofNat,ZT.toZ_mul,ZT.toZ_ofNat] using right

theorem norm_place_budget (F G A A' C C' p E L N D m : PTm n) (B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] unitCertificate p A A' m) (hc : Γ ⊢[PRAAx] unitCertificate p C C' m)
    (hd : Γ ⊢[PRAAx] profileCheck (multiplicationMatrix F G m) A C p E m ≐ one)
    (hdeg : Γ ⊢[PRAAx] degree L N ≐ m)
    (hexp : Γ ⊢[PRAAx] ZT.eq (exponent L N) (exponentSum E m))
    (hs : Γ ⊢[PRAAx] localBound L N D B) :
    Γ ⊢[PRAAx] zle (- (ZT.ofNat D * value p (norm F G m))) (B * ZT.ofNat m) := by
  have hv : Γ ⊢[PRAAx] ZT.eq (value p (norm F G m)) (exponentSum E m) :=
    (determinant_profile_value _ _ _ _ _ _ hp (unit_certificate_sound _ _ _ _ hp ha)
    (unit_certificate_sound _ _ _ _ hp hc) hd).andE₂
  apply transport_order _ _ (weighted_place_bound L N D B hs)
  · rw [ZT.toZ_neg,ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq hexp,ZT.toZ_eq hv]
  · rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq hdeg]

theorem weighted_place_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (localBound (var 0) (var 1) (var 2) (⟨var 3,var 4⟩ : ZT 5) ⟶
      zle (- (ZT.ofNat (var 2) * exponent (var 0) (var 1)))
        ((⟨var 3,var 4⟩ : ZT 5) * ZT.ofNat (degree (var 0) (var 1)))) :=
  closeUniv 5 (.impI (weighted_place_bound _ _ _ _ Prf.hyp0))

theorem norm_place_budget_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 14
    (prime (var 6) ⟶ unitCertificate (var 6) (var 2) (var 3) (var 11) ⟶
      unitCertificate (var 6) (var 4) (var 5) (var 11) ⟶
      profileCheck (multiplicationMatrix (var 0) (var 1) (var 11)) (var 2) (var 4) (var 6)
        (var 7) (var 11) ≐ one ⟶
      degree (var 8) (var 9) ≐ var 11 ⟶
      ZT.eq (exponent (var 8) (var 9)) (exponentSum (var 7) (var 11)) ⟶
      localBound (var 8) (var 9) (var 10) (⟨var 12,var 13⟩ : ZT 14) ⟶
      zle (- (ZT.ofNat (var 10) * value (var 6) (norm (var 0) (var 1) (var 11))))
        ((⟨var 12,var 13⟩ : ZT 14) * ZT.ofNat (var 11))) :=
  closeUniv 14 (.impI (.impI (.impI (.impI (.impI (.impI (.impI
    (norm_place_budget _ _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp1.wk.wk.wk.wk.wk Prf.hyp1.wk.wk.wk.wk
      Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))))))

end LeanProofs.IPRA.Analysis.RationalMonicPlaceBudget
