import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductFormula
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Foundations.SignedSums

/-!
# Combine the actual rational prime factors with an archimedean bound

A finite table gives one upper rational factor per candidate prime.
Once it bounds each ratio of computed negative and positive valuation
factors, a denominator-covering cutoff suffices to combine their product
with a cleared archimedean bound. The resulting inequality applies to
the same actual rational code throughout.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight

open_ipra
open RationalPrimeProductFormula
open Valuation (isP isP_01 prime_of_isP)
open FactorVector (R)
open PhiLower (le_mul_mono)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Analysis.RationalNormalForm (denominator_positive)
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (nonzero value value_power place_factor_of_value inverse_place_factor_of_value)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (positivePart negativePart parts_value)
open LeanProofs.IPRA.Analysis.RationalScalarPowerGaussianEmbedding (power subst_power)
open LeanProofs.IPRA.Analysis.RationalSupMetric (subst_numeratorOf subst_denominatorOf)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prod_le_bounded (f g : PTm 2) (x y N : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (ap2 (prodF g) N y) := by
  let P : Fm PTm (n+1) := le (ap2 (prodF f) (var 0) (Syn.shift x))
    (ap2 (prodF g) (var 0) (Syn.shift y))
  have atN : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (le_QF _ _) ?_ ?_
    · ipra_ind_simp [P,subst_le,subst_ap2,Syn.subst_inst_shift]
      exact le_congr (prod_zero f x).eqSymm (prod_zero g y).eqSymm (le_refl _)
    · ipra_ind_simp [P,subst_le,subst_ap2,subst_repl_shift]
      exact .impI (le_congr (prod_succ f _ _).eqSymm (prod_succ g _ _).eqSymm
        (le_mul_mono Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0)))
  simpa only [P,subst_le,subst_ap2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using atN

private def mixedBody (f g : PTm 2) : PTm 2 := fstB f * sndB g

private theorem product_mix (f g : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (mixedBody f g)) N (pairT x y) ≐
      ap2 (prodF f) N x * ap2 (prodF g) N y := by
  have cf : Γ ⊢[PRAAx] ap2 (prodF (fstB f)) N (pairT x y) ≐ ap2 (prodF f) N x := by
    refine prod_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [shift_pairT,inst2_fstB]
    exact congrInst2 f (.eqRefl _) (fst_pair _ _)
  have cg : Γ ⊢[PRAAx] ap2 (prodF (sndB g)) N (pairT x y) ≐ ap2 (prodF g) N y := by
    refine prod_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [shift_pairT,inst2_sndB]
    exact congrInst2 g (.eqRefl _) (snd_pair _ _)
  exact (prod_mul_body _ _ _ _).eqTrans (congrMul cf cg)

private def placePairBody : PTm 2 := placeFactor (var 0) (fstT (var 1)) (sndT (var 1))

private theorem place_pair_at (p a d : PTm n) :
    Γ ⊢[PRAAx] inst2 placePairBody p (pairT a d) ≐ placeFactor p a d := by
  simp only [placePairBody,inst2,subst_placeFactor,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (placeFactor (var 0) (var 1) (var 2) : PTm 3) with
    [.eqRefl p,fst_pair a d,snd_pair a d]

private theorem product_place (N a d : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF placePairBody) N (pairT a d) ≐ placeProduct N a d := by
  have all : Γ ⊢[PRAAx] .all (ap2 (prodF placePairBody) (var 0) (pairT (Syn.shift a) (Syn.shift d)) ≐
      placeProduct (var 0) (Syn.shift a) (Syn.shift d)) := by
    ipra_qfind (by trivial) [subst_ap2,subst_pairT,subst_placeProduct]
    · exact (prod_zero _ _).eqTrans (prod2_zero placeBody _ _).eqSymm
    · exact (prod_succ _ _ _).eqTrans ((congrMul Prf.hyp0 (place_pair_at _ _ _)).eqTrans
        (by simpa only [placeProduct,place_body_at] using
          (prod2_succ placeBody (var 0) (Syn.shift a) (Syn.shift d)).eqSymm))
  ipra_simpa_inst [Fm.subst_eq,subst_ap2,subst_pairT,subst_placeProduct] using all.allE N

private theorem one_le_masked_power (p e : PTm n) : Γ ⊢[PRAAx] le one (pw p (isP p * e)) := by
  refine .orE (zero_or_succ p) ?_ (pw_one_le (Order.zero_lt_of_eq_succ Prf.hyp0) _)
  refine .orE (isP_01 p) ?_ ?_
  · have r : (isP p ≐ zero) :: (p ≐ zero) :: Γ ⊢[PRAAx] pw p (isP p * e) ≐ one :=
      (congrAp2 powF (mul_eq_zero_of_left Prf.hyp0) (.eqRefl p)).eqTrans (pw_zero p)
    exact le_congr (.eqRefl _) r.eqSymm (le_refl one)
  · have hp := (prime_of_isP (Γ := (isP p ≐ one) :: (p ≐ zero) :: Γ) Prf.hyp0).andE₁
    exact lt_zero_absurd _ (le_congr (.eqRefl _) Prf.hyp1 hp)

private theorem place_product_positive (N a d : PTm n) : Γ ⊢[PRAAx] le one (placeProduct N a d) := by
  refine le_congr (.eqRefl _) (product_place _ _ _) (prod_one_le_bounded placePairBody (pairT a d) N ?_)
  refine .allI (.impI ?_)
  rw [shift_pairT]
  exact le_congr (.eqRefl _) (place_pair_at _ _ _).eqSymm (one_le_masked_power _ _)

def capNumerator (T p : PTm n) : PTm n := fstT (entry T p)
def capDenominator (T p : PTm n) : PTm n := succ (sndT (entry T p))
ipra_subst capNumerator
ipra_subst capDenominator

private def numeratorBody : PTm 2 := capNumerator (var 1) (var 0)
private def denominatorBody : PTm 2 := capDenominator (var 1) (var 0)

def numeratorProduct (T N : PTm n) : PTm n := ap2 (prodF numeratorBody) N T
def denominatorProduct (T N : PTm n) : PTm n := ap2 (prodF denominatorBody) N T
ipra_subst numeratorProduct
ipra_subst denominatorProduct

def primeCaps (T N a d : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    le (capDenominator (Syn.shift T) (var 0) * placeFactor (var 0) (Syn.shift d) (Syn.shift a))
      (capNumerator (Syn.shift T) (var 0) * placeFactor (var 0) (Syn.shift a) (Syn.shift d)))

private theorem prime_products (T N a d : PTm n) (h : Γ ⊢[PRAAx] primeCaps T N a d) :
    Γ ⊢[PRAAx] le (denominatorProduct T N * placeProduct N d a) (numeratorProduct T N * placeProduct N a d) := by
  have decode {m : ℕ} {Δ : List (Fm PTm m)} (b : PTm 2) (T a d p : PTm m) : Δ ⊢[PRAAx]
      inst2 (mixedBody b placePairBody) p (pairT T (pairT a d)) ≐ inst2 b p T * placeFactor p a d := by
    simp only [mixedBody,inst2,PTm.subst_mul]
    change Δ ⊢[PRAAx] inst2 (fstB b) p (pairT T (pairT a d)) *
      inst2 (sndB placePairBody) p (pairT T (pairT a d)) ≐ _
    rw [inst2_fstB,inst2_sndB]
    exact congrMul (congrInst2 b (.eqRefl _) (fst_pair _ _))
      ((congrInst2 placePairBody (.eqRefl _) (snd_pair _ _)).eqTrans (place_pair_at _ _ _))
  have factors := prod_le_bounded (mixedBody denominatorBody placePairBody)
    (mixedBody numeratorBody placePairBody) (pairT T (pairT d a)) (pairT T (pairT a d)) N (.allI (.impI (by
      rw [shift_pairT,shift_pairT,shift_pairT,shift_pairT]
      have point := Prf.impE h.allOpen.wk Prf.hyp0
      exact le_congr (decode denominatorBody (Syn.shift T) (Syn.shift d) (Syn.shift a) (var 0)).eqSymm
        (decode numeratorBody (Syn.shift T) (Syn.shift a) (Syn.shift d) (var 0)).eqSymm
        (by simpa [denominatorBody,numeratorBody,inst2] using point))))
  exact le_congr ((product_mix denominatorBody placePairBody N T (pairT d a)).eqTrans
    (congrMul (.eqRefl _) (product_place _ _ _))) ((product_mix numeratorBody placePairBody N T (pairT a d)).eqTrans
    (congrMul (.eqRefl _) (product_place _ _ _))) factors

/-- The upper factors bound the inverse absolute rational value even
when the cutoff omits primes in its numerator. -/
theorem reciprocal_bounded (T N a d : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hd : Γ ⊢[PRAAx] R N d ≐ d) (hc : Γ ⊢[PRAAx] primeCaps T N a d) :
    Γ ⊢[PRAAx] le (d * denominatorProduct T N) (a * numeratorProduct T N) := by
  let P := placeProduct N a d
  let Q := placeProduct N d a
  let A := numeratorProduct T N
  let B := denominatorProduct T N
  have h := finite_product_le_of_denominator_covered N a d ha hd
  have caps := prime_products T N a d hc
  have u : Γ ⊢[PRAAx] le ((d * P) * B) ((a * Q) * B) := mul_le_mul_right B h
  have v : Γ ⊢[PRAAx] le ((a * Q) * B) ((P * (a * A))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left a caps)
  exact Common.mul_cancel_le (place_product_positive N a d)
    (le_congr (by ipra_ring) (.eqRefl _) (le_trans u v))

/-- The actual finite height comparison, with one-sided denominator
coverage and all prime factors and archimedean denominators cleared. -/
theorem finite_height_bound (T N a d A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hd : Γ ⊢[PRAAx] le one d)
    (hcut : Γ ⊢[PRAAx] R N d ≐ d)
    (hc : Γ ⊢[PRAAx] primeCaps T N a d)
    (hinf : Γ ⊢[PRAAx] le (B * a) (A * d)) :
    Γ ⊢[PRAAx] le (B * denominatorProduct T N) (A * numeratorProduct T N) := by
  let U := numeratorProduct T N
  let V := denominatorProduct T N
  have q := reciprocal_bounded T N a d ha hcut hc
  have e : Γ ⊢[PRAAx] le (d * (B * V)) (B * (a * U)) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left B q)
  have h : Γ ⊢[PRAAx] le (B * (a * U)) (d * (A * U)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right U hinf)
  exact Common.mul_cancel_le hd (le_trans e h)

theorem rational_code_height_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (nonzero (var 0) ⟶ lt (denominatorOf (var 0)) (var 2) ⟶
      primeCaps (var 1) (var 2) (zabs (numeratorOf (var 0))) (denominatorOf (var 0)) ⟶
      le (var 4 * zabs (numeratorOf (var 0))) (var 3 * denominatorOf (var 0)) ⟶
      le (var 4 * denominatorProduct (var 1) (var 2)) (var 3 * numeratorProduct (var 1) (var 2))) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (finite_height_bound _ _ _ _ _ _
    Prf.hyp1.wk.wk (denominator_positive _) (FactorVector.reconstruct
      (Common.pos_of_one_le (denominator_positive _)) Prf.hyp1.wk) Prf.hyp1 Prf.hyp0)))))

/-- A signed power charge per rational prime. Both signs remain stored
until the two finite products are compared. -/
def signedCap (S p : PTm n) : ZT n := ⟨fstT (entry S p),sndT (entry S p)⟩
ipra_subst signedCap [ZT.subst]

private def upPower (S p m : PTm n) : PTm n := pw p (isP p * (m * (signedCap S p).pos))
private def downPower (S p m : PTm n) : PTm n := pw p (isP p * (m * (signedCap S p).neg))
ipra_subst upPower [FactorVector.subst_isP, signedCap]
ipra_subst downPower [FactorVector.subst_isP, signedCap]

private def powerRow (S p m : PTm n) : PTm n := pairT (upPower S p m) (pred (downPower S p m))
ipra_subst powerRow

private def powerBody : PTm 2 := powerRow (fstT (var 1)) (var 0) (sndT (var 1))

def powerCaps (S N m : PTm n) : PTm n := sequence powerBody N (pairT S m)
ipra_subst powerCaps [subst_sequence]

private theorem power_row_at (S N p m : PTm n) (h : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] entry (powerCaps S N m) p ≐ powerRow S p m := by
  refine (sequence_decode powerBody h).eqTrans ?_
  simp only [powerBody,inst2,subst_powerRow,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (powerRow (var 0) (var 1) (var 2) : PTm 3) with [fst_pair S m,.eqRefl p,snd_pair S m]

private theorem cap_power_num (S N p m : PTm n) (h : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] capNumerator (powerCaps S N m) p ≐ upPower S p m := (power_row_at S N p m h).fstE

private theorem cap_power_den (S N p m : PTm n) (h : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] capDenominator (powerCaps S N m) p ≐ downPower S p m :=
  (congrSucc (power_row_at S N p m h).sndE).eqTrans
    (Common.pos_of_one_le (one_le_masked_power _ _)).eqSymm

private theorem masked_zero (p e : PTm n) (h : Γ ⊢[PRAAx] isP p ≐ zero) :
    Γ ⊢[PRAAx] pw p (isP p * e) ≐ one :=
  (congrAp2 powF (mul_eq_zero_of_left h) (.eqRefl p)).eqTrans (pw_zero p)

private theorem masked_one (p e : PTm n) (h : Γ ⊢[PRAAx] isP p ≐ one) :
    Γ ⊢[PRAAx] pw p (isP p * e) ≐ pw p e :=
  congrAp2 powF ((congrMul h (.eqRefl e)).eqTrans (one_mul e)) (.eqRefl p)

/-- The local inequality may be signed on either side. The scale S is
applied to the computed norm valuation at the same prime. -/
def signedBounds (T N x S m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (- (ZT.ofNat (Syn.shift S) * value (var 0) (Syn.shift x)))
      (ZT.ofNat (Syn.shift m) * signedCap (Syn.shift T) (var 0)))

private theorem signed_to_prime_cap (T N p z m : PTm n)
    (hi : Γ ⊢[PRAAx] lt p N) (hbit : Γ ⊢[PRAAx] isP p ≐ one)
    (h : Γ ⊢[PRAAx] zle (-value p z) (ZT.ofNat m * signedCap T p)) :
    Γ ⊢[PRAAx] le (capDenominator (powerCaps T N m) p *
      placeFactor p (denominatorOf z) (zabs (numeratorOf z)))
      (capNumerator (powerCaps T N m) p * placeFactor p (zabs (numeratorOf z)) (denominatorOf z)) := by
  let v := value p z
  let U := positivePart v
  let V := negativePart v
  let b := signedCap T p
  have cross : Γ ⊢[PRAAx] le (m * b.neg + V) (m * b.pos + U) := by
    have parts := ZT.toZ_eq (parts_value (Γ := Γ) v)
    have gap := zle_toZ h
    refine le_of_eq_add (d := monus ((ZT.ofNat m * b).pos + v.pos)
      (v.neg + (ZT.ofNat m * b).neg)) ?_
    apply deriveNat
    simp only [ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_ofNat] at gap
    simp only [v,b,ZT.toZ,Q.mk_mul,map_mul,Q.mk_add,map_add] at parts gap ⊢
    linear_combination parts - gap
  have hp := prime_of_isP hbit
  have upper := (cap_power_num T N p m hi).eqTrans (masked_one p (m * b.pos) hbit)
  have lower := (cap_power_den T N p m hi).eqTrans (masked_one p (m * b.neg) hbit)
  have pos := place_factor_of_value p z v hp (ZT.derive rfl)
  have neg := inverse_place_factor_of_value p z v hp (ZT.derive rfl)
  have cmp := pw_le_pw_exp (le_trans (le_succ_self one) hp.andE₁) cross
  exact le_congr ((pw_add _ _ _).eqTrans (congrMul lower.eqSymm neg.eqSymm))
    ((pw_add _ _ _).eqTrans (congrMul upper.eqSymm pos.eqSymm)) cmp

private theorem signed_power_caps (T N x S m : PTm n) (hx : Γ ⊢[PRAAx] nonzero x)
    (h : Γ ⊢[PRAAx] signedBounds T N x S m) :
    Γ ⊢[PRAAx] primeCaps (powerCaps T N m) N
      (zabs (numeratorOf (power x S))) (denominatorOf (power x S)) := by
  refine .allI (.impI ?_)
  let p : PTm (n+1) := var 0
  let Δ := lt p (Syn.shift N) :: Γ.map Fm.shift
  let x' := Syn.shift x
  let T' := Syn.shift T
  let N' := Syn.shift N
  let S' := Syn.shift S
  let m' := Syn.shift m
  let z := power x' S'
  have hi : Δ ⊢[PRAAx] lt p N' := Prf.hyp0
  have hx' : Δ ⊢[PRAAx] nonzero x' := by
    simpa only [Δ,x',Fm.shift,Syn.shift,LeanProofs.IPRA.Analysis.RationalPrimeValuation.subst_nonzero] using hx.shift.wk
  have all : Δ ⊢[PRAAx] prime p ⟶ zle (- (ZT.ofNat S' * value p x')) (ZT.ofNat m' * signedCap T' p) :=
    .impE h.allOpen.wk hi
  have out : Δ ⊢[PRAAx] le (capDenominator (powerCaps T' N' m') p *
      placeFactor p (denominatorOf z) (zabs (numeratorOf z)))
      (capNumerator (powerCaps T' N' m') p * placeFactor p (zabs (numeratorOf z)) (denominatorOf z)) := by
    refine .orE (isP_01 p) ?_ ?_
    · have lo := (cap_power_den T' N' p m' hi.wk).eqTrans (masked_zero _ _ Prf.hyp0)
      have up := (cap_power_num T' N' p m' hi.wk).eqTrans (masked_zero _ _ Prf.hyp0)
      exact le_congr (congrMul lo (masked_zero _ _ Prf.hyp0)).eqSymm
        (congrMul up (masked_zero _ _ Prf.hyp0)).eqSymm (le_refl _)
    · have hp : (isP p ≐ one) :: Δ ⊢[PRAAx] prime p := prime_of_isP Prf.hyp0
      have b := Prf.impE all.wk hp
      have e := ZT.toZ_eq (value_power p x' S' hp hx'.wk).andE₂
      have b' : (isP p ≐ one) :: Δ ⊢[PRAAx] zle (-value p z) (ZT.ofNat m' * signedCap T' p) := by
        apply zle_of_toZ (monus ((ZT.ofNat m' * signedCap T' p).pos + (ZT.ofNat S' * value p x').pos)
          ((ZT.ofNat S' * value p x').neg + (ZT.ofNat m' * signedCap T' p).neg))
        rw [ZT.toZ_neg,show z = power x' S' from rfl,e,← ZT.toZ_neg]
        exact zle_toZ b
      exact signed_to_prime_cap _ _ _ _ _ hi.wk Prf.hyp0 b'
  simpa only [Δ,p,x',T',N',S',m',z,Syn.shift,subst_powerCaps,subst_power,
    subst_numeratorOf,subst_denominatorOf,
    Foundations.GapDecision.subst_zabs] using out

/-- Finite height on the actual rational power, with signed local
bounds and no independence assumption on the local signs. -/
theorem signed_rational_height (x T N S m A B : PTm n)
    (hx : Γ ⊢[PRAAx] nonzero x)
    (hc : Γ ⊢[PRAAx] lt (denominatorOf (power x S)) N)
    (hl : Γ ⊢[PRAAx] signedBounds T N x S m)
    (ha : Γ ⊢[PRAAx] le (B * zabs (numeratorOf (power x S))) (A * denominatorOf (power x S))) :
    Γ ⊢[PRAAx] le (B * denominatorProduct (powerCaps T N m) N) (A * numeratorProduct (powerCaps T N m) N) :=
  finite_height_bound _ _ _ _ _ _ (value_power two x S PhiLower.prime_two hx).andE₁
    (denominator_positive _) (FactorVector.reconstruct (Common.pos_of_one_le (denominator_positive _)) hc)
    (signed_power_caps T N x S m hx hl) ha

theorem signed_rational_height_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (nonzero (var 0) ⟶ lt (denominatorOf (power (var 0) (var 3))) (var 2) ⟶
      signedBounds (var 1) (var 2) (var 0) (var 3) (var 4) ⟶
      le (var 6 * zabs (numeratorOf (power (var 0) (var 3)))) (var 5 * denominatorOf (power (var 0) (var 3))) ⟶
      le (var 6 * denominatorProduct (powerCaps (var 1) (var 2) (var 4)) (var 2))
        (var 5 * numeratorProduct (powerCaps (var 1) (var 2) (var 4)) (var 2))) :=
  closeUniv 7 (.impI (.impI (.impI (.impI (signed_rational_height _ _ _ _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
