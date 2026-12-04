import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPrimePowerCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail

/-!
# The retained prime-power Dirichlet samples at real part two

The literal prime-power coefficients are multiplied by the original
weighted phase observations, using the exact reciprocal-square weight
at the right edge. The sampled summands admit a uniform estimate on the
prescribed dyadic intervals independently of the ordinate.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerEulerLine

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open ComplexQuarticVariation (weight weightedPhase weight_bound subst_weightedPhase)
open RawCharacterRightStripTail (square_weight phase_bound)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono subst_unit)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open ComplexQuarticDyadicTail (dyadic subst_dyadic dyadic_succ)
open GeneratedExponentTables (count subst_count)
open GaussianRootSchedule (binaryLength binary_length_minimal)
open RetainedPrimePowerCoefficients (coefficient coefficient_bound subst_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q ordinal c p D : PTm n) : Fm PTm n :=
  le one q ⋏ lt ordinal (count q) ⋏ le (num 552) c ⋏ le (num 7) p ⋏ le one D

ipra_subst source [subst_count,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- The literal sampled coefficient of (N^{-2-it}). -/
def term (q ordinal c l K p tpos tneg D N : PTm n) : PTm n :=
  qmul (coefficient q ordinal c l N) (weightedPhase K p two one tpos tneg D N)

ipra_subst term [subst_coefficient,subst_weightedPhase,two,one,ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]

private theorem binary_length_le (N B : PTm n) (h : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] le (binaryLength N) B :=
  .orE (lt_or_le B (binaryLength N))
    (.botE _ (.impE (binary_length_minimal N B Prf.hyp0) h.wk)) Prf.hyp0

/-- Uniform reciprocal-square decay with the actual coefficient and
phase clocks and any dyadic bound on the coefficient index. -/
theorem term_bound (q ordinal c l K p tpos tneg D N B : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p D)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] bounded (term q ordinal c l K p tpos tneg D N)
      (num 17*B) (num 16*pw N two) := by
  let P := pw N two
  let d : PTm n := num 64
  have hP : Γ ⊢[PRAAx] le one P := pw_one_le hN _
  have hd : Γ ⊢[PRAAx] le one d := Common.one_le_succ (num 63)
  have base := coefficient_bound q ordinal c l N (unit B) hs.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hB
  have logarithm := GaussianCoefficientNameBounds.bounded_radius_mono_same hd
    (mul_le_mul_left (num 65) (binary_length_le (unit B) B (le_refl (unit B)))) base
  have realPart : Γ ⊢[PRAAx] bounded (weight K two one N) one P := by
    have decay := square_weight K two one N (le_refl one)
      (le_congr (Common.mul_one_right two).eqSymm (.eqRefl _) (le_refl two)) hN
    exact bounded_radius_mono _ _ _ _ _ (unit_positive K) hP
      (le_congr (mul_comm _ _) (one_mul _).eqSymm decay) (weight_bound K two one N)
  have phase := phase_bound p N tpos tneg D hN hs.andE₂.andE₂.andE₂.andE₂ hs.andE₂.andE₂.andE₂.andE₁
  have weighted := bounded_product _ _ _ _ _ _ hP hd realPart phase
  have full := bounded_product _ _ _ _ _ _ hd (positive_product _ _ hP hd) logarithm weighted
  have cross : Γ ⊢[PRAAx] le (num 65*B*(one*num 65)*(num 16*P)) (num 17*B*(d*(P*d))) := by
    have constant : Γ ⊢[PRAAx] le (num 65*num 65*num 16) (num 17*d*d) :=
      le_of_eq_add (d := num 2032) (by dsimp only [d]; ipra_ring)
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (B*P) constant)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hd (positive_product _ _ hP hd))
    (positive_product _ _ (Common.one_le_succ (num 15)) hP) cross full

def data (q ordinal c l K p tpos tneg D : PTm n) : PTm n :=
  pack ![q,ordinal,c,l,K,p,tpos,tneg,D]

private def field (j : Fin 9) (x : PTm n) : PTm n := at1 (projections 9 j) x

private theorem subst_field {m : ℕ} (j : Fin 9) (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

def body : PTm 2 :=
  let x := var 1
  term (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x)
    (field 6 x) (field 7 x) (field 8 x) (succ (var 0))

ipra_subst data [subst_pack]

theorem body_at (q ordinal c l K p tpos tneg D i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data q ordinal c l K p tpos tneg D) ≐
      term q ordinal c l K p tpos tneg D (succ i) := by
  let xs : Fin 9 → PTm n := ![q,ordinal,c,l,K,p,tpos,tneg,D]
  let x := data q ordinal c l K p tpos tneg D
  have get (j : Fin 9) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [body,inst2,subst_term,subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ]
  have exactRow : Γ ⊢[PRAAx] term (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x)
      (field 5 x) (field 6 x) (field 7 x) (field 8 x) (succ i) ≐
      term (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) (succ i) := by
    ipra_congr (term (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,get 8,.eqRefl _]
  simpa [xs] using exactRow

/-- The exact right-line sum of the retained coefficients up to `M`. -/
def prefixSample (M q ordinal c l K p tpos tneg D : PTm n) : PTm n :=
  sum body M (data q ordinal c l K p tpos tneg D)

def interval (A L q ordinal c l K p tpos tneg D : PTm n) : PTm n :=
  sum (offB body) L (pairT A (data q ordinal c l K p tpos tneg D))

private theorem dyadic_square (t : PTm n) : Γ ⊢[PRAAx] dyadic t ≐ unit t*unit t :=
  (congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add two t t)

/-- Every initial portion of the prescribed interval from (4^t+1)
to (4^{t+1}) costs at most (7/2^t), with no ordinate-dependent constant. -/
theorem dyadic_interval_bound (t L q ordinal c l K p tpos tneg D : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p D)
    (hL : Γ ⊢[PRAAx] le L (num 3*dyadic t)) :
    Γ ⊢[PRAAx] bounded (interval (dyadic t) L q ordinal c l K p tpos tneg D) (num 7) (unit t) := by
  let A := dyadic t
  let C := num 17*(two*succ t)
  let E := num 16*(A*A)
  let x := data q ordinal c l K p tpos tneg D
  have hA : Γ ⊢[PRAAx] le one A := unit_positive _
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hE := positive_product _ _ h16 (positive_product _ _ hA hA)
  have rows : Γ ⊢[PRAAx] summandsBounded (offB body) L (pairT A x) C E := by
    refine .allI (.impI ?_)
    simp only [A,C,E,x,Syn.shift,subst_pairT,subst_dyadic,subst_data,LeanProofs.IPRA.PTm.subst_mul,
      LeanProofs.IPRA.PTm.subst_num,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    let sh (X : PTm n) := Syn.shift X
    let Δ := Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let A' := dyadic (sh t)
    let N := succ (A'+i)
    have source' : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh c) (sh p) (sh D) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using hs.shift
    have len : Δ ⊢[PRAAx] le (sh L) (num 3*A') := by
      simpa only [Δ,sh,A',A,Fm.shift,Syn.shift,subst_le,LeanProofs.IPRA.PTm.subst_mul,
        LeanProofs.IPRA.PTm.subst_num,subst_dyadic] using hL.shift
    let Δ' := lt i (sh L) :: Δ
    have hi : Δ' ⊢[PRAAx] lt i (sh L) := Prf.hyp0
    have top : Δ' ⊢[PRAAx] le N (dyadic (succ (sh t))) :=
      le_congr ((add_succ A' i).eqTrans (.eqRefl _)) (dyadic_succ (sh t)).eqSymm
        (add_le_add_left A' (le_trans hi len.wk))
    have first : Δ' ⊢[PRAAx] le A' N := le_trans (le_add_right A' i) (le_succ_self _)
    have hN : Δ' ⊢[PRAAx] le one N := Common.one_le_succ _
    have square := AnalyticNumberTheory.PhiLower.le_mul_mono first first
    have den := le_congr (.eqRefl _) (congrMul (.eqRefl (num 16)) (Common.pw_two N).eqSymm)
      (mul_le_mul_left (num 16) square)
    have exactTerm := (offset_at (Γ := Δ') body A' i
      (data (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh D))).eqTrans
        (body_at _ _ _ _ _ _ _ _ _ (A'+i))
    have termSize := term_bound (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg)
      (sh D) N (two*succ (sh t)) source'.wk hN top
    have small : Δ' ⊢[PRAAx] le one (num 16*(A'*A')) :=
      positive_product _ _ (Common.one_le_succ (num 15))
        (positive_product _ _ (unit_positive _) (unit_positive _))
    exact bound_congr exactTerm.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ (positive_product _ _ (Common.one_le_succ (num 15)) (pw_one_le hN _))
        small (mul_le_mul_left _ den) termSize)
  have sumBound := uniform_sum_bound (offB body) L (pairT A x) C E hE rows
  have growth : Γ ⊢[PRAAx] le (L*C*unit t) (num 102*(A*(unit t*unit t))) := by
    have hC : Γ ⊢[PRAAx] le C (num 17*(two*unit t)) :=
      mul_le_mul_left (num 17) (mul_le_mul_left two (RationalClosure.succ_le_two_pow t))
    exact le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_right (unit t) (AnalyticNumberTheory.PhiLower.le_mul_mono hL hC))
  have hPay : Γ ⊢[PRAAx] le (L*C*unit t) (num 7*E) := by
    refine le_trans growth ?_
    have left : Γ ⊢[PRAAx] num 102*(A*A) ≐ num 102*(A*(unit t*unit t)) :=
      congrMul (.eqRefl _) (congrMul (.eqRefl _) (dyadic_square t))
    have right : Γ ⊢[PRAAx] num 112*(A*A) ≐ num 7*E := by dsimp only [E]; ipra_ring
    have integerPay : Γ ⊢[PRAAx] le (num 102) (num 112) :=
      le_of_eq_add (d := num 10) (by ipra_ring)
    exact le_congr left right (mul_le_mul_right (A*A) integerPay)
  exact bounded_radius_mono _ _ _ _ _ hE (unit_positive t) hPay sumBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerEulerLine
