import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity
import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightFacts
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.UnitResiduePermutation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharacterCycleCancellation

/-!
# Exact residue translations of the scheduled character observations

The generated retention test selects a nonprincipal unit by bounded
search. Multiplying a live residue by that unit rotates its exponent
using the multiplication rule of the original packet.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCycle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit ex_intro ex_elim)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula BFm pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open GeneratedExponentTables (block count rawAt retained_validity subst_block subst_rawAt subst_count)
open RawExponentTableProgram (rawDigit totientT subst_rawDigit subst_totientT)
open RawCharacterVerifier (nonprincipalSyntax nonzeroT digitMulT)
open ChangedLevelExponentPacketValidity (source_support_at source_product_at sourceDigit_read
  digitMul_units digitMul_zero_right)
open NonprincipalExponentCoefficient (valueRow valueTable valueTable_entry subst_valueRow subst_valueTable)
open NonprincipalTaylorCoefficientProgram (valuePrecision subst_valuePrecision)
open GaussianRationalFiniteSum (sum sum_index_congr multiplyBody multiply_body_at)
open GaussianRationalPermutationSum (mappedBody inst2_mappedBody)
open UnitResiduePermutation (mulBody mul_body_at sum_permutation)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open CharacterRootObservation (rootSample subst_rootSample rootSample_canonical)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qsub distanceBounded subst_distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalRiemannRefinement (termsDistance)
open CharacterCycleCancellation (cancellation_of_rotation)
open ChangedLevelExponentPacketBounds (sourceDigit_lt)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def nonprincipalBody : PTm 2 :=
  monus (rawDigit (fstT (var 1)) (sndT (var 1)) (var 0)) one

private def rawData (q a : PTm n) : PTm n := pairT (rawAt q a) (totientT q)

/-- Bounded search for the first nonprincipal digit of the actual retained packet. -/
def unitIndex (q a : PTm n) : PTm n := wit nonprincipalBody q (rawData q a)

ipra_subst unitIndex [rawData,subst_rawAt,subst_totientT]

private theorem nonprincipalBody_at (q a r : PTm n) :
    Γ ⊢[PRAAx] inst2 nonprincipalBody r (rawData q a) ≐
      monus (rawDigit (rawAt q a) (totientT q) r) one := by
  simp only [nonprincipalBody,rawData,inst2,PTm.subst_monus,subst_rawDigit,subst_fstT,subst_sndT,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMonus (by
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair _ _,snd_pair _ _,.eqRefl r]) (.eqRefl one)

private theorem nonprincipal_test (q a : PTm n) (ha : Γ ⊢[PRAAx] lt a (count q)) :
    Γ ⊢[PRAAx] exB nonprincipalBody q (rawData q a) ≐ one := by
  have h : Γ ⊢[PRAAx] formula (.ex q (nonprincipalSyntax (rawAt q a) (totientT q))) :=
    (retained_validity q a ha).andE₂.andE₂.andE₂
  refine .exE h ?_
  let q' := Syn.shift q
  let a' := Syn.shift a
  let H := lt (var 0) q' ⋏ formula (nonprincipalSyntax (rawAt q a) (totientT q))
  have ht : H :: Γ.map Fm.shift ⊢[PRAAx] formula (nonprincipalSyntax (rawAt q a) (totientT q)) :=
    Prf.hyp0.andE₂
  have hd : H :: Γ.map Fm.shift ⊢[PRAAx] lt one (rawDigit (rawAt q' a') (totientT q') (var 0)) := by
    simpa only [nonprincipalSyntax,formula,BFm.lt,BFm.le,q',a',Syn.shift,subst_rawAt,subst_totientT,lt,le] using ht
  have hn := Common.ne_of_lt (Common.one_le_monus_of_lt _ _ hd)
  have hb : H :: Γ.map Fm.shift ⊢[PRAAx] neg (inst2 nonprincipalBody (var 0) (rawData q' a') ≐ zero) :=
    .impI (.impE hn.wk (((nonprincipalBody_at q' a' (var 0)).wk.eqSymm.eqTrans Prf.hyp0).eqSymm))
  have he := ex_intro nonprincipalBody hb Prf.hyp0.andE₁
  simpa only [H,q',a',Fm.shift,Fm.subst_eq,exB,allB,
    rawData,PTm.subst_monus,subst_eqb,subst_ap2,subst_pairT,subst_rawAt,subst_totientT,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.shift] using he

/-- A live packet's bounded search finds a unit whose exponent digit is greater than one. -/
theorem unitIndex_spec (q a : PTm n) (ha : Γ ⊢[PRAAx] lt a (count q)) :
    Γ ⊢[PRAAx] lt (unitIndex q a) q ⋏
      (lt one (rawDigit (rawAt q a) (totientT q) (unitIndex q a)) ⋏ gcd (unitIndex q a) q ≐ one) := by
  let u := unitIndex q a
  let d := rawDigit (rawAt q a) (totientT q) u
  have h := ex_elim nonprincipalBody (nonprincipal_test q a ha)
  have hu : Γ ⊢[PRAAx] lt u q := h.andE₁
  have hd : Γ ⊢[PRAAx] lt one d := by
    refine .orE (lt_or_le one d) Prf.hyp0 ?_
    exact .botE _ (.impE h.andE₂.wk ((nonprincipalBody_at q a u).wk.eqTrans Prf.hyp0))
  have hn := Common.ne_of_lt (lt_of_le_of_lt (zero_le one) hd)
  have hbit : Γ ⊢[PRAAx] nonzeroT d ≐ one := Common.eqb_compl_one_of_ne (.impI (.impE hn.wk Prf.hyp0.eqSymm))
  have hg := Common.eq_of_eqb ((source_support_at q a u ha hu).eqSymm.eqTrans hbit)
  exact .andI hu (.andI hd hg)

/-- Positive levels with a live nonprincipal packet are at least two in iPRA. -/
theorem modulus_at_least_two (q a : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ha : Γ ⊢[PRAAx] lt a (count q)) : Γ ⊢[PRAAx] le two q := by
  let h := totientT q
  let d := rawDigit (rawAt q a) h (unitIndex q a)
  have hb : Γ ⊢[PRAAx] lt d (succ h) := rem_lt' (Common.succ_pos h) _
  exact le_trans (le_trans (unitIndex_spec q a ha).andE₂.andE₁ (Order.le_of_lt_succ hb))
    (SieveWeightFacts.phi_le hq)

private def observationOfDigit (h p d : PTm n) : PTm n :=
  qmul (naturalPoint (nonzeroT d)) (rootSample p h (monus d one))

private theorem subst_observationOfDigit {m : ℕ} (σ : Fin n → PTm m) (h p d : PTm n) :
    Syn.subst σ (observationOfDigit h p d) =
      observationOfDigit (Syn.subst σ h) (Syn.subst σ p) (Syn.subst σ d) := by
  simp only [observationOfDigit,nonzeroT,GaussianRationalHorner.subst_qmul,NonprincipalExponentCoefficient.subst_naturalPoint,
    CharacterRootObservation.subst_rootSample,PTm.subst_monus,subst_eqb,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- The literal rotated observation evaluates the same finite root observation
on the arithmetic product digit and keeps its vanishing bit. -/
def rotatedRow (C h p u r : PTm n) : PTm n :=
  observationOfDigit h p (digitMulT h (entry C u) (entry C r))

theorem subst_rotatedRow {m : ℕ} (σ : Fin n → PTm m) (C h p u r : PTm n) :
    Syn.subst σ (rotatedRow C h p u r) =
      rotatedRow (Syn.subst σ C) (Syn.subst σ h) (Syn.subst σ p) (Syn.subst σ u) (Syn.subst σ r) := by
  simp only [rotatedRow,subst_observationOfDigit,digitMulT,nonzeroT,subst_entry,
    PTm.subst_mul,PTm.subst_add,PTm.subst_monus,subst_ap2,subst_eqb,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- The original stored digit at a multiplied residue is exactly the predicate's
product of the original stored digits. -/
theorem packet_digit_product (q a u r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hu : Γ ⊢[PRAAx] lt u q) (hr : Γ ⊢[PRAAx] lt r q) :
    let p := entry (block q) a
    let C := sndT p
    Γ ⊢[PRAAx] entry C (rem (u*r) q) ≐ digitMulT (fstT p) (entry C u) (entry C r) := by
  let p := entry (block q) a
  have hh : Γ ⊢[PRAAx] fstT p ≐ totientT q :=
    (congrFst (GeneratedExponentTables.block_entry q a ha)).eqTrans (fst_pair _ _)
  refine (sourceDigit_read q a (rem (u*r) q) ha (rem_lt' hq (u*r))).eqTrans
    ((source_product_at q a u r ha hu hr).eqTrans ?_)
  ipra_congr (digitMulT (var 0) (var 1) (var 2) : PTm 3) with
    [hh.eqSymm,(sourceDigit_read q a u ha hu).eqSymm,(sourceDigit_read q a r ha hr).eqSymm]
    using [digitMulT,nonzeroT]

/-- A row at the multiplied residue is the observation at the rotated exponent.
This is an equality of the actual rational row codes in iPRA. -/
theorem packet_row_rotation (q a p u r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hu : Γ ⊢[PRAAx] lt u q) (hr : Γ ⊢[PRAAx] lt r q) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] valueRow (sndT T) (fstT T) p (rem (u*r) q) ≐ rotatedRow (sndT T) (fstT T) p u r := by
  let T := entry (block q) a
  change _ ⊢[PRAAx] observationOfDigit _ _ _ ≐ observationOfDigit _ _ _
  ipra_congr (observationOfDigit (var 0) (var 1) (var 2) : PTm 3) with
    [.eqRefl (fstT T),.eqRefl p,packet_digit_product q a u r hq ha hu hr]
    using [subst_observationOfDigit]

/-- The exact stored digit's nonzero bit is the unit test on that residue. -/
theorem packet_support (q a r : PTm n) (ha : Γ ⊢[PRAAx] lt a (count q)) (hr : Γ ⊢[PRAAx] lt r q) :
    Γ ⊢[PRAAx] nonzeroT (entry (sndT (entry (block q) a)) r) ≐ eqb (gcd r q) one :=
  (congrMonus (.eqRefl _) (Common.congrEqb (sourceDigit_read q a r ha hr) (.eqRefl _))).eqTrans
    (source_support_at q a r ha hr)

/-- For two units, the digit operation performs addition modulo the stored order. -/
theorem packet_digit_product_units (q a u r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hu : Γ ⊢[PRAAx] lt u q) (hr : Γ ⊢[PRAAx] lt r q)
    (huUnit : Γ ⊢[PRAAx] gcd u q ≐ one) (hrUnit : Γ ⊢[PRAAx] gcd r q ≐ one) :
    let T := entry (block q) a
    let C := sndT T
    Γ ⊢[PRAAx] entry C (rem (u*r) q) ≐
      succ (rem (monus (entry C u) one+monus (entry C r) one) (fstT T)) :=
  (packet_digit_product q a u r hq ha hu hr).eqTrans
    (digitMul_units _ _ _ ((packet_support q a u ha hu).eqTrans (eqb_of_eq huUnit))
      ((packet_support q a r ha hr).eqTrans (eqb_of_eq hrUnit)))

/-- The translated digit vanishes when the second residue is a nonunit. -/
theorem packet_digit_product_nonunit (q a u r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hu : Γ ⊢[PRAAx] lt u q) (hr : Γ ⊢[PRAAx] lt r q)
    (hrNonunit : Γ ⊢[PRAAx] neg (gcd r q ≐ one)) :
    Γ ⊢[PRAAx] entry (sndT (entry (block q) a)) (rem (u*r) q) ≐ zero :=
  (packet_digit_product q a u r hq ha hu hr).eqTrans
    (digitMul_zero_right _ _ _ ((packet_support q a r ha hr).eqTrans (eqb_of_ne hrNonunit)))

private def entryBody : PTm 2 := entry (var 1) (var 0)

/-- Sum the exact scheduled character table over one full residue cycle. -/
def cycleSum (C q h p : PTm n) : PTm n := sum entryBody q (valueTable C q h p)

private def cycleData (C q h p u : PTm n) : PTm n := pack ![u,q,C,h,p]

private def unitProjection : PTm 1 := projections 5 0
private def modulusProjection : PTm 1 := projections 5 1

private def readField (j : Fin 5) (x : PTm n) : PTm n := at1 (projections 5 j) x

private theorem subst_readField {m : ℕ} (σ : Fin n → PTm m) (j : Fin 5) (x : PTm n) :
    Syn.subst σ (readField j x) = readField j (Syn.subst σ x) := at1_subst _ _ _

private def cycleBody : PTm 2 :=
  valueRow (readField 2 (var 1)) (readField 3 (var 1)) (readField 4 (var 1)) (var 0)

private def rotatedBody : PTm 2 :=
  rotatedRow (readField 2 (var 1)) (readField 3 (var 1)) (readField 4 (var 1)) (readField 0 (var 1)) (var 0)

/-- Sum the exact observations of the rotated digits, at the original precision. -/
def rotatedCycle (C q h p u : PTm n) : PTm n := sum rotatedBody q (cycleData C q h p u)

private theorem subst_cycleData {m : ℕ} (σ : Fin n → PTm m) (C q h p u : PTm n) :
    Syn.subst σ (cycleData C q h p u) =
      cycleData (Syn.subst σ C) (Syn.subst σ q) (Syn.subst σ h) (Syn.subst σ p) (Syn.subst σ u) := by
  simp only [cycleData,subst_pack]
  apply congrArg pack
  funext r
  fin_cases r <;> rfl

private theorem cycleBody_at (C q h p u r : PTm n) :
    Γ ⊢[PRAAx] inst2 cycleBody r (cycleData C q h p u) ≐ valueRow C h p r := by
  simp only [inst2,cycleBody,subst_valueRow,subst_readField,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold readField cycleData
  ipra_congr (valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [projections_pack ![u,q,C,h,p] 2,projections_pack ![u,q,C,h,p] 3,
      projections_pack ![u,q,C,h,p] 4,.eqRefl r]

private theorem rotatedBody_at (C q h p u r : PTm n) :
    Γ ⊢[PRAAx] inst2 rotatedBody r (cycleData C q h p u) ≐ rotatedRow C h p u r := by
  simp only [inst2,rotatedBody,subst_rotatedRow,subst_readField,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold readField cycleData
  ipra_congr (rotatedRow (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
    [projections_pack ![u,q,C,h,p] 2,projections_pack ![u,q,C,h,p] 3,
      projections_pack ![u,q,C,h,p] 4,projections_pack ![u,q,C,h,p] 0,.eqRefl r] using [subst_rotatedRow]

private theorem cycleBody_sum (C q h p u : PTm n) :
    Γ ⊢[PRAAx] sum cycleBody q (cycleData C q h p u) ≐ cycleSum C q h p := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  have hc : Syn.shift (cycleData C q h p u) =
      cycleData (Syn.shift C) (Syn.shift q) (Syn.shift h) (Syn.shift p) (Syn.shift u) := by
    simp only [Syn.shift,subst_cycleData]
  have ht : Syn.shift (valueTable C q h p) = valueTable (Syn.shift C) (Syn.shift q) (Syn.shift h) (Syn.shift p) := by
    simp only [Syn.shift,subst_valueTable]
  rw [hc,ht]
  simp only [entryBody,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact (cycleBody_at (Syn.shift C) (Syn.shift q) (Syn.shift h) (Syn.shift p) (Syn.shift u) (var 0)).eqTrans
    (valueTable_entry (Syn.shift C) (Syn.shift q) (Syn.shift h) (Syn.shift p) (var 0) Prf.hyp0).eqSymm

private theorem multiplyBody_at (C q h p u r : PTm n) :
    Γ ⊢[PRAAx] inst2 (mulBody unitProjection modulusProjection) r (cycleData C q h p u) ≐ rem (u*r) q := by
  rw [mul_body_at]
  exact congrAp2 remF (congrMul (projections_pack ![u,q,C,h,p] 0) (.eqRefl r))
    (projections_pack ![u,q,C,h,p] 1)

/-- The retained packet's rotated and original cycle sums are exactly equal in iPRA. -/
theorem packet_rotated_cycle (q a p u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hu : Γ ⊢[PRAAx] lt u q) (hg : Γ ⊢[PRAAx] gcd u q ≐ one) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] rotatedCycle (sndT T) q (fstT T) p u ≐ cycleSum (sndT T) q (fstT T) p := by
  let T := entry (block q) a
  let C := sndT T
  let h := fstT T
  let x := cycleData C q h p u
  let d := unitProjection
  let m := modulusProjection
  have hqField : Γ ⊢[PRAAx] inst1 m x ≐ q := projections_pack ![u,q,C,h,p] 1
  have huField : Γ ⊢[PRAAx] inst1 d x ≐ u := projections_pack ![u,q,C,h,p] 0
  have hq2 := le_congr (.eqRefl two) hqField.eqSymm (modulus_at_least_two q a hq ha)
  have huq := (congrGcd huField hqField).eqTrans hg
  have he := sum_permutation cycleBody d m x hq2 huq
  have hW : Γ ⊢[PRAAx] sum (mappedBody cycleBody (mulBody d m)) q x ≐ sum cycleBody q x := by
    exact (sum_index_congr _ hqField.eqSymm (.eqRefl x)).eqTrans
      (he.eqTrans (sum_index_congr _ hqField (.eqRefl x)))
  refine (GaussianRationalFiniteSum.sum_congr_bounded rotatedBody (mappedBody cycleBody (mulBody d m)) q x x ?_).eqTrans
    (hW.eqTrans (cycleBody_sum C q h p u))
  refine .allI (.impI ?_)
  let L := lt (var 0) (Syn.shift q)
  let q' := Syn.shift q
  let a' := Syn.shift a
  let p' := Syn.shift p
  let u' := Syn.shift u
  let T' := entry (block q') a'
  let C' := sndT T'
  let h' := fstT T'
  have hx : Syn.shift x = cycleData C' q' h' p' u' := by
    simp only [x,C,h,T,C',h',T',q',a',p',u',Syn.shift,subst_cycleData,subst_entry,subst_block,subst_fstT,subst_sndT]
  rw [hx,inst2_mappedBody]
  have hq' := (Common.pos_shift hq).wk (ψ := L)
  have hu' := (Order.shift_lt hu).wk (ψ := L)
  have ha' : L :: Γ.map Fm.shift ⊢[PRAAx] lt a' (count q') := by
    simpa only [q',a',Syn.shift,subst_count] using (Order.shift_lt ha).wk (ψ := L)
  have hr : L :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) q' := Prf.hyp0
  have hm' := multiplyBody_at (Γ := L :: Γ.map Fm.shift) C' q' h' p' u' (var 0)
  have hVal := (congrInst2 cycleBody hm' (.eqRefl _)).eqTrans (cycleBody_at C' q' h' p' u' (rem (u' * var 0) q'))
  exact (rotatedBody_at C' q' h' p' u' (var 0)).eqTrans
    ((packet_row_rotation q' a' p' u' (var 0) hq' ha' hu' hr).eqSymm.eqTrans hVal.eqSymm)

/-- Exact cycle rotation at the literal precision of the scheduled Taylor coefficient.
The nonprincipal unit is computed from the actual retained packet. -/
theorem scheduled_rotated_cycle (q a J s j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q)) :
    let T := entry (block q) a
    let p := valuePrecision q J s j
    Γ ⊢[PRAAx] rotatedCycle (sndT T) q (fstT T) p (unitIndex q a) ≐ cycleSum (sndT T) q (fstT T) p := by
  have hu := unitIndex_spec q a ha
  exact packet_rotated_cycle q a (valuePrecision q J s j) (unitIndex q a) hq ha hu.andE₁ hu.andE₂.andE₂

/-- The exponent selected by the exact nonprincipal witness. -/
def selectedExponent (q a : PTm n) : PTm n :=
  monus (entry (sndT (entry (block q) a)) (unitIndex q a)) one

/-- The exact sampler at the retained nonprincipal exponent. -/
def selectedRoot (q a p : PTm n) : PTm n :=
  rootSample p (fstT (entry (block q) a)) (selectedExponent q a)

ipra_subst selectedExponent [subst_block,subst_entry,subst_unitIndex]
ipra_subst selectedRoot [subst_selectedExponent,subst_block,subst_entry,subst_rootSample]

theorem packet_exponent_lt (q a r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ha : Γ ⊢[PRAAx] lt a (count q)) (hr : Γ ⊢[PRAAx] lt r q) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] lt (monus (entry (sndT T) r) one) (fstT T) := by
  let T := entry (block q) a
  let h := totientT q
  have hh : Γ ⊢[PRAAx] h ≐ succ (pred h) := Order.phi_pos hq
  have he : Γ ⊢[PRAAx] fstT T ≐ h :=
    (congrFst (GeneratedExponentTables.block_entry q a ha)).eqTrans (fst_pair _ _)
  have hr' := Order.le_of_lt_succ (sourceDigit_lt q a r ha hr)
  have hb := Order.monus_le_of_le_add
    (le_congr (.eqRefl _) ((hh.eqTrans (succ_eq_add_one _)).eqTrans (add_comm _ _)) hr')
  exact lt_congr (.eqRefl _) (hh.eqSymm.eqTrans he.eqSymm) (Order.lt_succ_of_le hb)

/-- The selected exponent is strictly between zero and the actual order stored in the packet. -/
theorem selectedExponent_range (q a : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ha : Γ ⊢[PRAAx] lt a (count q)) :
    Γ ⊢[PRAAx] lt zero (selectedExponent q a) ⋏
      lt (selectedExponent q a) (fstT (entry (block q) a)) := by
  have hu := unitIndex_spec q a ha
  have he := sourceDigit_read q a (unitIndex q a) ha hu.andE₁
  exact .andI (Common.one_le_monus_of_lt _ _ (lt_congr (.eqRefl one) he.eqSymm hu.andE₂.andE₁))
    (packet_exponent_lt q a (unitIndex q a) hq ha hu.andE₁)

private theorem naturalPoint_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h]

private theorem rootSample_congr (p h : PTm n) {a b : PTm n} (hEq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] rootSample p h a ≐ rootSample p h b := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,.eqRefl h,hEq]

private theorem observation_positive (h p d : PTm n) (hd : Γ ⊢[PRAAx] nonzeroT d ≐ one) :
    Γ ⊢[PRAAx] observationOfDigit h p d ≐ rootSample p h (monus d one) := by
  let r := rootSample p h (monus d one)
  exact (qmul_congr (naturalPoint_congr hd) (.eqRefl r)).eqTrans
    ((qmul_commutative qone r).eqTrans (qmul_one_right r (rootSample_canonical _ _ _)))

private theorem observation_zero (h p d : PTm n) (hd : Γ ⊢[PRAAx] nonzeroT d ≐ zero) :
    Γ ⊢[PRAAx] observationOfDigit h p d ≐ qzero :=
  (qmul_congr (naturalPoint_congr hd) (.eqRefl _)).eqTrans (qmul_zero_left _)

private theorem bit_of_succ {a d : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ a) :
    Γ ⊢[PRAAx] nonzeroT d ≐ one := by
  have hb : Γ ⊢[PRAAx] neg (d ≐ zero) := .impI (succ_ne_zero' _ (hd.wk.eqSymm.eqTrans Prf.hyp0))
  exact Common.eqb_compl_one_of_ne hb

/-- The actual scheduled observation at the selected unit is the literal finite root sample. -/
theorem selectedRoot_entry (q a p : PTm n) (ha : Γ ⊢[PRAAx] lt a (count q)) :
    Γ ⊢[PRAAx] entry (valueTable (sndT (entry (block q) a)) q (fstT (entry (block q) a)) p)
      (unitIndex q a) ≐ selectedRoot q a p := by
  have hu := unitIndex_spec q a ha
  have hs := (packet_support q a _ ha hu.andE₁).eqTrans (eqb_of_eq hu.andE₂.andE₂)
  exact (valueTable_entry _ _ _ _ _ hu.andE₁).eqTrans (observation_positive _ _ _ hs)

/-- The pointwise product error required of the literal finite root sampler.
It concerns the fixed selected exponent and every live second exponent. -/
def rootProductBound (p h e A D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift h) ⟶
    distanceBounded
      (qmul (rootSample (Syn.shift p) (Syn.shift h) (Syn.shift e)) (rootSample (Syn.shift p) (Syn.shift h) (var 0)))
      (rootSample (Syn.shift p) (Syn.shift h) (rem (Syn.shift e+var 0) (Syn.shift h)))
      (Syn.shift A) (Syn.shift D))

ipra_subst rootProductBound [Syn.subst_shift,Syn.shift_subst,subst_rootSample,subst_distanceBounded]

private theorem rootProductBound_at (p h e A D r : PTm n)
    (E : Γ ⊢[PRAAx] rootProductBound p h e A D) (hr : Γ ⊢[PRAAx] lt r h) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rootSample p h e) (rootSample p h r))
      (rootSample p h (rem (e+r) h)) A D := by
  have h := E.allE r
  simp only [Fm.subst_imp,subst_lt,subst_distanceBounded,GaussianRationalHorner.subst_qmul,
    subst_rootSample,subst_ap2,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at h
  exact .impE h hr

private theorem packet_row_product_error (q a p r A D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hr : Γ ⊢[PRAAx] lt r q) (hD : Γ ⊢[PRAAx] le one D)
    (err : Γ ⊢[PRAAx] rootProductBound p (fstT (entry (block q) a)) (selectedExponent q a) A D) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] distanceBounded (qmul (selectedRoot q a p) (valueRow (sndT T) (fstT T) p r))
      (rotatedRow (sndT T) (fstT T) p (unitIndex q a) r) A D := by
  let T := entry (block q) a
  let h := fstT T
  let C := sndT T
  let u := unitIndex q a
  let R := selectedRoot q a p
  let d := entry C r
  let t := entry C (rem (u*r) q)
  let v := rem (selectedExponent q a+monus d one) h
  have hu := unitIndex_spec q a ha
  have hrot := packet_row_rotation q a p u r hq ha hu.andE₁ hr
  have hs := packet_support q a r ha hr
  refine .orE (eq_or_ne (gcd r q) one) ?_ ?_
  · have he : (gcd r q ≐ one) :: Γ ⊢[PRAAx] t ≐ succ v :=
      packet_digit_product_units q a u r hq.wk ha.wk hu.andE₁.wk hr.wk hu.andE₂.andE₂.wk Prf.hyp0
    have hRight : _ ⊢[PRAAx] rotatedRow C h p u r ≐ rootSample p h v :=
      hrot.wk.eqSymm.eqTrans ((observation_positive h p t (bit_of_succ he)).eqTrans
        (rootSample_congr p h ((congrMonus he (.eqRefl one)).eqTrans
          ((succ_monus_succ v zero).eqTrans (monus_zero _)))))
    have hLeft : (gcd r q ≐ one) :: Γ ⊢[PRAAx] qmul R (valueRow C h p r) ≐
        qmul R (rootSample p h (monus d one)) :=
      qmul_congr (.eqRefl _) (observation_positive h p d (hs.wk.eqTrans (eqb_of_eq Prf.hyp0)))
    have hErr := rootProductBound_at (Γ := (gcd r q ≐ one) :: Γ) p h (selectedExponent q a) A D (monus d one) err.wk
      (packet_exponent_lt q a r hq.wk ha.wk hr.wk)
    exact distance_congr hLeft.eqSymm hRight.eqSymm (.eqRefl _) (.eqRefl _) hErr
  · have he : neg (gcd r q ≐ one) :: Γ ⊢[PRAAx] t ≐ zero :=
      packet_digit_product_nonunit q a u r hq.wk ha.wk hu.andE₁.wk hr.wk Prf.hyp0
    have hRight : neg (gcd r q ≐ one) :: Γ ⊢[PRAAx] rotatedRow C h p u r ≐ qzero :=
      hrot.wk.eqSymm.eqTrans (observation_zero h p t ((congrMonus (.eqRefl _) (eqb_of_eq he)).eqTrans (monus_self _)))
    have hLeft : neg (gcd r q ≐ one) :: Γ ⊢[PRAAx] qmul R (valueRow C h p r) ≐ qzero :=
      (qmul_congr (.eqRefl _) (observation_zero h p d (hs.wk.eqTrans (eqb_of_ne Prf.hyp0)))).eqTrans
        (qmul_zero_right R)
    exact distance_congr hLeft.eqSymm hRight.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hD.wk (zero_le A) (distance_refl_zero qzero D hD.wk))

/-- The actual period has the expected cancellation bound in iPRA once
the literal sampler supplies multiplication accuracy and nontriviality. -/
theorem packetCycle_bound (q a p A D B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (apart : Γ ⊢[PRAAx] lower (qsub (selectedRoot q a p) qone) one B)
    (err : Γ ⊢[PRAAx] rootProductBound p (fstT (entry (block q) a)) (selectedExponent q a) A D) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) p) (q*A*B) D := by
  let T := entry (block q) a
  let C := sndT T
  let h := fstT T
  let u := unitIndex q a
  let R := selectedRoot q a p
  let x := cycleData C q h p u
  have hu := unitIndex_spec q a ha
  have hsum := cycleBody_sum (Γ := Γ) C q h p u
  have hrotate := (packet_rotated_cycle q a p u hq ha hu.andE₁ hu.andE₂.andE₂).eqTrans hsum.eqSymm
  refine bound_congr hsum (.eqRefl _) (.eqRefl _)
    (cancellation_of_rotation cycleBody rotatedBody q x x R A D B hD hB hrotate apart ?_)
  refine .allI (.impI ?_)
  let L := lt (var 0) (Syn.shift q)
  let q' := Syn.shift q
  let a' := Syn.shift a
  let p' := Syn.shift p
  let u' := unitIndex q' a'
  let T' := entry (block q') a'
  let C' := sndT T'
  let h' := fstT T'
  let R' := selectedRoot q' a' p'
  let x' := cycleData C' q' h' p' u'
  have hx : Syn.shift x = x' := by
    simp only [x,C,h,T,q',a',p',u',T',C',h',x',u,Syn.shift,subst_cycleData,subst_entry,subst_block,
      subst_fstT,subst_sndT,subst_unitIndex]
  have hR : Syn.shift R = R' := by simp only [R,R',q',a',p',Syn.shift,subst_selectedRoot]
  rw [shift_pairT,hx,hR]
  have hq' := (Common.pos_shift hq).wk (ψ := L)
  have ha' : L :: Γ.map Fm.shift ⊢[PRAAx] lt a' (count q') := by
    simpa only [q',a',Syn.shift,subst_count] using (Order.shift_lt ha).wk (ψ := L)
  have hD' : L :: Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D) := (Order.shift_one_le hD).wk
  have hr : L :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) q' := Prf.hyp0
  have he : L :: Γ.map Fm.shift ⊢[PRAAx] rootProductBound p' h' (selectedExponent q' a') (Syn.shift A) (Syn.shift D) := by
    simpa only [Fm.shift,Syn.shift,subst_rootProductBound,subst_fstT,subst_entry,subst_block,
      subst_selectedExponent,p',h',T',q',a'] using err.shift.wk
  have hp := packet_row_product_error q' a' p' (var 0) (Syn.shift A) (Syn.shift D) hq' ha' hr hD' he
  have hleft := (multiply_body_at (Γ := L :: Γ.map Fm.shift) cycleBody R' (var 0) x').eqTrans
    (qmul_congr (.eqRefl _) (cycleBody_at C' q' h' p' u' (var 0)))
  exact distance_congr hleft.eqSymm (rotatedBody_at C' q' h' p' u' (var 0)).eqSymm (.eqRefl _) (.eqRefl _) hp

/-- The cycle cancellation error is available at the actual scheduled Taylor value precision. -/
theorem scheduledCycle_bound (q a J s j A D B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (apart : Γ ⊢[PRAAx] lower (qsub (selectedRoot q a (valuePrecision q J s j)) qone) one B)
    (err : Γ ⊢[PRAAx] rootProductBound (valuePrecision q J s j) (fstT (entry (block q) a))
      (selectedExponent q a) A D) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) (valuePrecision q J s j)) (q*A*B) D :=
  packetCycle_bound q a (valuePrecision q J s j) A D B hq ha hD hB apart err

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCycle
