import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication

/-!
# Multiplication of the literal retained character samples

At a unit, the live exponent digit rounds the original Machin root.
The exact source multiplication check identifies the target wrapped
exponent. Nonunit rows vanish exactly.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelSampleProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPeriodicSums (row_radius_at)
open CharacterMeanZeroTable (rowBody row_body_at)
open CharacterRootObservation (rootSample rootSample_canonical subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterCyclicRootMultiplication (cyclicProductBudget cyclic_root_product)
open CorrectedCharacterAbel (retained_original_radius)
open GeneratedExponentTables (block count block_entry)
open RawExponentTableProgram (totientT)
open RawCharacterVerifier (nonzeroT digitMulT)
open ChangedLevelExponentPacketValidity (source_support_at sourceDigit_read source_product_at digitMul_units)
open ChangedLevelUnitProducts (unit_rem_product)
open ChangedLevelCharacterSamples (sample table_sample_at)
open ChangedLevelPrimePrefix (source_sample_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_digit (q ordinal N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] gcd N q ≐ one) :
    Γ ⊢[PRAAx] nonzeroT (entry (sndT (entry (block q) ordinal)) (rem N q)) ≐ one := by
  let r := rem N q
  have hr := rem_lt' hq N
  have hru := (gcd_rem hq N).eqTrans hu
  exact (congrMonus (.eqRefl one)
    (Common.congrEqb (sourceDigit_read q ordinal r hi hr) (.eqRefl zero))).eqTrans
      ((source_support_at q ordinal r hi hr).eqTrans (eqb_of_eq hru))

private theorem root_at (q ordinal c N : PTm n)
    (h : Γ ⊢[PRAAx] nonzeroT (entry (sndT (entry (block q) ordinal)) (rem N q)) ≐ one) :
    let T := entry (block q) ordinal
    Γ ⊢[PRAAx] sample q ordinal c N ≐ rootSample c (fstT T) (monus (entry (sndT T) (rem N q)) one) := by
  let T := entry (block q) ordinal
  let d := entry (sndT T) (rem N q)
  let ζ := rootSample c (fstT T) (monus d one)
  have e : Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint (nonzeroT d) ≐ qone := by
    change Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint (nonzeroT d) ≐
      StandardGaussianFiniteFolds.naturalPoint one
    ipra_congr (StandardGaussianFiniteFolds.naturalPoint (var 0) : PTm 1)
      with [h] using [NonprincipalExponentCoefficient.subst_naturalPoint]
  exact (qmul_congr e (.eqRefl ζ)).eqTrans ((qmul_commutative qone ζ).eqTrans
    (GaussianReciprocalHorner.qmul_one_right ζ (rootSample_canonical _ _ _)))

theorem sample_radius (q ordinal p N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] bounded (sample q ordinal p N) (pw (num 3) (num 8)) one := by
  let T := entry (block q) ordinal
  let V := NonprincipalExponentCoefficient.valueTable (sndT T) q (fstT T) p
  have bound := retained_original_radius q ordinal p (Common.one_le_of_pos hq) hi
  have oneAt : Γ ⊢[PRAAx] bounded (entry V (rem N q)) (pw (num 3) (num 8)) one := by
    simpa only [row_body_at] using
      row_radius_at rowBody q V (pw (num 3) (num 8)) one (rem N q) bound (rem_lt' hq N)
  exact bound_congr (table_sample_at q ordinal p N hq) (.eqRefl _) (.eqRefl _) oneAt

private theorem digit_mul_congr (h : PTm n) {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] digitMulT h a b ≐ digitMulT h a' b' := by
  have na := congrMonus (.eqRefl one) (Common.congrEqb ha (.eqRefl zero))
  have nb := congrMonus (.eqRefl one) (Common.congrEqb hb (.eqRefl zero))
  have e := congrAdd (congrMonus ha (.eqRefl one)) (congrMonus hb (.eqRefl one))
  exact congrMul (congrMul na nb) (congrAdd (.eqRefl one) (congrAp2 remF e (.eqRefl h)))

private theorem unit_product (q ordinal c N M s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hn : Γ ⊢[PRAAx] gcd N q ≐ one) (hm : Γ ⊢[PRAAx] gcd M q ≐ one)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] distanceBounded (qmul (sample q ordinal c N) (sample q ordinal c M))
      (sample q ordinal c (N*M)) cyclicProductBudget (unit s) := by
  let T := entry (block q) ordinal
  let C := sndT T
  let r := rem N q
  let t := rem M q
  let h := totientT q
  let x := monus (entry C r) one
  let y := monus (entry C t) one
  let j := rem (r*t) q
  have ht := rem_lt' hq M
  have hr := rem_lt' hq N
  have hnbit := unit_digit q ordinal N hq hi hn
  have hmbit := unit_digit q ordinal M hq hi hm
  have hrem : Γ ⊢[PRAAx] rem (N*M) q ≐ j :=
    rem_mul_congr_both hq (Division.rem_idempotent hq).eqSymm (Division.rem_idempotent hq).eqSymm
  have digit : Γ ⊢[PRAAx] entry C (rem (N*M) q) ≐ digitMulT h (entry C r) (entry C t) := by
    have aligned : Γ ⊢[PRAAx]
        digitMulT h (RawExponentTableProgram.rawDigit (GeneratedExponentTables.rawAt q ordinal) h r)
          (RawExponentTableProgram.rawDigit (GeneratedExponentTables.rawAt q ordinal) h t) ≐
        digitMulT h (entry C r) (entry C t) := by
      exact digit_mul_congr h (sourceDigit_read q ordinal r hi hr).eqSymm (sourceDigit_read q ordinal t hi ht).eqSymm
    exact (entry_congr (.eqRefl C) hrem).eqTrans
      ((sourceDigit_read q ordinal j hi (rem_lt' hq (r*t))).eqTrans
        ((source_product_at q ordinal r t hi hr ht).eqTrans aligned))
  have exponent : Γ ⊢[PRAAx] monus (entry C (rem (N*M) q)) one ≐ rem (x+y) h :=
    (congrMonus (digit.eqTrans (digitMul_units h _ _ hnbit hmbit)) (.eqRefl _)).eqTrans
      ((succ_monus_succ _ _).eqTrans (monus_zero _))
  have H : Γ ⊢[PRAAx] fstT T ≐ h := (congrFst (block_entry q ordinal hi)).eqTrans (fst_pair _ _)
  have hpos := Common.one_le_of_pos (Order.phi_pos hq)
  have xr := lt_congr (.eqRefl _) H (RetainedCharacterCycle.packet_exponent_lt q ordinal r hq hi hr)
  have yr := lt_congr (.eqRefl _) H (RetainedCharacterCycle.packet_exponent_lt q ordinal t hq hi ht)
  have fN : Γ ⊢[PRAAx] sample q ordinal c N ≐ rootSample c h x :=
    (root_at q ordinal c N hnbit).eqTrans (by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl c,H,.eqRefl x])
  have fM : Γ ⊢[PRAAx] sample q ordinal c M ≐ rootSample c h y :=
    (root_at q ordinal c M hmbit).eqTrans (by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl c,H,.eqRefl y])
  have hprod := (gcd_rem hq (N*M)).eqSymm.eqTrans (.impE (unit_rem_product N M hq).andE₂ (.andI hn hm))
  have fP : Γ ⊢[PRAAx] sample q ordinal c (N*M) ≐ rootSample c h (rem (x+y) h) :=
    (root_at q ordinal c (N*M) (unit_digit q ordinal (N*M) hq hi hprod)).eqTrans (by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl c,H,exponent])
  exact distance_congr (qmul_congr fN fM).eqSymm fP.eqSymm (.eqRefl _) (.eqRefl _)
    (cyclic_root_product c h x y s hpos xr yr hc)

/-- A unit prime's literal character factor multiplies every retained row
at the same sampling clock. Nonunit rows and their products are zero. -/
theorem sample_product (q ordinal c N M s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hn : Γ ⊢[PRAAx] gcd N q ≐ one) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] distanceBounded (qmul (sample q ordinal c N) (sample q ordinal c M))
      (sample q ordinal c (N*M)) cyclicProductBudget (unit s) := by
  refine .orE (eq_or_ne (gcd M q) one) (unit_product q ordinal c N M s hq.wk hi.wk hn.wk Prf.hyp0 hc.wk) ?_
  let Δ := neg (gcd M q ≐ one) :: Γ
  have hp : Δ ⊢[PRAAx] neg (gcd (N*M) q ≐ one) := by
    refine .impI ?_
    have hr : (gcd (N*M) q ≐ one) :: Δ ⊢[PRAAx] gcd (rem (N*M) q) q ≐ one :=
      (gcd_rem hq.wk.wk (N*M)).eqTrans Prf.hyp0
    exact .impE Prf.hyp1 (Prf.impE (unit_rem_product N M hq.wk.wk).andE₁ hr).andE₂
  have zM : Δ ⊢[PRAAx] sample q ordinal c M ≐ qzero := source_sample_zero q ordinal c M hq.wk hi.wk Prf.hyp0
  have zP := source_sample_zero q ordinal c (N*M) hq.wk hi.wk hp
  have zL := (qmul_congr (.eqRefl (sample q ordinal c N)) zM).eqTrans (qmul_zero_right _)
  exact distance_radius_mono_same (unit_positive s) (zero_le _)
    (distance_congr zL.eqSymm zP.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianRationalPowerDifference.distance_refl_zero qzero (unit s) (unit_positive s)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelSampleProduct
