import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnReindex
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication

/-! The original augmented character column at a nonidentity unit is
small at the original cyclic-root precision. Its rotation is supplied
by the computed separator and exactly reindexes the same fold. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterColumnCancellation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (count subst_count block)
open RawExponentTableProgram (totientT rawDigit subst_rawDigit)
open RawCharacterVerifier (nonzeroT digitMulT)
open ChangedLevelExponentPacketValidity (sourceDigit_read digitMul_units)
open ChangedLevelPrimeIdentity (root_at_zero)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision separationDenominator separation_denominator_positive)
open CharacterCyclicRootMultiplication (cyclicProductBudget cyclic_root_product)
open CharacterCycleCancellation (cancellation_of_rotation)
open GaussianRationalMetric (distanceBounded bounded qsub)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalPermutationSum (mappedBody)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono)
open RetainedCharacterRawProduct (support_at)
open RetainedCharacterPrincipalCode (principal_digit)
open RetainedCharacterAugmentedTable (augmentedRaw augmented_retained augmented_principal augmented_laws translate translate_at)
open RetainedCharacterColumn (characterColumn)
open RetainedCharacterColumnSeparation (sample_unit_root separated_column_sample)
open RetainedCharacterSeparator (ordinal)
open RetainedCharacterColumnReindex (augmentedSample subst_augmentedSample augmented_sample_retained augmented_sample_principal
  data subst_data sampleBody sample_body_at translationBody translated_sample_at augmented_sum column_reindex)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev digit (q a u : PTm n) : PTm n := rawDigit (augmentedRaw q a) (totientT q) (rem u q)

private abbrev exponent (q a u : PTm n) : PTm n := monus (digit q a u) one

private theorem digit_congr (q r : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] rawDigit A (totientT q) r ≐ rawDigit B (totientT q) r := by
  ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
    with [h,.eqRefl (totientT q),.eqRefl r] using [subst_rawDigit]

private theorem root_congr (p h : PTm n) {r s : PTm n} (hr : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] rootSample p h r ≐ rootSample p h s := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,.eqRefl h,hr] using [subst_rootSample]

private theorem order_positive (q : PTm n) (hq : Γ ⊢[PRAAx] le two q) : Γ ⊢[PRAAx] le one (totientT q) :=
  le_congr (.eqRefl _) (phi_pos (Common.pos_of_two_le hq)).eqSymm (Common.succ_le_succ (zero_le _))

private theorem exponent_lt (q a u : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] lt (exponent q a u) (totientT q) := by
  let h := totientT q
  have hpos := phi_pos (Common.pos_of_two_le hq)
  have hd : Γ ⊢[PRAAx] lt (digit q a u) (succ h) := rem_lt' (Common.pos_of_succ (.eqRefl (succ h))) _
  have m := LeanProofs.IPRA.Order.monus_le_of_le_add
    (le_congr (.eqRefl _) ((hpos.eqTrans (succ_eq_add_one _)).eqTrans (add_comm _ _)) (LeanProofs.IPRA.Order.le_of_lt_succ hd))
  exact lt_congr (.eqRefl _) hpos.eqSymm (LeanProofs.IPRA.Order.lt_succ_of_le m)

/-- At a unit the augmented observation is the original root sample at
its literal exponent, with the same totient also for the principal row. -/
theorem augmented_sample_root (q p u a : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (ha : Γ ⊢[PRAAx] lt a (succ (count q))) :
    Γ ⊢[PRAAx] augmentedSample q p u a ≐ rootSample p (totientT q) (exponent q a u) := by
  let r := rem u q
  let m := totientT q
  let pos := Common.pos_of_two_le hq
  have hr := rem_lt' pos u
  refine .orE (LeanProofs.IPRA.Order.lt_succ_cases ha) ?_ ?_
  · have d := (digit_congr q r (augmented_retained q a Prf.hyp0)).eqTrans
      (sourceDigit_read q a r Prf.hyp0 hr.wk).eqSymm
    exact (augmented_sample_retained q p u a Prf.hyp0).eqTrans ((sample_unit_root q a p u hq.wk hu.wk Prf.hyp0).eqTrans
      (root_congr p m (congrMonus d.eqSymm (.eqRefl one))))
  · let Δ := (a ≐ count q) :: Γ
    have eq : Δ ⊢[PRAAx] a ≐ count q := Prf.hyp0
    have read : Δ ⊢[PRAAx] augmentedSample q p u a ≐ augmentedSample q p u (count q) := by
      ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl q,.eqRefl p,.eqRefl u,eq] using [subst_augmentedSample]
    have principal : Δ ⊢[PRAAx] naturalPoint (eqb (gcd u q) one) ≐ qone := by
      change Δ ⊢[PRAAx] naturalPoint (eqb (gcd u q) one) ≐ naturalPoint one
      ipra_congr (naturalPoint (var 0) : PTm 1) with [eqb_of_eq hu.wk] using [subst_naturalPoint]
    have d := (digit_congr q r (augmented_principal q a eq)).eqTrans
      ((principal_digit q r pos.wk hr.wk).eqTrans (eqb_of_eq (Euler.cop_rem hq.wk hu.wk)))
    have e := (congrMonus d (.eqRefl one)).eqTrans (monus_self one)
    exact read.eqTrans ((augmented_sample_principal q p u).eqTrans (principal.eqTrans
      ((root_at_zero p m (order_positive q hq.wk)).eqSymm.eqTrans (root_congr p m e.eqSymm))))

private theorem unit_bit (q a u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (ha : Γ ⊢[PRAAx] lt a (succ (count q))) :
    Γ ⊢[PRAAx] nonzeroT (digit q a u) ≐ one :=
  (support_at q (augmentedRaw q a) (rem u q) (augmented_laws q a hq ha) (rem_lt' (Common.pos_of_two_le hq) u)).eqTrans
    (eqb_of_eq (Euler.cop_rem hq hu))

/-- One translated column entry approximates the product of the two
actual finite samples, at the unchanged cyclic-root error radius. -/
theorem translated_sample_error (q p u a b t : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (ha : Γ ⊢[PRAAx] lt a (succ (count q)))
    (hb : Γ ⊢[PRAAx] lt b (succ (count q))) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (augmentedSample q p u b) (augmentedSample q p u a))
      (augmentedSample q p u (translate q a b)) cyclicProductBudget (pw two t) := by
  let m := totientT q
  let c := translate q a b
  have e := translate_at q a b (rem u q) hq ha hb (rem_lt' (Common.pos_of_two_le hq) u)
  have units := digitMul_units m (digit q a u) (digit q b u) (unit_bit q a u hq hu ha) (unit_bit q b u hq hu hb)
  have ec : Γ ⊢[PRAAx] exponent q c u ≐ rem (exponent q a u+exponent q b u) m :=
    (congrMonus (e.andE₂.eqTrans units) (.eqRefl one)).eqTrans ((succ_monus_succ _ zero).eqTrans (monus_zero _))
  have left := (qmul_commutative (Γ := Γ) (augmentedSample q p u b) (augmentedSample q p u a)).eqTrans
    (qmul_congr (augmented_sample_root q p u a hq hu ha) (augmented_sample_root q p u b hq hu hb))
  have right := (augmented_sample_root q p u c hq hu e.andE₁).eqTrans (root_congr p m ec)
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (cyclic_root_product p m (exponent q a u) (exponent q b u) t (order_positive q hq)
      (exponent_lt q a u hq) (exponent_lt q b u hq) hp)

private theorem shift_budget : Syn.shift (cyclicProductBudget : PTm n) = (cyclicProductBudget : PTm (n+1)) := by
  simp [Syn.shift,cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
    pw,subst_ap2,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

/-- The actual augmented column at a unit distinct from the identity is
bounded in iPRA, with its rotation constructed from the original table. -/
theorem nonidentity_column_bound (q p u t : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (hne : Γ ⊢[PRAAx] neg (rem u q ≐ rem one q))
    (ht : Γ ⊢[PRAAx] le (separationPrecision (totientT q)) t)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] bounded (characterColumn q p u)
      (succ (count q)*cyclicProductBudget*separationDenominator (totientT q)) (pw two t) := by
  let N := succ (count q)
  let b := ordinal q u
  let x := data q p u b
  let R := augmentedSample q p u b
  let D := pw two t
  let B := separationDenominator (totientT q)
  have h := separated_column_sample q p u t hq hu hne ht hp
  have hb : Γ ⊢[PRAAx] lt b N := Common.lt_succ_of_le (le_of_lt h.andE₁)
  have apart := lower_congr (qsub_congr (augmented_sample_retained q p u b h.andE₁).eqSymm (.eqRefl qone))
    (.eqRefl one) (.eqRefl B) h.andE₂
  have rotate := (column_reindex q p u b hq hb).eqTrans (augmented_sum q p u b).eqSymm
  have hbpos := separation_denominator_positive (totientT q) (order_positive q hq)
  refine bound_congr (augmented_sum q p u b) (.eqRefl _) (.eqRefl _)
    (cancellation_of_rotation sampleBody (mappedBody sampleBody translationBody) N x x R cyclicProductBudget D B
      (unit_positive t) hbpos rotate apart ?_)
  refine .allI (.impI ?_)
  let q' := Syn.shift q
  let p' := Syn.shift p
  let u' := Syn.shift u
  let b' := Syn.shift b
  let t' := Syn.shift t
  let x' := data q' p' u' b'
  let R' := augmentedSample q' p' u' b'
  let a : PTm (n+1) := var 0
  let Δ := lt a (succ (count q')) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le two q' := by
    simpa only [Δ,a,q',Syn.shift,PTm.subst_succ,PTm.subst_zero] using
      (LeanProofs.IPRA.Order.shift_le hq).wk (ψ := lt a (succ (count q')))
  have hu' : Δ ⊢[PRAAx] gcd u' q' ≐ one := (Gcd.shift_coprime hu).wk
  have hb' : Δ ⊢[PRAAx] lt b' (succ (count q')) := by
    simpa only [Δ,a,b',q',N,Syn.shift,PTm.subst_succ,subst_count] using
      (LeanProofs.IPRA.Order.shift_lt hb).wk (ψ := lt a (succ (count q')))
  have hp' : Δ ⊢[PRAAx] le (phasePrecisionFloor t') p' := by
    simpa [Δ,a,t',p',phasePrecisionFloor,Syn.shift] using
      (LeanProofs.IPRA.Order.shift_le hp).wk (ψ := lt a (succ (count q')))
  have ha : Δ ⊢[PRAAx] lt a (succ (count q')) := Prf.hyp0
  have left := (multiply_body_at (Γ := Δ) sampleBody R' a x').eqTrans
    (qmul_congr (.eqRefl R') (sample_body_at q' p' u' b' a))
  have right := translated_sample_at (Γ := Δ) q' p' u' b' a
  have out := distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (translated_sample_error q' p' u' a b' t' hq' hu' ha hb' hp')
  have hx : Syn.shift x = x' := by simp only [x,x',q',p',u',b',Syn.shift,subst_data]
  have hR : Syn.shift R = R' := by simp only [R,R',q',p',u',b',Syn.shift,subst_augmentedSample]
  have hN : Syn.shift N = succ (count q') := by simp only [N,q',Syn.shift,PTm.subst_succ,subst_count]
  rw [hN,shift_pairT,hR,hx,shift_budget]
  simpa only [Δ,a,x',D,t',Syn.shift,subst_ap2,PTm.subst_succ,PTm.subst_zero] using out

private def columnNumerator (q : PTm n) : PTm n :=
  succ (count q)*cyclicProductBudget*separationDenominator (totientT q)

/-- Precision for any requested dyadic error on a nonidentity unit column. -/
def columnPrecision (q s : PTm n) : PTm n :=
  separationPrecision (totientT q)+GaussianRootSchedule.binaryLength (columnNumerator q)+s


ipra_subst columnNumerator [subst_count,cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget,separationDenominator,CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor,RawExponentTableProgram.subst_totientT,pw,subst_ap2,
  two,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

ipra_subst columnPrecision [subst_columnNumerator,separationPrecision,GaussianRootSchedule.subst_binaryLength,
  CharacterRootQuarterProduct.fourthPowerBudget,CharacterRootComplement.complementProductBudget,
  CharacterRootPhaseCutoffs.productBudget,CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor,RawExponentTableProgram.subst_totientT,pw,subst_ap2,
  two,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem column_budget (q s : PTm n) :
    Γ ⊢[PRAAx] le (columnNumerator q*pw two s) (one*pw two (columnPrecision q s)) := by
  let l := GaussianRootSchedule.binaryLength (columnNumerator q)
  have h := (GaussianRootSchedule.binary_length_correct (Γ := Γ) (columnNumerator q)).andE₁
  have hp : Γ ⊢[PRAAx] le (l+s) (columnPrecision q s) := by
    unfold columnPrecision
    exact le_congr (.eqRefl _) (by dsimp only [l]; ipra_ring)
      (le_add_left (l+s) (separationPrecision (totientT q)))
  exact le_trans
    (le_congr (.eqRefl _) (pw_add two l s).eqSymm (mul_le_mul_right (pw two s) h))
    (le_congr (.eqRefl _) (one_mul _).eqSymm (pw_le_pw_exp (le_succ_self one) hp))

/-- The original nonidentity unit column has any prescribed dyadic
error at the computed common root clock. -/
theorem nonidentity_column_dyadic (q p u s : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (hne : Γ ⊢[PRAAx] neg (rem u q ≐ rem one q))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p) :
    Γ ⊢[PRAAx] bounded (characterColumn q p u) one (pw two s) := by
  let t := columnPrecision q s
  have ht : Γ ⊢[PRAAx] le (separationPrecision (totientT q)) t :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  exact bounded_radius_mono _ _ _ _ _ (unit_positive t) (unit_positive s) (column_budget q s)
    (nonidentity_column_bound q p u t hq hu hne ht hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterColumnCancellation
