import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeFactor
import IPRADerivations.Analysis.Names.Rates.GaussianNamedDiagonalRate

/-!
# A regular name for the literal local Euler factor

The same retained character row, rounded real weight and phase used in
the finite prime-prefix identity give a primitive-recursive name for
the local correction. Uniform estimates allow the three source clocks
to be chosen independently.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelEulerFactorName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count subst_count)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open ChangedLevelCharacterSamples (sample table_sample_at)
open ChangedLevelSampleProduct (sample_radius)
open ChangedLevelPrimeFactor (primeSample subst_primeSample)
open NonprincipalExponentCoefficient (valueTable)
open ComplexQuarticVariation (weightedPhase weighted_phase_bound)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalReciprocal (qone bounded_product_one bounded_difference_one)
open GaussianRationalPowerAlgebra (unit_bounded norm_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (point_at_later)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q ordinal d b den : PTm n) : Fm PTm n :=
  le one q ⋏ lt ordinal (count q) ⋏ le one d ⋏ le one b ⋏ le one den

ipra_subst source [one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

def radius : PTm n := one+pw (num 3) (num 8)*num 3

def cost : PTm n := (productBudget+productBudget)*num 3+pw (num 3) (num 8)*num 32

ipra_subst cost [productBudget,pw,subst_ap2,one,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

def factor (q ordinal c K p d a b tpos tneg den : PTm n) : PTm n :=
  qsub qone (primeSample q ordinal c K p d a b tpos tneg den)

ipra_subst factor

private theorem phase_radius (K p d a b tpos tneg den : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den d) (num 3) one :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _)
      (mul_le_mul_left (num 3) (rw_le K a b d)))
    (weighted_phase_bound K p a b tpos tneg den d (.andI hd hden))

theorem factor_radius (q ordinal c K p d a b tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal d b den) :
    Γ ⊢[PRAAx] bounded (factor q ordinal c K p d a b tpos tneg den) radius one :=
  bounded_difference_one (unit_bounded qone norm_one)
    (bounded_product_one (sample_radius q ordinal c d (Common.pos_of_one_le h.andE₁) h.andE₂.andE₁)
      (phase_radius K p d a b tpos tneg den h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂))

private theorem character_near_floor (q ordinal c d r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor r) c) :
    Γ ⊢[PRAAx] distanceBounded (sample q ordinal c d) (sample q ordinal (phasePrecisionFloor r) d)
      productBudget (unit r) := by
  let p := phasePrecisionFloor r
  let T := entry (block q) ordinal
  let A := valueTable (sndT T) q (fstT T) c
  let B := valueTable (sndT T) q (fstT T) p
  have ht := RetainedCharacterTablePrecision.retained_table_distance q ordinal p c r hq ho (le_refl p) hc
  have near := GaussianRationalRiemannRefinement.term_distance_at CharacterMeanZeroTable.rowBody CharacterMeanZeroTable.rowBody
    q A B productBudget (unit r) (rem d q) ht (AnalyticNumberTheory.Multiplicative.rem_lt' hq d)
  rw [CharacterMeanZeroTable.row_body_at, CharacterMeanZeroTable.row_body_at] at near
  exact distance_congr (table_sample_at q ordinal c d hq) (table_sample_at q ordinal p d hq) (.eqRefl _) (.eqRefl _) near

private theorem phase_near_reference (r p K d a b tpos tneg den : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hp : Γ ⊢[PRAAx] le r p) (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den d)
      (ap2 RawCharacterNamedAnchorExponential.nameF r
        (RawCharacterNamedAnchorExponential.data d (coordinate a b tpos tneg den))) (num 16) (unit r) := by
  let f := RawCharacterNamedAnchorExponential.nameF
  let x := RawCharacterNamedAnchorExponential.data d (coordinate a b tpos tneg den)
  have cf := RawCharacterNamedAnchorExponential.name_regular d (coordinate a b tpos tneg den) hd
  have h₁ := distance_radius_mono_den (unit_positive r) (GaussianExponentialReference.unit_monotone hp)
    (RawCharacterNamedBaseProduct.raw_against_named p K d a b tpos tneg den hd hb hden hK)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ (ap2 f p x) _ _ _ _ (unit_positive r) h₁ (point_at_later f x r p cf hp))

/-- Independent actual factor observations at or beyond the requested
root, phase and weight clocks have a fixed uniform dyadic error. -/
theorem factor_distance (r q ordinal d a b tpos tneg den c K p c' K' p' : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal d b den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor r) c)
    (hc' : Γ ⊢[PRAAx] le (phasePrecisionFloor r) c')
    (hp : Γ ⊢[PRAAx] le r p) (hp' : Γ ⊢[PRAAx] le r p')
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) (hK' : Γ ⊢[PRAAx] le (rawClock p' b) K') :
    Γ ⊢[PRAAx] distanceBounded (factor q ordinal c K p d a b tpos tneg den)
      (factor q ordinal c' K' p' d a b tpos tneg den) cost (unit r) := by
  have hq := Common.pos_of_one_le h.andE₁
  have ho := h.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₁
  have hb := h.andE₂.andE₂.andE₂.andE₁
  have hden := h.andE₂.andE₂.andE₂.andE₂
  have hD : Γ ⊢[PRAAx] le one (unit r) := unit_positive r
  have χ₁ := character_near_floor q ordinal c d r hq ho hc
  have χ₂ := character_near_floor q ordinal c' d r hq ho hc'
  have χ := distance_triangle_same _ _ _ _ _ _ hD χ₁ (distance_symmetric _ _ _ _ hD χ₂)
  have w₁ := phase_near_reference r p K d a b tpos tneg den hd hb hden hp hK
  have w₂ := phase_near_reference r p' K' d a b tpos tneg den hd hb hden hp' hK'
  have w := distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] num 16+num 16 ≐ num 32) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD w₁ (distance_symmetric _ _ _ _ hD w₂))
  have mul := GaussianNameArithmetic.product_distance _ _ _ _ _ _ _ _ _ hD χ w
    (phase_radius K p d a b tpos tneg den hd hden) (sample_radius q ordinal c' d hq ho)
  have eq := GaussianRationalPowerDifference.distance_refl_zero qone (unit r) hD
  exact distance_congr (.eqRefl _) (.eqRefl _) (zero_add _) (.eqRefl _)
    (GaussianFastValueCut.distance_difference_same _ _ _ _ _ _ _ hD eq mul)

private def roughSample (r q ordinal d a b tpos tneg den : PTm n) : PTm n :=
  factor q ordinal (phasePrecisionFloor r) (rawClock r b) r d a b tpos tneg den

ipra_subst roughSample [rawClock,RawCharacterRealWeightAgreement.comparisonBit,
  GaussianFastValueCut.subst_exponent,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]

private def roughData (q ordinal d a b tpos tneg den : PTm n) : PTm n :=
  pack ![q,ordinal,d,a,b,tpos,tneg,den]

ipra_subst roughData [subst_pack]

private def field (j : Fin 8) (x : PTm n) : PTm n := at1 (projections 8 j) x

private theorem subst_field {m : ℕ} (j : Fin 8) (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

private def packed (r x : PTm n) : PTm n :=
  roughSample r (field 0 x) (field 1 x) (field 2 x) (field 3 x)
    (field 4 x) (field 5 x) (field 6 x) (field 7 x)

ipra_subst packed [subst_field]

private def roughF : PR 2 := PTm.toPR (packed (var 0) (var 1))

private theorem rough_at (r q ordinal d a b tpos tneg den : PTm n) : Γ ⊢[PRAAx]
    ap2 roughF r (roughData q ordinal d a b tpos tneg den) ≐ roughSample r q ordinal d a b tpos tneg den := by
  let xs : Fin 8 → PTm n := ![q,ordinal,d,a,b,tpos,tneg,den]
  let x := pack xs
  have run : Γ ⊢[PRAAx] ap2 roughF r x ≐ packed r x := by
    simpa only [roughF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![r,x]
  have get (j : Fin 8) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  apply run.eqTrans
  have read : Γ ⊢[PRAAx] packed r x ≐
      roughSample r (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) := by
    unfold packed
    ipra_congr (roughSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl r,get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7]
  simpa [xs] using read

private theorem rough_regular_at (s t q ordinal d a b tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal d b den) :
    let x := roughData q ordinal d a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (ap2 roughF s x) (ap2 roughF t x)
      (cost*(unit s+unit t)) (unit s*unit t) := by
  let z := roughSample s q ordinal d a b tpos tneg den
  let w := roughSample t q ordinal d a b tpos tneg den
  let u := s+t
  let y := roughSample u q ordinal d a b tpos tneg den
  have hs : Γ ⊢[PRAAx] le s u := le_add_right _ _
  have ht : Γ ⊢[PRAAx] le t u := le_add_left _ _
  have ps : Γ ⊢[PRAAx] le (phasePrecisionFloor s) (phasePrecisionFloor u) := add_le_add_right (num 526) hs
  have pt : Γ ⊢[PRAAx] le (phasePrecisionFloor t) (phasePrecisionFloor u) := add_le_add_right (num 526) ht
  have left : Γ ⊢[PRAAx] distanceBounded z y cost (unit s) :=
    factor_distance s q ordinal d a b tpos tneg den _ _ _ _ _ _ h (le_refl _) ps
      (le_refl _) hs (le_refl _) (le_refl _)
  have right : Γ ⊢[PRAAx] distanceBounded y w cost (unit t) :=
    factor_distance t q ordinal d a b tpos tneg den _ _ _ _ _ _ h pt (le_refl _)
      ht (le_refl _) (le_refl _) (le_refl _)
  exact distance_congr (rough_at s q ordinal d a b tpos tneg den).eqSymm
    (rough_at t q ordinal d a b tpos tneg den).eqSymm (by ipra_ring) (.eqRefl _)
    (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ (unit_positive s) (unit_positive t) left right)

private theorem rough_regular (q ordinal d a b tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal d b den) :
    Γ ⊢[PRAAx] GaussianFastValueCut.regular roughF cost (roughData q ordinal d a b tpos tneg den) := by
  refine .allI (.allI ?_)
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  have src : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] source (sh q) (sh ordinal) (sh d) (sh b) (sh den) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift
  simpa only [GaussianFastValueCut.regular,sh,Syn.shift,subst_cost,subst_roughData] using
    rough_regular_at (var 1) (var 0) (sh q) (sh ordinal) (sh d) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) src

def data (q ordinal d a b tpos tneg den : PTm n) : PTm n :=
  GaussianFastValueCut.nameData cost (roughData q ordinal d a b tpos tneg den)

ipra_subst data

def nameF : PR 2 := GaussianFastValueCut.nameF roughF

theorem name_pointCN (q ordinal d a b tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] source q ordinal d b den) :
    Γ ⊢[PRAAx] pointCN nameF (data q ordinal d a b tpos tneg den) :=
  GaussianFastValueCut.name_fast roughF cost _ (rough_regular q ordinal d a b tpos tneg den h)

theorem name_at (r q ordinal d a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF r (data q ordinal d a b tpos tneg den) ≐
      roughSample (GaussianFastValueCut.exponent cost r) q ordinal d a b tpos tneg den := by
  let x := roughData q ordinal d a b tpos tneg den
  let u := GaussianFastValueCut.exponent cost r
  have e := GaussianFastValueCut.name_at (Γ := Γ) roughF cost x r
  exact e.eqTrans ((GaussianNameArithmetic.recode_congr (rough_at u q ordinal d a b tpos tneg den)).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qsub_canonical _ _)))

/-- Read the local correction in the original common finite prefix at
the same requested accuracy as the regular factor name. -/
theorem factor_against_name (r q ordinal d a b tpos tneg den c K p : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal d b den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor r) c) (hp : Γ ⊢[PRAAx] le r p)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (factor q ordinal c K p d a b tpos tneg den)
      (ap2 nameF r (data q ordinal d a b tpos tneg den)) cost (unit r) := by
  let u := GaussianFastValueCut.exponent cost r
  have hu : Γ ⊢[PRAAx] le r u := le_add_right _ _
  exact distance_congr (.eqRefl _) (name_at r q ordinal d a b tpos tneg den).eqSymm (.eqRefl _) (.eqRefl _)
    (factor_distance r q ordinal d a b tpos tneg den c K p (phasePrecisionFloor u) (rawClock u b) u
      h hc (add_le_add_right (num 526) hu) hp hu hK (le_refl _))

theorem name_bound (r q ordinal d a b tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal d b den) :
    Γ ⊢[PRAAx] bounded (ap2 nameF r (data q ordinal d a b tpos tneg den)) radius one :=
  GaussianRationalReciprocal.bound_congr (name_at r q ordinal d a b tpos tneg den).eqSymm (.eqRefl _) (.eqRefl _)
    (factor_radius q ordinal _ _ _ d a b tpos tneg den h)
/-- Read the regular name at explicit original sampled clocks. -/
theorem name_at_literal_factor (r q ordinal d a b tpos tneg den : PTm n) :
    let u := GaussianFastValueCut.exponent cost r
    Γ ⊢[PRAAx] ap2 nameF r (data q ordinal d a b tpos tneg den) ≐
      factor q ordinal (phasePrecisionFloor u) (rawClock u b) u d a b tpos tneg den :=
  name_at r q ordinal d a b tpos tneg den

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelEulerFactorName
