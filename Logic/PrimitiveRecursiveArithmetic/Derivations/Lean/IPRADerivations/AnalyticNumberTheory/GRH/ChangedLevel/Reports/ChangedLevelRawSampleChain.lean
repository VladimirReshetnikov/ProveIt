import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedEulerStep
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelComposition
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeChainBounds
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelReflexivity
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedFactorTable
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductChain

/-!
# A common-clock chain of original raw evaluator samples

At every intermediate modulus use the ordinal induced directly from the
source. Each factor and evaluator uses the same requested precision.
The accumulated numerator depends on the quotient and the query only.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelRawSampleChain

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (qmul canonical canonical_congr subst_qmul positive_product)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalReciprocal (qone subst_qone qone_bounded bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalProductChain (chainBudget product_chain)
open ChangedLevelPrimeChain (level edge subst_level subst_edge level_step level_positive level_start level_end)
open ChangedLevelPrimeChainBounds (source_divides_level)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)
open ChangedLevelNamedEulerStep (rawF factorF singleClockCost single_clock_error source_sample_canonical)
open ChangedLevelPrimeProduct (edgeFactor chainProduct)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_changedIndex {k : ℕ} (σ : Fin n → PTm k) (q Q ordinal : PTm n) :
    Syn.subst σ (changedIndex q Q ordinal) =
      changedIndex (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ ordinal) := by
  simp only [changedIndex,GeneratedExponentTables.indexOfRaw,LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,
    subst_ap2,ChangedLevelExponentPacketValidity.subst_changedRaw]

def rawAt (s i q m ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  let Q := level q m i
  ap2 rawF s (RawCharacterStridedName.data Q (changedIndex q Q ordinal) a b tpos tneg den R stride)

def costAt (i q m ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  let Q := level q m i
  singleClockCost Q (changedIndex q Q ordinal) a b tpos tneg den R stride

ipra_subst rawAt [RawCharacterStridedName.subst_data,subst_changedIndex]
ipra_subst costAt [singleClockCost,ChangedLevelNamedEulerStep.subst_sourceData,GaussianNameBounds.subst_U,
  subst_changedIndex,ChangedLevelEulerFactorName.radius,pw,num,one,two,ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]

private def field (j : Fin 10) (x : PTm n) : PTm n := inst1 (projections 10 j) x
ipra_subst field

def data (q m ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  pack ![q,m,ordinal,a,b,tpos,tneg,den,R,stride]

ipra_subst data [subst_pack]

private def rawIn (s i x : PTm n) : PTm n :=
  rawAt s i (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x)
    (field 6 x) (field 7 x) (field 8 x) (field 9 x)

private def costIn (i x : PTm n) : PTm n :=
  costAt i (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x)
    (field 6 x) (field 7 x) (field 8 x) (field 9 x)

ipra_subst rawIn
ipra_subst costIn

def rawBody : PTm 2 := rawIn (fstT (var 1)) (var 0) (sndT (var 1))
private def costBody : PTm 2 := costIn (var 0) (var 1)
private def radiusBody : PTm 2 := ChangedLevelEulerFactorName.radius

private theorem raw_in_at (s i : PTm n) (xs : Fin 10 → PTm n) :
    Γ ⊢[PRAAx] rawIn s i (pack xs) ≐ rawAt s i (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)
      (xs 5) (xs 6) (xs 7) (xs 8) (xs 9) := by
  have get (j : Fin 10) : Γ ⊢[PRAAx] field j (pack xs) ≐ xs j := projections_pack xs j
  unfold rawIn
  ipra_congr (rawAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) (var 11) : PTm 12)
    with [.eqRefl s,.eqRefl i,get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,get 8,get 9]

theorem raw_body_at (s i q m ordinal a b tpos tneg den R stride : PTm n) :
    Γ ⊢[PRAAx] inst2 rawBody i (pairT s (data q m ordinal a b tpos tneg den R stride)) ≐
      rawAt s i q m ordinal a b tpos tneg den R stride := by
  let x := data q m ordinal a b tpos tneg den R stride
  have run : Γ ⊢[PRAAx] inst2 rawBody i (pairT s x) ≐ rawIn s i x := by
    ipra_congr (rawIn (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair s x,.eqRefl i,snd_pair s x] using [rawBody,inst2]
  exact run.eqTrans (raw_in_at s i ![q,m,ordinal,a,b,tpos,tneg,den,R,stride])

private theorem cost_in_at (i : PTm n) (xs : Fin 10 → PTm n) :
    Γ ⊢[PRAAx] costIn i (pack xs) ≐ costAt i (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)
      (xs 5) (xs 6) (xs 7) (xs 8) (xs 9) := by
  have get (j : Fin 10) : Γ ⊢[PRAAx] field j (pack xs) ≐ xs j := projections_pack xs j
  unfold costIn
  ipra_congr (costAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) : PTm 11)
    with [.eqRefl i,get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,get 8,get 9]

private theorem cost_body_at (i q m ordinal a b tpos tneg den R stride : PTm n) :
    Γ ⊢[PRAAx] inst2 costBody i (data q m ordinal a b tpos tneg den R stride) ≐
      costAt i q m ordinal a b tpos tneg den R stride := by
  let x := data q m ordinal a b tpos tneg den R stride
  have run : Γ ⊢[PRAAx] inst2 costBody i x ≐ costIn i x := by
    simp only [costBody,inst2,subst_costIn,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact .eqRefl _
  exact run.eqTrans (cost_in_at i ![q,m,ordinal,a,b,tpos,tneg,den,R,stride])

theorem radius_positive : Γ ⊢[PRAAx] le one (ChangedLevelEulerFactorName.radius : PTm n) :=
  le_add_right _ _

private theorem raw_congr (s a b tpos tneg den R stride : PTm n) {q Q ordinal j : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ Q) (hi : Γ ⊢[PRAAx] ordinal ≐ j) :
    Γ ⊢[PRAAx] ap2 rawF s (RawCharacterStridedName.data q ordinal a b tpos tneg den R stride) ≐
      ap2 rawF s (RawCharacterStridedName.data Q j a b tpos tneg den R stride) := by
  apply congrAp2 rawF (.eqRefl _)
  ipra_congr (RawCharacterStridedName.data (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) : PTm 9)
    with [hq,hi,.eqRefl a,.eqRefl b,.eqRefl tpos,.eqRefl tneg,.eqRefl den,.eqRefl R,.eqRefl stride]
    using [RawCharacterStridedName.subst_data]

private theorem index_congr (q ordinal : PTm n) {Q M : PTm n} (h : Γ ⊢[PRAAx] Q ≐ M) :
    Γ ⊢[PRAAx] changedIndex q Q ordinal ≐ changedIndex q M ordinal := by
  ipra_congr (changedIndex (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl q,h,.eqRefl ordinal] using [subst_changedIndex]

private theorem level_source (i q m ordinal a b tpos tneg den R stride : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride) :
    Γ ⊢[PRAAx] RawCharacterStridedName.source (level q m i) (changedIndex q (level q m i) ordinal)
      a b tpos tneg den R stride := by
  have hp := level_positive q m i h.andE₁ hm
  have hl := changedIndex_live (Common.pos_of_one_le h.andE₁) (Common.pos_of_one_le hp)
    (source_divides_level q m i h.andE₁ hm) h.andE₂.andE₁
  exact .andI hp (.andI hl.andE₁ h.andE₂.andE₂)

/-- At any edge, the exact named-factor table gives the successor sample
with the one-prime error at the common precision. -/
theorem sampled_edge (s i q m ordinal a b tpos tneg den R stride : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride) :
    let Z := ChangedLevelNamedFactorTable.table s q m ordinal a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (rawAt s (succ i) q m ordinal a b tpos tneg den R stride)
      (qmul (rawAt s i q m ordinal a b tpos tneg den R stride) (edgeFactor i q m Z))
      (costAt i q m ordinal a b tpos tneg den R stride) (unit s) ⋏
      bounded (edgeFactor i q m Z) ChangedLevelEulerFactorName.radius one := by
  let Z := ChangedLevelNamedFactorTable.table s q m ordinal a b tpos tneg den
  let Q := level q m i
  let j := changedIndex q Q ordinal
  let p := edge m i
  let V := rawAt s i q m ordinal a b tpos tneg den R stride
  let A := costAt i q m ordinal a b tpos tneg den R stride
  have step := level_step q m i hm
  refine .orE step.andE₁ ?_ ?_
  · have hp : ((p ≐ one) :: Γ) ⊢[PRAAx] p ≐ one := Prf.hyp0
    have eq : ((p ≐ one) :: Γ) ⊢[PRAAx] level q m (succ i) ≐ Q :=
      step.andE₂.wk.eqTrans ((congrMul (.eqRefl Q) hp).eqTrans (Common.mul_one_right Q))
    have e := raw_congr s a b tpos tneg den R stride eq (index_congr q ordinal eq)
    have f := ChangedLevelNamedFactorTable.padding_edge_factor s q m ordinal a b tpos tneg den i hp
    have mul : ((p ≐ one) :: Γ) ⊢[PRAAx] qmul V (edgeFactor i q m Z) ≐ V :=
      (qmul_congr (.eqRefl V) f).eqTrans (qmul_one_right V (source_sample_canonical s Q j a b tpos tneg den R stride))
    have d : ((p ≐ one) :: Γ) ⊢[PRAAx] distanceBounded V V A (unit s) :=
      distance_radius_mono_same (unit_positive s) (zero_le A)
      (distance_refl_zero V (unit s) (unit_positive s))
    exact .andI (distance_congr e.eqSymm mul.eqSymm (.eqRefl _) (.eqRefl _) d)
      (bound_congr f.eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianCoefficientNameBounds.bounded_radius_mono_same (le_refl one) radius_positive qone_bounded))
  · let Δ := prime p :: Γ
    have hp : Δ ⊢[PRAAx] prime p := Prf.hyp0
    have hm' : Δ ⊢[PRAAx] le one m := hm.wk
    have h' : Δ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride := h.wk
    have src := level_source i q m ordinal a b tpos tneg den R stride hm' h'
    have hq := Common.pos_of_one_le h'.andE₁
    have hj := h'.andE₂.andE₁
    have hQ := Common.pos_of_one_le src.andE₁
    have hdiv := source_divides_level q m i h'.andE₁ hm'
    have hpos := Common.one_le_of_pos (prime_eq_succ_pred hp)
    have hpq := Common.pos_of_one_le (positive_product Q p src.andE₁ hpos)
    have hQp : (prime p :: Γ) ⊢[PRAAx] dvd Q (Q*p) := dvd_of_eq' hQ (.eqRefl _)
    have eIndex := (index_congr q ordinal step.andE₂.wk).eqTrans
      (ChangedLevelComposition.changed_index_trans q Q (Q*p) ordinal hq hQ hpq hdiv hQp hj)
    have rawEq := raw_congr s a b tpos tneg den R stride step.andE₂.wk eIndex
    have fe := ChangedLevelNamedFactorTable.prime_edge_against_level_name s q m ordinal a b tpos tneg den i
      hq hm.wk hj hp
    have fsrc : (prime p :: Γ) ⊢[PRAAx] ChangedLevelEulerFactorName.source Q j p b den :=
      .andI src.andE₁ (.andI src.andE₂.andE₁
        (.andI hpos (.andI src.andE₂.andE₂.andE₁ src.andE₂.andE₂.andE₂.andE₂.andE₁)))
    exact .andI
      (distance_congr rawEq.eqSymm (qmul_congr (.eqRefl V) fe.eqSymm) (.eqRefl _) (.eqRefl _)
        (single_clock_error s Q p j a b tpos tneg den R stride src hp))
      (bound_congr fe.eqSymm (.eqRefl _) (.eqRefl _)
        (ChangedLevelEulerFactorName.name_bound s Q j p a b tpos tneg den fsrc))

private theorem sampled_edges (s q m ordinal a b tpos tneg den R stride : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride) :
    let x := data q m ordinal a b tpos tneg den R stride
    let Z := ChangedLevelNamedFactorTable.table s q m ordinal a b tpos tneg den
    Γ ⊢[PRAAx] GaussianRationalProductChain.edges rawBody ChangedLevelPrimeProduct.chainBody costBody
      radiusBody m (pairT s x) (ChangedLevelPrimeProduct.chainData q m Z) x (unit s) := by
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh m) :: Γ.map Fm.shift
  have hm' : Δ ⊢[PRAAx] le one (sh m) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using hm.shift.wk
  have h' : Δ ⊢[PRAAx] RawCharacterStridedName.source (sh q) (sh ordinal) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) (sh R) (sh stride) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,RawCharacterStridedName.subst_source] using h.shift.wk
  let Z := ChangedLevelNamedFactorTable.table (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b)
    (sh tpos) (sh tneg) (sh den)
  have est := sampled_edge (sh s) i (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
    (sh R) (sh stride) hm' h'
  have e₁ := raw_body_at (Γ := Δ) (sh s) (succ i) (sh q) (sh m) (sh ordinal) (sh a) (sh b)
    (sh tpos) (sh tneg) (sh den) (sh R) (sh stride)
  have e₂ := raw_body_at (Γ := Δ) (sh s) i (sh q) (sh m) (sh ordinal) (sh a) (sh b)
    (sh tpos) (sh tneg) (sh den) (sh R) (sh stride)
  have ef := ChangedLevelPrimeProduct.chain_at (Γ := Δ) i (sh q) (sh m) Z
  have ec := cost_body_at (Γ := Δ) i (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg)
    (sh den) (sh R) (sh stride)
  have er (x : PTm (n+1)) : Δ ⊢[PRAAx] inst2 radiusBody i x ≐ ChangedLevelEulerFactorName.radius := by
    simp only [inst2,radiusBody,ChangedLevelEulerFactorName.radius,pw,num,one,
      PTm.subst_add,PTm.subst_mul,subst_ap2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    exact .eqRefl _
  simpa only [sh,i,Δ,Z,Syn.shift,subst_pairT,subst_data,subst_unit,
    ChangedLevelPrimeProduct.subst_chainData,ChangedLevelNamedFactorTable.subst_table] using
    (Prf.andI (distance_congr e₁.eqSymm (qmul_congr e₂.eqSymm ef.eqSymm) ec.eqSymm (.eqRefl _) est.andE₁)
      (bound_congr ef.eqSymm (er _).eqSymm (.eqRefl _) est.andE₂))

/-- The explicit, clock-independent numerator for the whole chain. -/
def budget (q m ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  chainBudget costBody radiusBody m (data q m ordinal a b tpos tneg den R stride)

ipra_subst budget

/-- Compare the actual two raw samples using all quotient primes at a
single requested precision. The target can be any positive multiple. -/
theorem sampled_quotient (s q Q ordinal a b tpos tneg den R stride : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hdiv : Γ ⊢[PRAAx] dvd q Q)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride) :
    let m := quo Q q
    let Z := ChangedLevelNamedFactorTable.table s q m ordinal a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded
      (ap2 rawF s (RawCharacterStridedName.data Q (changedIndex q Q ordinal) a b tpos tneg den R stride))
      (qmul (ap2 rawF s (RawCharacterStridedName.data q ordinal a b tpos tneg den R stride)) (chainProduct q m Z))
      (budget q m ordinal a b tpos tneg den R stride) (unit s) := by
  let m := quo Q q
  let Z := ChangedLevelNamedFactorTable.table s q m ordinal a b tpos tneg den
  let x := data q m ordinal a b tpos tneg den R stride
  let y := ChangedLevelPrimeProduct.chainData q m Z
  have hq := Common.pos_of_one_le h.andE₁
  have endpts := ChangedLevelPrimeChain.quotient_endpoints q Q hq hQ hdiv
  have eo := (index_congr q ordinal endpts.andE₂.andE₁).eqTrans
    (ChangedLevelReflexivity.changed_index_self q ordinal hq h.andE₂.andE₁)
  have start := (raw_body_at s zero q m ordinal a b tpos tneg den R stride).eqTrans
    (raw_congr s a b tpos tneg den R stride endpts.andE₂.andE₁ eo)
  have finish := (raw_body_at s m q m ordinal a b tpos tneg den R stride).eqTrans
    (raw_congr s a b tpos tneg den R stride endpts.andE₂.andE₂ (index_congr q ordinal endpts.andE₂.andE₂))
  have hc := canonical_congr start (source_sample_canonical s q ordinal a b tpos tneg den R stride)
  have comparison := product_chain rawBody ChangedLevelPrimeProduct.chainBody costBody radiusBody
    m (pairT s x) y x (unit s) (unit_positive s) hc
    (sampled_edges s q m ordinal a b tpos tneg den R stride endpts.andE₁ h)
  exact distance_congr finish (qmul_congr start (.eqRefl (chainProduct q m Z)))
    (.eqRefl _) (.eqRefl _) comparison

def correctionAt (s q Q ordinal a b tpos tneg den : PTm n) : PTm n :=
  GaussianEulerCorrection.correction Q (ChangedLevelNamedFactorTable.table s q (quo Q q) ordinal a b tpos tneg den)

ipra_subst correctionAt [GaussianEulerCorrection.subst_correction,ChangedLevelNamedFactorTable.subst_table]

/-- The common-clock error against the original correction fold applied
to the sampled named factor table. -/
theorem sampled_correction (s q Q ordinal a b tpos tneg den R stride : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hdiv : Γ ⊢[PRAAx] dvd q Q)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 rawF s (RawCharacterStridedName.data Q (changedIndex q Q ordinal) a b tpos tneg den R stride))
      (qmul (ap2 rawF s (RawCharacterStridedName.data q ordinal a b tpos tneg den R stride))
        (correctionAt s q Q ordinal a b tpos tneg den))
      (budget q (quo Q q) ordinal a b tpos tneg den R stride) (unit s) := by
  let m := quo Q q
  let Z := ChangedLevelNamedFactorTable.table s q m ordinal a b tpos tneg den
  have hq := Common.pos_of_one_le h.andE₁
  have hm := (ChangedLevelPrimeChain.quotient_endpoints q Q hq hQ hdiv).andE₁
  have eQ := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.eq_of_dvd' hq hdiv
  have adjust : Γ ⊢[PRAAx] GaussianEulerCorrection.correction (q*m) Z ≐ correctionAt s q Q ordinal a b tpos tneg den := by
    unfold correctionAt
    ipra_congr (GaussianEulerCorrection.correction (var 0) (var 1) : PTm 2)
      with [eQ.eqSymm,.eqRefl Z] using [GaussianEulerCorrection.subst_correction]
  have prod := (ChangedLevelNamedFactorTable.chain_product_eq_correction s q m ordinal a b tpos tneg den
    hq hm h.andE₂.andE₁).eqTrans adjust
  exact distance_congr (.eqRefl _) (qmul_congr (.eqRefl _) prod) (.eqRefl _) (.eqRefl _)
    (sampled_quotient s q Q ordinal a b tpos tneg den R stride hQ hdiv h)

theorem sampled_correction_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (((var 2 ≐ succ (pred (var 2))) ⋏ dvd (var 1) (var 2) ⋏
      RawCharacterStridedName.source (var 1) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10)) ⟶
    distanceBounded
      (ap2 rawF (var 0) (RawCharacterStridedName.data (var 2) (changedIndex (var 1) (var 2) (var 3))
        (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10)))
      (qmul (ap2 rawF (var 0) (RawCharacterStridedName.data (var 1) (var 3)
        (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10)))
        (correctionAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)))
      (budget (var 1) (quo (var 2) (var 1)) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10))
      (unit (var 0))) :=
  closeUniv 11 (.impI (sampled_correction _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₁
    Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelRawSampleChain
