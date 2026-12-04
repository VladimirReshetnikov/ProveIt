import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedFactorTable
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Families.GaussianUniformSampledProductName

/-!
# A regular name for the quotient correction

The target prime mask selects the named source factor at each live
slot. Every other slot returns one. The uniform finite-product name
uses those actual observations, and its common-clock product reads
back through the original correction and sampled factor table.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCorrectionName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelNamedFactorTable (namedSample table table_factor_at subst_table)
open ChangedLevelPrimeMask (mask subst_mask)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_same)
open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianEulerCorrection (correction factor_at factor_active factor_inactive mask_cases)
open GaussianNameEquivalence (point_at)
open GaussianNamedFiniteProductFamily (regularRows)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (qone qone_bounded bound_congr)
open GaussianUniformSampledProductName (uniformBounds)
open GeneratedExponentTables (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q ordinal b den : PTm n) : Fm PTm n :=
  le one q ⋏ lt ordinal (count q) ⋏ le one b ⋏ le one den

ipra_subst source [one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

def factorData (q m ordinal a b tpos tneg den p : PTm n) : PTm n :=
  pairT (mask p (q*m)) (ChangedLevelEulerFactorName.data q ordinal p a b tpos tneg den)

def parameters (q m ordinal a b tpos tneg den : PTm n) : PTm n :=
  pack ![q,m,ordinal,a,b,tpos,tneg,den]

ipra_subst factorData [ChangedLevelEulerFactorName.subst_data]
ipra_subst parameters [subst_pack]

private def selectSample (s x : PTm n) : PTm n :=
  sel (fstT x) (ap2 ChangedLevelEulerFactorName.nameF s (sndT x)) qone

ipra_subst selectSample [sel,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- The literal mask and original factor data at each slot. -/
def factorDataBody : PTm 2 :=
  Syn.subst (Fin.cases (var 0) (fun i => at1 (projections 8 i) (var 1)))
    (factorData (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 0) : PTm 9)

/-- The selected source factor name, with the constant unit branch. -/
def factorF : PR 2 := PTm.toPR (selectSample (var 0) (var 1) : PTm 2)

theorem factor_data_at (q m ordinal a b tpos tneg den p : PTm n) :
    Γ ⊢[PRAAx] inst2 factorDataBody p (parameters q m ordinal a b tpos tneg den) ≐
      factorData q m ordinal a b tpos tneg den p := by
  let xs : Fin 8 → PTm n := ![q,m,ordinal,a,b,tpos,tneg,den]
  let row : PTm 9 := factorData (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 0)
  have read : Γ ⊢[PRAAx] inst2 factorDataBody p (pack xs) ≐ Syn.subst (Fin.cases p xs) row := by
    rw [factorDataBody,inst2,Syn.subst_subst]
    apply Prf.eqCongr
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cases_zero,Syn.subst_var,Matrix.cons_val_zero]; exact .eqRefl _
    | succ j =>
      simpa only [Fin.cases_succ,at1_subst,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
        projections_pack (Γ := Γ) xs j
  have e : Fin.cases p xs = ![p,q,m,ordinal,a,b,tpos,tneg,den] := by
    funext j
    fin_cases j <;> rfl
  rw [e] at read
  dsimp only [row] at read
  rw [subst_factorData] at read
  exact read

theorem factor_sample_at (s q m ordinal a b tpos tneg den p : PTm n) :
    Γ ⊢[PRAAx] ap2 factorF s (factorData q m ordinal a b tpos tneg den p) ≐
      sel (mask p (q*m)) (namedSample s q ordinal p a b tpos tneg den) qone := by
  let D := ChangedLevelEulerFactorName.data q ordinal p a b tpos tneg den
  let x := pairT (mask p (q*m)) D
  have run : Γ ⊢[PRAAx] ap2 factorF s x ≐ selectSample s x := by
    simpa only [factorF,ap2,subst_selectSample,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (selectSample (var 0) (var 1) : PTm 2) ![s,x]
  have read : Γ ⊢[PRAAx] selectSample s x ≐
      sel (mask p (q*m)) (namedSample s q ordinal p a b tpos tneg den) qone := by
    unfold selectSample namedSample
    ipra_congr (sel (var 0) (ap2 ChangedLevelEulerFactorName.nameF (var 1) (var 2)) qone : PTm 3)
      with [fst_pair (mask p (q*m)) D,.eqRefl s,snd_pair (mask p (q*m)) D]
      using [sel,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  exact run.eqTrans read

theorem factor_sample_inactive (s q m ordinal a b tpos tneg den p : PTm n)
    (h : Γ ⊢[PRAAx] mask p (q*m) ≐ zero) :
    Γ ⊢[PRAAx] ap2 factorF s (factorData q m ordinal a b tpos tneg den p) ≐ qone :=
  (factor_sample_at s q m ordinal a b tpos tneg den p).eqTrans (sel_zero h)

theorem factor_sample_active (s q m ordinal a b tpos tneg den p : PTm n)
    (h : Γ ⊢[PRAAx] mask p (q*m) ≐ one) :
    Γ ⊢[PRAAx] ap2 factorF s (factorData q m ordinal a b tpos tneg den p) ≐
      namedSample s q ordinal p a b tpos tneg den :=
  (factor_sample_at s q m ordinal a b tpos tneg den p).eqTrans (sel_one h)

private theorem factor_source (q m ordinal b den p : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal b den) (hon : Γ ⊢[PRAAx] mask p (q*m) ≐ one) :
    Γ ⊢[PRAAx] ChangedLevelEulerFactorName.source q ordinal p b den := by
  have hp : Γ ⊢[PRAAx] isP p ≐ one := by
    refine .orE (isP_01 p) ?_ Prf.hyp0
    have off : ((isP p ≐ zero) :: Γ) ⊢[PRAAx] mask p (q*m) ≐ zero := by
      unfold mask
      rw [inst2_e]
      exact mul_eq_zero_of_left Prf.hyp0
    exact succ_ne_zero' _ (hon.wk.eqSymm.eqTrans off)
  exact .andI h.andE₁ (.andI h.andE₂.andE₁
    (.andI (le_trans Common.one_le_two (prime_of_isP hp).andE₁) h.andE₂.andE₂))

private theorem radius_positive : Γ ⊢[PRAAx] le one (ChangedLevelEulerFactorName.radius : PTm n) :=
  le_add_right _ _

theorem factor_bound (s q m ordinal a b tpos tneg den p : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal b den) :
    Γ ⊢[PRAAx] bounded (ap2 factorF s (factorData q m ordinal a b tpos tneg den p))
      ChangedLevelEulerFactorName.radius one := by
  refine .orE (mask_cases (q*m) p) ?_ ?_
  · exact bound_congr
      (factor_sample_inactive s q m ordinal a b tpos tneg den p Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_same (le_refl one) radius_positive qone_bounded)
  · exact bound_congr
      (factor_sample_active s q m ordinal a b tpos tneg den p Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (ChangedLevelEulerFactorName.name_bound s q ordinal p a b tpos tneg den
        (factor_source q m ordinal b den p h.wk Prf.hyp0))

theorem factor_pointCN (q m ordinal a b tpos tneg den p : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal b den) :
    Γ ⊢[PRAAx] pointCN factorF (factorData q m ordinal a b tpos tneg den p) := by
  refine .allI (.allI ?_)
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  have old : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh b) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift
  have rate : Δ ⊢[PRAAx] distanceBounded
      (ap2 factorF s (factorData (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh p)))
      (ap2 factorF t (factorData (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh p)))
      (unit s+unit t) (unit s*unit t) := by
    refine .orE (mask_cases (sh q*sh m) (sh p)) ?_ ?_
    · let E := (mask (sh p) (sh q*sh m) ≐ zero) :: Δ
      have off : E ⊢[PRAAx] mask (sh p) (sh q*sh m) ≐ zero := Prf.hyp0
      have d := positive_product _ _ (unit_positive (Γ := E) s) (unit_positive t)
      have same := GaussianRationalPowerDifference.distance_refl_zero qone (unit s*unit t) d
      exact distance_congr
        (factor_sample_inactive s (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh p) off).eqSymm
        (factor_sample_inactive t (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh p) off).eqSymm
        (.eqRefl _) (.eqRefl _) (distance_radius_mono_same d (zero_le _) same)
    · let E := (mask (sh p) (sh q*sh m) ≐ one) :: Δ
      have on : E ⊢[PRAAx] mask (sh p) (sh q*sh m) ≐ one := Prf.hyp0
      have h' := factor_source (sh q) (sh m) (sh ordinal) (sh b) (sh den) (sh p) old.wk on
      have regular := ChangedLevelEulerFactorName.name_pointCN
        (sh q) (sh ordinal) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) h'
      exact distance_congr
        (factor_sample_active s (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh p) on).eqSymm
        (factor_sample_active t (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh p) on).eqSymm
        (.eqRefl _) (.eqRefl _) (point_at ChangedLevelEulerFactorName.nameF _ s t regular)
  simpa only [pointCN,GaussianEuclideanPointDistance.unit,GaussianCoefficientNameBounds.unit,
    sh,Δ,s,t,Syn.shift,subst_factorData] using rate

private theorem point_data_congr (f : PR 2) {x y : PTm n}
    (e : Γ ⊢[PRAAx] x ≐ y) (h : Γ ⊢[PRAAx] pointCN f x) : Γ ⊢[PRAAx] pointCN f y := by
  have h' : Γ ⊢[PRAAx] (pointCN f (var 0 : PTm (n+1))).subst (Syn.inst x) := by
    simpa only [subst_pointCN,Syn.subst_var,Syn.inst_zero] using h
  simpa only [subst_pointCN,Syn.subst_var,Syn.inst_zero] using
    Prf.eqSubst1 (pointCN f (var 0 : PTm (n+1))) e h'

theorem regular_rows (q m ordinal a b tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] source q ordinal b den) :
    Γ ⊢[PRAAx] regularRows factorF factorDataBody (succ (q*m)) (parameters q m ordinal a b tpos tneg den) := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let p : PTm (n+1) := var 0
  let Δ := lt p (sh (succ (q*m))) :: Γ.map Fm.shift
  have old : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh b) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.wk
  have eq := factor_data_at (Γ := Δ) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p
  have row := factor_pointCN (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p old
  simpa only [Δ,sh,Syn.shift,subst_parameters] using point_data_congr factorF eq.eqSymm row

theorem uniform_bounds (q m ordinal a b tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] source q ordinal b den) :
    Γ ⊢[PRAAx] uniformBounds factorF factorDataBody (succ (q*m)) ChangedLevelEulerFactorName.radius
      (parameters q m ordinal a b tpos tneg den) := by
  refine .allI (.allI (.impI ?_))
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let p : PTm (n+2) := var 0
  let s : PTm (n+2) := var 1
  let Δ := lt p (sh (succ (q*m))) :: (Γ.map Fm.shift).map Fm.shift
  have old : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh b) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift.wk
  have eq := factor_data_at (Γ := Δ) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p
  have row := factor_bound s (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p old
  simpa only [Δ,sh,p,s,Syn.shift,subst_parameters,ChangedLevelEulerFactorName.radius,
    PTm.subst_add,PTm.subst_mul,PTm.subst_num,pw,subst_ap2,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      bound_congr (congrAp2 factorF (.eqRefl s) eq.eqSymm) (.eqRefl _) (.eqRefl _) row

def nameF : PR 2 := GaussianUniformSampledProductName.nameF factorF factorDataBody

def data (q m ordinal a b tpos tneg den : PTm n) : PTm n :=
  GaussianUniformSampledProductName.data (succ (q*m)) ChangedLevelEulerFactorName.radius
    (parameters q m ordinal a b tpos tneg den)

def clock (s q m : PTm n) : PTm n :=
  GaussianUniformSampledProductName.clock (succ (q*m)) ChangedLevelEulerFactorName.radius s

/-- The uniform radius of the regular correction name. -/
def radius (q m : PTm n) : PTm n := pw ChangedLevelEulerFactorName.radius (succ (q*m))

def budget (q m : PTm n) : PTm n :=
  GaussianUniformSampledProductName.budget (succ (q*m)) ChangedLevelEulerFactorName.radius

ipra_subst data [GaussianUniformSampledProductName.subst_data,ChangedLevelEulerFactorName.radius,pw,subst_ap2,
  one,PTm.subst_num,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst clock [GaussianUniformSampledProductName.subst_clock,ChangedLevelEulerFactorName.radius,pw,subst_ap2,
  one,PTm.subst_num,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst radius [ChangedLevelEulerFactorName.radius,pw,subst_ap2,one,PTm.subst_num,
  ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst budget [GaussianUniformSampledProductName.subst_budget,ChangedLevelEulerFactorName.radius,pw,subst_ap2,
  one,PTm.subst_num,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem name_pointCN (q m ordinal a b tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] source q ordinal b den) :
    Γ ⊢[PRAAx] pointCN nameF (data q m ordinal a b tpos tneg den) :=
  GaussianUniformSampledProductName.name_regular factorF factorDataBody _ _ _ radius_positive
    (uniform_bounds q m ordinal a b tpos tneg den h) (regular_rows q m ordinal a b tpos tneg den h)

theorem name_bound (s q m ordinal a b tpos tneg den : PTm n) (h : Γ ⊢[PRAAx] source q ordinal b den) :
    Γ ⊢[PRAAx] bounded (ap2 nameF s (data q m ordinal a b tpos tneg den)) (radius q m) one :=
  GaussianUniformSampledProductName.name_bound factorF factorDataBody s _ _ _ radius_positive
    (uniform_bounds q m ordinal a b tpos tneg den h)

theorem clock_later (s q m : PTm n) : Γ ⊢[PRAAx] le s (clock s q m) :=
  GaussianUniformSampledProductName.clock_later _ _ s

/-- The product of the actual masked factor observations at one common
clock is the original correction on that clock's table. -/
theorem sample_eq_correction (s q m ordinal a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] GaussianUniformSampledProductName.sample factorF factorDataBody s (succ (q*m))
      (parameters q m ordinal a b tpos tneg den) ≐ correction (q*m) (table s q m ordinal a b tpos tneg den) := by
  unfold GaussianUniformSampledProductName.sample correction
  apply product_congr_bounded
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let p : PTm (n+1) := var 0
  let Δ := lt p (succ (sh q*sh m)) :: Γ.map Fm.shift
  let Q := sh q*sh m
  let Z := table (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
  let x := parameters (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
  have row := (GaussianUniformSampledProductName.factor_at (Γ := Δ) factorF factorDataBody (sh s) p x).eqTrans
    (congrAp2 factorF (.eqRefl _) (factor_data_at (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p))
  have eq : Δ ⊢[PRAAx] ap2 factorF (sh s)
      (factorData (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p) ≐
      GaussianEulerCorrection.factor Q p (entry Z p) := by
    refine .orE (mask_cases Q p) ?_ ?_
    · exact (factor_sample_inactive (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p
        Prf.hyp0).eqTrans (factor_inactive Q p (entry Z p) Prf.hyp0).eqSymm
    · let E := (mask p Q ≐ one) :: Δ
      have hp : E ⊢[PRAAx] lt p (succ Q) := Prf.hyp1
      have read := table_factor_at (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p hp
      exact (factor_sample_active (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p
        Prf.hyp0).eqTrans (read.eqSymm.eqTrans (factor_active Q p (entry Z p) Prf.hyp0).eqSymm)
  simpa only [Δ,Q,Z,x,p,sh,Syn.shift,subst_pairT,PTm.subst_mul,ConciseIPRA.PTm.subst_succ,
    subst_parameters,subst_table] using row.eqTrans (eq.eqTrans (factor_at Q Z p).eqSymm)

/-- The regular name is exactly the original correction at its
computed later common clock. -/
theorem name_at (s q m ordinal a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF s (data q m ordinal a b tpos tneg den) ≐
      correction (q*m) (table (clock s q m) q m ordinal a b tpos tneg den) :=
  (GaussianUniformSampledProductName.name_at factorF factorDataBody s _ _ _).eqTrans
    (sample_eq_correction (clock s q m) q m ordinal a b tpos tneg den)

theorem named_to_correction_cross (s p q m ordinal a b tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal b den) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF s (data q m ordinal a b tpos tneg den))
      (correction (q*m) (table p q m ordinal a b tpos tneg den))
      (unit p+budget q m*unit s) (unit s*unit p) :=
  distance_congr (.eqRefl _) (sample_eq_correction p q m ordinal a b tpos tneg den) (.eqRefl _) (.eqRefl _)
    (GaussianUniformSampledProductName.named_to_sample_cross factorF factorDataBody s p _ _ _ radius_positive
      (uniform_bounds q m ordinal a b tpos tneg den h) (regular_rows q m ordinal a b tpos tneg den h))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCorrectionName
