import IPRADerivations.Analysis.Names.FiniteOperations.Products.Families.GaussianNamedFiniteProductFamily

/-!
# A regular name for a uniformly bounded finite product of actual samples

The raw observation is the literal product at one common precision.
If the factors are regular and have radius at most R ≥ 1, the product
has two-clock constant N·R^N. Applying the usual fast-name clock to
that constant gives an exact later product observation.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianUniformSampledProductName

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedFiniteProduct (sample_distance_at_radius sample_bound_at_radius)
open GaussianNamedFiniteProductFamily (rowF regularRows family_regular)
open GaussianNamedFiniteProductName (rowBounds rowRegular bounds_at regular_rows_at shift_row_bounds
  shift_row_regular rawF rawData raw_at name_at_modulus)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteProduct (qprod product_congr_bounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorBody (f : PR 2) (A : PTm 2) : PTm 2 :=
  ap2 f (fstT (var 1)) (inst2 A (var 0) (sndT (var 1)))

/-- All factors are sampled at the supplied precision p. -/
def sample (f : PR 2) (A : PTm 2) (p N x : PTm n) : PTm n :=
  qprod (factorBody f A) N (pairT p x)

ipra_subst sample

theorem factor_at (f : PR 2) (A : PTm 2) (p i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (factorBody f A) i (pairT p x) ≐ ap2 f p (inst2 A i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT p x] (factorBody f A) ≐ _
  simp only [factorBody,subst_ap2,subst_fstT,subst_inst2,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAp2 f (fst_pair p x) (congrInst2 A (.eqRefl i) (snd_pair p x))

theorem sample_at (f : PR 2) (A : PTm 2) (p N x : PTm n) :
    Γ ⊢[PRAAx] GaussianNamedFiniteProduct.sample (rowF f A) p N x ≐ sample f A p N x := by
  apply product_congr_bounded
  refine .allI (.impI ?_)
  rw [shift_pairT]
  let body := GaussianNamedFiniteProduct.body (rowF f A)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have read : Δ ⊢[PRAAx] inst2 (GaussianRationalRectangularProduct.rowBody body) i (pairT (sh p) (sh x)) ≐
      ap3 (rowF f A) (sh p) i (sh x) := by
    simpa [body,GaussianNamedFiniteProduct.body,inst3] using
      GaussianRationalRectangularProduct.row_at (Γ := Δ) body (sh p) i (sh x)
  exact read.eqTrans ((GaussianNamedFiniteProductFamily.row_at f A (sh p) i (sh x)).eqTrans
    (factor_at f A (sh p) i (sh x)).eqSymm)

/-- At all precisions, all live factor observations have radius at most R. -/
def uniformBounds (f : PR 2) (A : PTm 2) (N R x : PTm n) : Fm PTm n :=
  .all (.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
    bounded (ap2 f (var 1) (inst2 A (var 0) (Syn.shift (Syn.shift x)))) (Syn.shift (Syn.shift R)) one))

ipra_subst uniformBounds [Syn.subst_shift, Syn.shift_subst,one]

theorem row_bounds (f : PR 2) (A : PTm 2) (N R x : PTm n) (h : Γ ⊢[PRAAx] uniformBounds f A N R x) :
    Γ ⊢[PRAAx] rowBounds (rowF f A) N R x := by
  refine .allI (.allI (.impI ?_))
  exact bound_congr (GaussianNamedFiniteProductFamily.row_at f A (var 1) (var 0)
    (Syn.shift (Syn.shift x))).eqSymm (.eqRefl _) (.eqRefl _)
    (.impE h.allOpen.allOpen.wk Prf.hyp0)

def budget (N R : PTm n) : PTm n := N*pw R N
def nameF (f : PR 2) (A : PTm 2) : PR 2 := GaussianNamedFiniteProductName.nameF (rowF f A)
def data (N R x : PTm n) : PTm n := GaussianFastValueCut.nameData (budget N R) (rawData N x)
def clock (N R p : PTm n) : PTm n := GaussianFastValueCut.exponent (budget N R) p

ipra_subst budget
ipra_subst data
ipra_subst clock

theorem clock_later (N R p : PTm n) : Γ ⊢[PRAAx] le p (clock N R p) := le_add_right _ _

private theorem row_rate (f : PR 3) (p q N R x : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hb : Γ ⊢[PRAAx] rowBounds f N R x) (hr : Γ ⊢[PRAAx] rowRegular f N one x) :
    Γ ⊢[PRAAx] distanceBounded (GaussianNamedFiniteProduct.sample f p N x)
      (GaussianNamedFiniteProduct.sample f q N x) (budget N R*(unit p+unit q)) (unit p*unit q) := by
  have rate := sample_distance_at_radius f f p q N R (one*(unit p+unit q)) (unit p*unit q) x x hR
    (positive_product _ _ (unit_positive p) (unit_positive q)) (bounds_at f p N R x hb)
    (bounds_at f q N R x hb) (regular_rows_at f p q N one x hr)
  exact distance_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) (one_mul _)) (.eqRefl _) rate

/-- The original finite folds at two independent common precisions are close. -/
theorem two_clock (f : PR 2) (A : PTm 2) (p q N R x : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hb : Γ ⊢[PRAAx] uniformBounds f A N R x) (hr : Γ ⊢[PRAAx] regularRows f A N x) :
    Γ ⊢[PRAAx] distanceBounded (sample f A p N x) (sample f A q N x)
      (budget N R*(unit p+unit q)) (unit p*unit q) :=
  distance_congr (sample_at f A p N x) (sample_at f A q N x) (.eqRefl _) (.eqRefl _)
    (row_rate (rowF f A) p q N R x hR (row_bounds f A N R x hb) (family_regular f A N x hr))

private theorem raw_regular (f : PR 2) (A : PTm 2) (N R x : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hr : Γ ⊢[PRAAx] rowRegular (rowF f A) N one x) (hb : Γ ⊢[PRAAx] rowBounds (rowF f A) N R x) :
    Γ ⊢[PRAAx] GaussianFastValueCut.regular (rawF (rowF f A)) (budget N R) (rawData N x) := by
  refine .allI (.allI ?_)
  let sh (t : PTm n) := Syn.shift (Syn.shift t)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let p : PTm (n+2) := var 1
  let q : PTm (n+2) := var 0
  let F := rowF f A
  have hR' : Δ ⊢[PRAAx] le one (sh R) := by
    simpa [Δ,sh] using Order.shift_le (Order.shift_le hR)
  have hreg : Δ ⊢[PRAAx] rowRegular F (sh N) one (sh x) := by
    simpa [Δ,sh,Syn.shift] using shift_row_regular (shift_row_regular hr)
  have rate := row_rate F p q (sh N) (sh R) (sh x) hR' (shift_row_bounds (shift_row_bounds hb)) hreg
  simpa [Δ,sh,p,q,Syn.shift] using
    distance_congr (raw_at F p (sh N) (sh x)).eqSymm (raw_at F q (sh N) (sh x)).eqSymm (.eqRefl _) (.eqRefl _) rate

/-- A precision shift turns the finite product into a regular name. -/
theorem name_regular (f : PR 2) (A : PTm 2) (N R x : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hb : Γ ⊢[PRAAx] uniformBounds f A N R x) (hr : Γ ⊢[PRAAx] regularRows f A N x) :
    Γ ⊢[PRAAx] pointCN (nameF f A) (data N R x) :=
  GaussianFastValueCut.name_fast _ _ _ (raw_regular f A N R x hR
    (family_regular f A N x hr) (row_bounds f A N R x hb))

/-- The name is exactly the original product evaluated at its shifted precision. -/
theorem name_at (f : PR 2) (A : PTm 2) (p N R x : PTm n) :
    Γ ⊢[PRAAx] ap2 (nameF f A) p (data N R x) ≐ sample f A (clock N R p) N x :=
  (name_at_modulus (rowF f A) p N (budget N R) x).eqTrans (sample_at f A (clock N R p) N x)

theorem name_bound (f : PR 2) (A : PTm 2) (p N R x : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hb : Γ ⊢[PRAAx] uniformBounds f A N R x) :
    Γ ⊢[PRAAx] bounded (ap2 (nameF f A) p (data N R x)) (pw R N) one :=
  bound_congr (name_at f A p N R x).eqSymm (.eqRefl _) (.eqRefl _)
    (bound_congr (sample_at f A (clock N R p) N x) (.eqRefl _) (.eqRefl _)
      (sample_bound_at_radius (rowF f A) (clock N R p) N R x hR
        (bounds_at _ _ _ _ _ (row_bounds f A N R x hb))))

/-- Compare a name observation with the raw product at the same
requested precision, using an explicit constant. -/
theorem named_to_sample (f : PR 2) (A : PTm 2) (p N R x : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hb : Γ ⊢[PRAAx] uniformBounds f A N R x) (hr : Γ ⊢[PRAAx] regularRows f A N x) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (nameF f A) p (data N R x)) (sample f A p N x)
      (budget N R+one) (unit p) :=
  distance_congr (.eqRefl _) ((raw_at (rowF f A) p N x).eqTrans (sample_at f A p N x)) (.eqRefl _) (.eqRefl _)
    (GaussianNameRingLaws.normalized_to_sample (rawF (rowF f A)) (budget N R) (rawData N x) p
      (raw_regular f A N R x hR (family_regular f A N x hr) (row_bounds f A N R x hb)))

/-- Compare an arbitrary raw observation at p with an arbitrary named
observation at s. The two errors are at most `budget/2^p` and `1/2^s`. -/
theorem named_to_sample_cross (f : PR 2) (A : PTm 2) (s p N R x : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hb : Γ ⊢[PRAAx] uniformBounds f A N R x) (hr : Γ ⊢[PRAAx] regularRows f A N x) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (nameF f A) s (data N R x)) (sample f A p N x)
      (unit p+budget N R*unit s) (unit s*unit p) := by
  let c := clock N R s
  let M := budget N R
  have query : Γ ⊢[PRAAx] le (M*unit s) (unit c) :=
    GaussianFastValueCut.query_budget M s
  have same : Γ ⊢[PRAAx] le ((M*(unit c+unit p))*(unit s*unit p))
      ((unit p+M*unit s)*(unit c*unit p)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ (le_refl (M*unit c*unit s*unit p)) (mul_le_mul_right (unit p*unit p) query))
  have raw := two_clock f A c p N R x hR hb hr
  exact distance_congr (name_at f A s N R x).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive c) (unit_positive p))
      (positive_product _ _ (unit_positive s) (unit_positive p)) same raw)

theorem actual_uniform_product_name_closed (f : PR 2) (A : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      ((le one (var 1) ⋏ uniformBounds f A (var 0) (var 1) (var 2) ⋏ regularRows f A (var 0) (var 2)) ⟶
        pointCN (nameF f A) (data (var 0) (var 1) (var 2))) :=
  closeUniv 3 (.impI (name_regular f A _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

end LeanProofs.IPRA.Analysis.GaussianUniformSampledProductName
