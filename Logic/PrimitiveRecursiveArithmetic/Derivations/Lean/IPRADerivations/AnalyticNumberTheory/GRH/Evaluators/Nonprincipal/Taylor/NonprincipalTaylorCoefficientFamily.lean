import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCoefficientName

/-!
# The original nonprincipal Taylor coefficients as one Gaussian family

The degree stays as an open argument while the modulus, retained packet
and anchor are shared. The family delegates each observation to the
same compiled scalar name.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientFamily

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (CN regularCoefficient unit)
open GaussianEuclideanDistanceName (point_cn_at)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalMetric (distanceBounded)
open NonprincipalTaylorCoefficientName (nameF name_pointCN sample sample_at sample_canonical source subst_source)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The shared modulus, retained packet, and anchor index. -/
def data (q b J : PTm k) : PTm k := pairT (pairT q b) J

private def packed (j s x : PTm k) : PTm k :=
  ap2 nameF s (pairT (fstT x) (pairT (sndT x) j))

/-- Open degree, requested precision, and shared data. -/
def coefficientF : PR 3 := PTm.toPR (packed (var 0) (var 1) (var 2))

ipra_subst data
ipra_subst packed [subst_ap2]

theorem coefficient_point_at (j s q b J : PTm k) : Γ ⊢[PRAAx]
    ap3 coefficientF j s (data q b J) ≐ ap2 nameF s (NonprincipalTaylorCoefficientName.data q b J j) := by
  let x := data q b J
  have run : Γ ⊢[PRAAx] ap3 coefficientF j s x ≐ packed j s x := by
    simpa only [coefficientF,ap3,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) (var 2) : PTm 3) ![j,s,x]
  have left : Γ ⊢[PRAAx] fstT x ≐ pairT q b := fst_pair _ _
  have right : Γ ⊢[PRAAx] sndT x ≐ J := snd_pair _ _
  exact run.eqTrans (congrAp2 nameF (.eqRefl _) (congrPairT left (congrPairT right (.eqRefl _))))

theorem coefficient_at (j s q b J : PTm k) : Γ ⊢[PRAAx]
    ap3 coefficientF j s (data q b J) ≐ sample s q b J j :=
  (coefficient_point_at j s q b J).eqTrans (sample_at s q b J j)

theorem coefficient_canonical (j s q b J : PTm k) : Γ ⊢[PRAAx]
    canonical (ap3 coefficientF j s (data q b J)) :=
  canonical_congr (coefficient_at j s q b J) (sample_canonical s q b J j)

theorem coefficient_regular_at (j s t q b J : PTm k) (h : Γ ⊢[PRAAx] source q b) :
    Γ ⊢[PRAAx] distanceBounded (ap3 coefficientF j s (data q b J))
      (ap3 coefficientF j t (data q b J)) (unit s+unit t) (unit s*unit t) :=
  distance_congr (coefficient_point_at j s q b J).eqSymm (coefficient_point_at j t q b J).eqSymm
    (.eqRefl _) (.eqRefl _) (point_cn_at nameF _ s t (name_pointCN q b J j h))

/-- Regularity at arbitrary open degree. -/
theorem coefficient_regular (j q b J : PTm k) (h : Γ ⊢[PRAAx] source q b) :
    Γ ⊢[PRAAx] regularCoefficient coefficientF j (data q b J) := by
  let sh (x : PTm k) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  have h' : Δ ⊢[PRAAx] source (sh q) (sh b) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift
  refine .allI (.allI ?_)
  simpa only [regularCoefficient,Δ,sh,Syn.shift,subst_data] using
    coefficient_regular_at (sh j) (var 1) (var 0) (sh q) (sh b) (sh J) h'

/-- The same coefficient program supplies a name at any finite horizon. -/
theorem coefficient_name (N q b J : PTm k) (h : Γ ⊢[PRAAx] source q b) :
    Γ ⊢[PRAAx] CN coefficientF N (data q b J) := by
  have h' : Γ.map Fm.shift ⊢[PRAAx] source (Syn.shift q) (Syn.shift b) := by
    simpa only [Fm.shift,Syn.shift,subst_source] using h.shift
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_data] using
    coefficient_regular (var 0) (Syn.shift q) (Syn.shift b) (Syn.shift J) h'.wk

theorem name_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (source (var 0) (var 1) ⟶ CN coefficientF (var 3) (data (var 0) (var 1) (var 2))) :=
  closeUniv 4 (.impI (coefficient_name _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientFamily
