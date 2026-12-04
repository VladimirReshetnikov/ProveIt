import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelGridMesh
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelUniformStoredMargin

/-! # Transfer of the inflated product input to a divisor mesh -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelInflatedGridMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT)
open QuadraticRightBoxGrid (centeredVertex)
open ChangedLevelStoredMargin (productInputAt)
open GeneratedVertexRatioMargin (product storedCap)
open RightGridVertexMargin (liftGrid)
open RationalIntegerNormalization (normalize subst_normalize)

ipra_subst product [GaussianRationalFiniteProduct.subst_qprod, GeneratedVertexNormSamples.subst_samples,
  GeneratedVertexNormSamples.subst_values, subst_length]
theorem subst_storedCap {n m : ℕ} (σ : Fin n → PTm m) (R P C : PTm n) :
    (storedCap R P C).subst σ = storedCap (Syn.subst σ R) (Syn.subst σ P) (Syn.subst σ C) := by
  simp only [storedCap, Fm.subst_all, Fm.subst_imp, subst_lt, subst_entry,
    RationalArgmin.subst_rationalLE, subst_normalize, ZT.subst, ZT.ofNat, Syn.subst_var,
    Syn.up_zero, LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift', subst_length,
    ConciseIPRA.PTm.subst_zero]

ipra_subst productInputAt [subst_storedCap, subst_product, GeneratedVertexNormSamples.subst_samples,
  RationalArgmin.subst_rationalLE, GaussianRationalMetric.subst_squaredTolerance,
  GaussianRationalMetric.subst_qnormSq]

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem query_congr (Q K k v w A B P C : PTm n)
    (e : Γ ⊢[PRAAx] v ≐ w) (h : Γ ⊢[PRAAx] productInputAt Q K k v A B P C) :
    Γ ⊢[PRAAx] productInputAt Q K k w A B P C := by
  let φ : Fm PTm 8 := productInputAt (var 0) (var 1) (var 2) (var 3)
    (var 4) (var 5) (var 6) (var 7)
  have inputs : Γ ⊢[PRAAx] φ.subst ![Q,K,k,v,A,B,P,C] := by
    simpa [φ, subst_productInputAt] using h
  have read := Prf.eqSubst φ ![Q,K,k,v,A,B,P,C] ![Q,K,k,w,A,B,P,C] (fun x => by
    fin_cases x <;> first | exact e | exact .eqRefl _) inputs
  simpa [φ, subst_productInputAt] using read

/-- The input margin on every active vertex of the original inflated mesh.
The stage and all four rational parameters are shared by the whole grid. -/
def gridInput (Q K L H D A B P C : PTm n) : Fm PTm n :=
  let T := denominatorT Q L H D
  .all (.all (le (liftGrid (firstT Q L H D)) (var 1) ⟶
    le (var 1) (liftGrid (num 4*T)) ⟶
    le (var 0) (liftGrid (two*(T*H))) ⟶
    productInputAt (liftGrid Q) (liftGrid K) (liftGrid (samplingPrecisionT D))
      (centeredVertex (liftGrid K) (liftGrid T) (liftGrid H) (var 1) (var 0))
      (liftGrid A) (liftGrid B) (liftGrid P) (liftGrid C)))

private theorem instantiate_column (i t : PTm n) :
    Syn.subst (Syn.up (Syn.inst i)) (liftGrid t) = Syn.shift t := by
  unfold liftGrid
  rw [Syn.subst_shift]
  simp only [Syn.up_succ, ← Syn.shift_subst, Syn.subst_inst_shift]

ipra_subst samplingPrecisionT [QuarticTaylorBudgets.subst_strictBinaryLength]
ipra_subst gridInput [liftGrid, subst_productInputAt, PrincipalRightGridFormula.subst_firstT,
  PrincipalRightGridFormula.subst_denominatorT, subst_samplingPrecisionT,
  ChangedLevelGridMesh.subst_centeredVertex, LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift',
  Syn.up_one, Syn.up_zero]

theorem input_at (Q K L H D A B P C i j : PTm n)
    (h : Γ ⊢[PRAAx] gridInput Q K L H D A B P C)
    (hleft : Γ ⊢[PRAAx] le (firstT Q L H D) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*denominatorT Q L H D))
    (htop : Γ ⊢[PRAAx] le j (two*(denominatorT Q L H D*H))) :
    Γ ⊢[PRAAx] productInputAt Q K (samplingPrecisionT D)
      (centeredVertex K (denominatorT Q L H D) H i j) A B P C := by
  unfold gridInput at h
  have hi := h.allE i
  simp only [Fm.subst_all, Fm.subst_imp, subst_le, subst_productInputAt,
    ChangedLevelGridMesh.subst_centeredVertex, instantiate_column,
    Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.inst_zero] at hi
  have hj := hi.allE j
  simp only [Fm.subst_imp, subst_le, subst_productInputAt,
    ChangedLevelGridMesh.subst_centeredVertex, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hj
  exact ((hj.impE hleft).impE hright).impE htop

/-- An active divisor vertex inherits exactly the product input from the
matching original inflated vertex at the same physical point. -/
theorem input_at_divisor_vertex (q Q K L H D A B P C i j : PTm n)
    (h : Γ ⊢[PRAAx] gridInput Q K L H D A B P C)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (hS : Γ ⊢[PRAAx] le one (denominatorT q L H D))
    (hleft : Γ ⊢[PRAAx] le (firstT q L H D) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*denominatorT q L H D))
    (htop : Γ ⊢[PRAAx] le j (two*(denominatorT q L H D*H))) :
    Γ ⊢[PRAAx] productInputAt Q K (samplingPrecisionT D)
      (centeredVertex K (denominatorT q L H D) H i j) A B P C := by
  let m := quo Q q
  have embed := ChangedLevelGridMesh.active_embedding q Q K L H D i j
    hq hQ hd hS hleft hright htop
  exact query_congr Q K _ _ _ A B P C embed.andE₂.andE₂.andE₂.eqSymm
    (input_at Q K L H D A B P C (i*m) (j*m) h embed.andE₁ embed.andE₂.andE₁
      embed.andE₂.andE₂.andE₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelInflatedGridMargin
