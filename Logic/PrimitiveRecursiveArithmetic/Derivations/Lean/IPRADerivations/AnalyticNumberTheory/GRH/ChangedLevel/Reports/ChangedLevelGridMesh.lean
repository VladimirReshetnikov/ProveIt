import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexTranslation
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeChain

/-! # Exact embedding of divisor report vertices into the inflated mesh -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelGridMesh

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open GaussianRationalHorner (canonical canonical_pair canonical_unique represents_congr represents_rescale)
open RationalNormalForm (normalize_well_formed)
open GaussianRootAlgebra (equal_of_values re_scale im_scale)
open ComplexLogarithmRemainder (scale eval_re_code eval_im_code)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open PrincipalRightGridFormula (denominatorT firstT denominator_scale first_scale)
open QuadraticRightBoxGrid (centeredVertex)

ipra_subst centeredVertex [RationalIntegerNormalization.subst_normalize,ZT.subst,
  QuarticTaylorCoefficientProgram.subst_anchor]

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem vertex_canonical (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] canonical (centeredVertex J S H i j) :=
  canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)

/-- Multiplying a common mesh denominator and both coordinates by the
same positive factor preserves the canonical centered query code. -/
theorem centered_vertex_scale (J S H i j m : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] centeredVertex J S H i j ≐ centeredVertex J (S*m) H (i*m) (j*m) := by
  have hSm := Common.one_le_mul _ _ hS hm
  have repr := represents_rescale _ _ _ m (centered_vertex_represents J S H i j hS)
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (scale m (vertexNumerator J S H i j)) (vertexNumerator J (S*m) H (i*m) (j*m)) := by
    apply equal_of_values
    · rw [re_scale]
      simp only [vertexNumerator, eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · rw [im_scale]
      simp only [vertexNumerator, eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact canonical_unique _ _ _ _ (vertex_canonical J S H i j hS)
    (vertex_canonical J (S*m) H (i*m) (j*m) hSm) hSm
    (represents_congr (.eqRefl _) same (.eqRefl _) repr)
    (centered_vertex_represents J (S*m) H (i*m) (j*m) hSm)

theorem mesh_scale (q Q L H D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hd : Γ ⊢[PRAAx] dvd q Q) :
    let m := quo Q q
    Γ ⊢[PRAAx] denominatorT Q L H D ≐ denominatorT q L H D*m ⋏
      firstT Q L H D ≐ firstT q L H D*m := by
  let m := quo Q q
  have eq := eq_of_dvd' hq hd
  have den : Γ ⊢[PRAAx] denominatorT Q L H D ≐ denominatorT (q*m) L H D := by
    ipra_congr (denominatorT (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [eq,.eqRefl L,.eqRefl H,.eqRefl D] using [PrincipalRightGridFormula.subst_denominatorT]
  have first : Γ ⊢[PRAAx] firstT Q L H D ≐ firstT (q*m) L H D := by
    ipra_congr (firstT (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [eq,.eqRefl L,.eqRefl H,.eqRefl D] using [PrincipalRightGridFormula.subst_firstT]
  exact .andI (den.eqTrans (denominator_scale q L H D m)) (first.eqTrans (first_scale q L H D m))

/-- The divisor coordinates map to an active inflated vertex, with
the exact same centered query at the inflated Taylor center. -/
theorem active_embedding (q Q K L H D i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (hS : Γ ⊢[PRAAx] le one (denominatorT q L H D))
    (hleft : Γ ⊢[PRAAx] le (firstT q L H D) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*denominatorT q L H D))
    (hj : Γ ⊢[PRAAx] le j (two*(denominatorT q L H D*H))) :
    let m := quo Q q
    let S := denominatorT q L H D
    let T := denominatorT Q L H D
    Γ ⊢[PRAAx] le (firstT Q L H D) (i*m) ⋏ le (i*m) (num 4*T) ⋏ le (j*m) (two*(T*H)) ⋏
      centeredVertex K S H i j ≐ centeredVertex K T H (i*m) (j*m) := by
  let m := quo Q q
  let S := denominatorT q L H D
  let T := denominatorT Q L H D
  have hqp := Common.pos_of_one_le hq
  have hm : Γ ⊢[PRAAx] le one m :=
    (ChangedLevelPrimeChain.quotient_endpoints q Q hqp (Common.pos_of_one_le hQ) hd).andE₁
  have scaleEq := mesh_scale q Q L H D hqp hd
  have left : Γ ⊢[PRAAx] le (firstT Q L H D) (i*m) :=
    le_congr scaleEq.andE₂.eqSymm (.eqRefl _) (mul_le_mul_right m hleft)
  have rEq : Γ ⊢[PRAAx] (num 4*S)*m ≐ num 4*T :=
    (by ipra_ring : Γ ⊢[PRAAx] (num 4*S)*m ≐ num 4*(S*m)).eqTrans
      (congrMul (.eqRefl _) scaleEq.andE₁.eqSymm)
  have right := le_congr (.eqRefl _) rEq (mul_le_mul_right m hright)
  have jEq : Γ ⊢[PRAAx] (two*(S*H))*m ≐ two*(T*H) :=
    (by ipra_ring : Γ ⊢[PRAAx] (two*(S*H))*m ≐ two*((S*m)*H)).eqTrans
      (congrMul (.eqRefl _) (congrMul scaleEq.andE₁.eqSymm (.eqRefl _)))
  have top := le_congr (.eqRefl _) jEq (mul_le_mul_right m hj)
  have center : Γ ⊢[PRAAx] centeredVertex K (S*m) H (i*m) (j*m) ≐ centeredVertex K T H (i*m) (j*m) := by
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl K,scaleEq.andE₁.eqSymm,.eqRefl H,.eqRefl (i*m),.eqRefl (j*m)]
      using [subst_centeredVertex]
  exact .andI left (.andI right (.andI top ((centered_vertex_scale K S H i j m hS hm).eqTrans center)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelGridMesh
