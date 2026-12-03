import IPRADerivations.AnalyticNumberTheory.GRH.RetainedWideEvaluatorAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.RightGridVertexTranslation

/-!
# Agreement at actual report vertices on the right

Read the literal centered Horner vertex as the displacement of the raw
query. Vertices with real part in [3,4] and the report's height bound
satisfy the wider disk guard in iPRA.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWideVertexAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (normSq normSq_code normSq_neg scale oneCode eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add re_sub im_sub re_scale im_scale re_one im_one)
open GaussianRationalHorner (represents ofGaussian_represents qadd_represents represents_rescale represents_congr
  canonical_unique canonical_pair)
open GaussianRationalMetric (qsub_represents qsub_canonical bounded_of_cleared bounded)
open GaussianNameEquivalence (crossEquivalent cross_data_congr)
open GaussianDominantPairAlgebra (radius_represents radiusNumerator)
open GaussianRationalNaturalScale (natural_point_represents)
open RationalNormalForm (normalize_well_formed)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorWideCutoffTail (reducedAnchor wideRadiusNumerator anchor_decomposition)
open RetainedLocalEvaluatorAgreement (centeredQuery rawData)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

/-- Both evaluators use exactly the same Gaussian-rational displacement at
the common mesh vertex. -/
theorem query_eq_vertex (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] centeredQuery J i S j (S*H) S ≐ centeredVertex J S H i j := by
  let A := anchor J
  let Y := S*H
  let P := ComplexPhase.numerator j Y
  let C := coordinate i S j Y S
  have hReal := radius_represents i S hS
  have hImag : Γ ⊢[PRAAx] represents (ordinate j Y S) P S :=
    ofGaussian_represents _ _ hS
  have hC : Γ ⊢[PRAAx] represents C (ComplexLogarithmRemainder.add (radiusNumerator i) P) S :=
    qadd_represents _ _ _ _ _ hS hReal hImag
  have hA := represents_rescale _ _ _ S (natural_point_represents (Γ := Γ) A)
  have ha := represents_congr (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _)) (one_mul S) hA
  have hd := qsub_represents _ _ _ _ S hS hC ha
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (ComplexLogarithmRemainder.add (radiusNumerator i) P)
        (scale S (scale A oneCode))) (vertexNumerator J S H i j) := by
    apply equal_of_values
    · rw [re_sub,re_add,re_scale,re_scale,re_one]
      simp only [radiusNumerator,P,ComplexPhase.numerator,vertexNumerator,eval_re_code,A]
      simp only [ZT.ofNat,ZT.toZ]
      ipra_simps
      ring
    · rw [im_sub,im_add,im_scale,im_scale,im_one]
      simp only [radiusNumerator,P,ComplexPhase.numerator,vertexNumerator,eval_im_code,Y]
      simp only [ZT.ofNat,ZT.toZ]
      ipra_simps
      ring
  exact canonical_unique _ _ _ _ (qsub_canonical _ _)
    (canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)) hS
    (represents_congr (.eqRefl _) e (.eqRefl _) hd) (centered_vertex_represents J S H i j hS)

private theorem anchor_four_and_square (J : PTm n) :
    Γ ⊢[PRAAx] le (num 4) (anchor J) ⋏ (anchor J ≐ num 1024*((J+num 12)*(J+num 12))) := by
  have eqA : Γ ⊢[PRAAx] anchor J ≐ num 1024*((J+num 12)*(J+num 12)) :=
    congrMul (pw_numeral 2 10) (Common.pw_two _)
  have hJ : Γ ⊢[PRAAx] le one (J+num 12) :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
  have hs := Common.mul_le_mul hJ hJ
  have lower : Γ ⊢[PRAAx] le (num 4) (num 1024*((J+num 12)*(J+num 12))) := by
    ipra_le 1024*sl hs + sl (zero_le (num 1020))
  exact .andI (le_congr (.eqRefl _) eqA.eqSymm lower) eqA

private theorem ordinate_square (S H j : PTm n) (hj : Γ ⊢[PRAAx] le j (two*(S*H))) :
    Γ ⊢[PRAAx] le (normSq (ComplexPhase.numerator j (S*H))) ((S*H)*(S*H)) := by
  have h := mul_le_mul_right j hj
  ipra_le sl h using
    simp only [ComplexPhase.numerator,normSq_code,ZT.ofNat,ZT.toZ]
    ipra_simps
    ring

theorem vertex_in_wide_disk (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le (num 3*S) i)
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S H i j) (wideRadiusNumerator J) (num 128) := by
  let A := anchor J
  let V := reducedAnchor J
  let G := num 128*V
  let X := monus (S*A) i
  let Z := ComplexPhase.numerator j (S*H)
  have ha := anchor_four_and_square (Γ := Γ) J
  have hA : Γ ⊢[PRAAx] le i (S*A) :=
    le_trans hr (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left S ha.andE₁))
  have hSplit : Γ ⊢[PRAAx] A ≐ V+num 3 :=
    (anchor_decomposition J).eqTrans (by ipra_ring)
  have ex := natEq (eq_add_of_le hA)
  have eg := natEq hSplit
  have hX : Γ ⊢[PRAAx] le (num 128*X) (G*S) := by
    ipra_le 128*sl hl using
      dsimp only [G]
      ipra_simps
      linear_combination 128*ex - 128*𝔞 S*eg
  have hY := ordinate_square S H j hj
  have hH' : Γ ⊢[PRAAx] le H (J+num 12) :=
    le_trans hH (le_of_eq_add (d := num 4) (by ipra_ring))
  have hH2 := Common.mul_le_mul hH' hH'
  have ea := natEq ha.andE₂
  have hGrow : Γ ⊢[PRAAx] le (num 16384*(H*H)) (num 254*G+num 16129) := by
    ipra_le 16384*sl hH2 + 32496*sl ha.andE₁ + sl (zero_le (num 48577)) using
      dsimp only [G]
      ipra_simps
      linear_combination 16*ea - 32512*eg
  have eNorm : Γ ⊢[PRAAx] normSq (vertexNumerator J S H i j) ≐ X*X+normSq Z := by
    apply deriveNat
    ipra_simps
    simp only [vertexNumerator,Z,ComplexPhase.numerator,normSq_code,ZT.ofNat,ZT.toZ]
    dsimp only [A,X] at ex ⊢
    ipra_simps
    rw [ex]
    ring
  have eNorm' := natEq eNorm
  apply bounded_of_cleared _ _ _ _ _ hS (Common.one_le_succ (num 127)) (centered_vertex_represents J S H i j hS)
  have hx2 := Common.mul_le_mul hX hX
  have hg := mul_le_mul_right (S*S) hGrow
  ipra_le sl hx2 + 16384*sl hY + sl hg using
    rw [eNorm']
    dsimp only [wideRadiusNumerator,NonprincipalTaylorWideWeight.radiusNumerator,G,Z]
    ipra_simps
    ring

theorem vertex_ordinate_bound (S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient j (S*H) S) H one := by
  apply bounded_of_cleared _ _ _ _ _ hS (le_refl one) (ComplexPhase.coefficient_represents _ _ _ hS)
  have h := ordinate_square S H j hj
  have e : Γ ⊢[PRAAx] one*one*normSq (ComplexLogarithmRemainder.neg (ComplexPhase.numerator j (S*H))) ≐
      normSq (ComplexPhase.numerator j (S*H)) :=
    (congrMul (one_mul one) (.eqRefl _)).eqTrans ((one_mul _).eqTrans (normSq_neg _))
  exact le_congr e.eqSymm (by ipra_ring) h

/-- On the report vertices with real part in [3,4], the literal original
Taylor vertex and the corresponding raw query agree in iPRA. -/
theorem cross_agreement_at_vertex (q ordinal J S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le (num 3*S) i)
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
      (RetainedTaylorEvaluationName.data q ordinal J (centeredVertex J S H i j)) (rawData q ordinal i S j (S*H) S H) := by
  let z := centeredQuery J i S j (S*H) S
  have e := query_eq_vertex J S H i j hS
  have hz : Γ ⊢[PRAAx] bounded z (wideRadiusNumerator J) (num 128) :=
    GaussianRationalReciprocal.bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
      (vertex_in_wide_disk J S H i j hS hl hr hj hH)
  have hLeft : Γ ⊢[PRAAx] le S (two*i) := by
    ipra_le 2*sl hl + 5*sl (zero_le S)
  have hRaw : Γ ⊢[PRAAx] RawCharacterCauchyName.source q ordinal i S j (S*H) S H :=
    .andI hq (.andI ho (.andI hS (.andI hLeft (.andI hS (vertex_ordinate_bound S H j hS hj)))))
  have target := RetainedWideEvaluatorAgreement.cross_agreement q ordinal J i S j (S*H) S H (.andI hRaw hz)
  exact cross_data_congr _ _ _ _ _ _ (congrPairT (.eqRefl _) (congrPairT (.eqRefl _) e)) (.eqRefl _) target

/-- The report vertex comparison as a closed statement of iPRA. -/
theorem vertex_agreement_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    ((le one (var 0) ⋏ lt (var 1) (count (var 0)) ⋏ le one (var 3) ⋏
      le (num 3*var 3) (var 5) ⋏ le (var 5) (num 4*var 3) ⋏
      le (var 6) (two*(var 3*var 4)) ⋏ le (var 4) (var 2+num 8)) ⟶
      crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
        (RetainedTaylorEvaluationName.data (var 0) (var 1) (var 2)
          (centeredVertex (var 2) (var 3) (var 4) (var 5) (var 6)))
        (rawData (var 0) (var 1) (var 5) (var 3) (var 6) (var 3*var 4) (var 3) (var 4))) := by
  apply closeUniv 7
  refine .impI ?_
  exact cross_agreement_at_vertex (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWideVertexAgreement
