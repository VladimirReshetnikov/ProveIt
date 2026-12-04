import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorWeightedMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorRootFold

/-! # The exterior weighted tolerance on the common mesh of all roots -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorWeightedCommonMesh

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianCoefficientNameBounds (unit)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedRegularContourColumns (weightedColumn windowWeights)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (rootContribution)
open RetainedRectangleAntiderivative (signed)
open RetainedExteriorWeightedCells (Inputs)
open RetainedExteriorWeightedMesh (meshReserve excluded_column_tolerance)
open RetainedWeightedColumnTolerance (precision)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedRectangleRootSelection (crossingBit)
open RetainedInteriorCommonMesh (commonDenominator localFactor local_factor_correct)
open RetainedExteriorRootFold (factor_ge)
open RetainedPoleStripGeometry (cap)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst rootContribution [GaussianRationalFubini.subst_column]
ipra_subst signed

/-- The column uses only the three exact rectangle parameters. -/
@[simp] theorem subst_weightedColumn {m : ℕ} (σ : Fin n → PTm m) (K y h J S L U Hg R i : PTm n) :
    Syn.subst σ (weightedColumn K y h J S L U Hg R i) = weightedColumn (Syn.subst σ K) (Syn.subst σ y)
      (Syn.subst σ h) (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ L) (Syn.subst σ U) (Syn.subst σ Hg)
      (Syn.subst σ R) (Syn.subst σ i) := by
  let col {u : ℕ} (K y h J S L U Hg R i : PTm u) : PTm u := signed
    (rootContribution R (RetainedHorizontalContourFold.queryRows J S L zero U)
      (RetainedHorizontalContourFold.weightRows K y h S L zero U) (rowCount S L) i)
    (rootContribution R (RetainedHorizontalContourFold.queryRows J S L U zero)
      (RetainedHorizontalContourFold.weightRows K y h S L U zero) (rowCount S L) i)
    (rootContribution R (windowQueries J S Hg U) (windowWeights K y h S Hg U) (two*U) i)
    (rootContribution R (RetainedLeftContourFold.queryRows J S L U)
      (RetainedLeftContourFold.weightRows K y h S L U) (two*U) i)
  change Syn.subst σ (col K y h J S L U Hg R i) = col (Syn.subst σ K) (Syn.subst σ y)
    (Syn.subst σ h) (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ L) (Syn.subst σ U) (Syn.subst σ Hg)
    (Syn.subst σ R) (Syn.subst σ i)
  simp [col,two]

theorem column_congr_mesh (K y h J Hg R i : PTm n) {S L U S' L' U' : PTm n}
    (eS : Γ ⊢[PRAAx] S ≐ S') (eL : Γ ⊢[PRAAx] L ≐ L') (eU : Γ ⊢[PRAAx] U ≐ U') :
    Γ ⊢[PRAAx] weightedColumn K y h J S L U Hg R i ≐ weightedColumn K y h J S' L' U' Hg R i := by
  ipra_congr (weightedColumn (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
    with [.eqRefl K,.eqRefl y,.eqRefl h,.eqRefl J,eS,eL,eU,.eqRefl Hg,.eqRefl R,.eqRefl i]

/-- The exact common refinement `F * commonDenominator R` pays the
same literal exterior column, even with a nonreduced or repeated root. -/
theorem common_mesh_excluded (p K B H C Q y h J S₀ L₀ U₀ F R i Hg V : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hL₀ : Γ ⊢[PRAAx] le L₀ (two*S₀)) (hlo : Γ ⊢[PRAAx] le S₀ (num 4*L₀))
    (hU₀ : Γ ⊢[PRAAx] le U₀ (S₀*H)) (hW : Γ ⊢[PRAAx] le U₀ (S₀*Hg))
    (hF : Γ ⊢[PRAAx] le one F) (live : Γ ⊢[PRAAx] lt i (length R))
    (hcap : Γ ⊢[PRAAx] le (cap J S₀ U₀ (entry R i)) C)
    (hden : Γ ⊢[PRAAx] le (S₀*rawDen (entry R i)) Q)
    (hV : Γ ⊢[PRAAx] le one V) (hp : Γ ⊢[PRAAx] le (precision Q y h H V) p)
    (hm : Γ ⊢[PRAAx] le (meshReserve p B H C Q J (entry R i) y h V) F)
    (clock : Γ ⊢[PRAAx] le (requiredClock p B (H+two) ((F*commonDenominator R)*S₀)) K)
    (miss : Γ ⊢[PRAAx] crossingBit J S₀ L₀ U₀ (entry R i) ≐ zero) :
    let A := F*commonDenominator R
    Γ ⊢[PRAAx] distanceBounded (weightedColumn K y h J (A*S₀) (A*L₀) (A*U₀) Hg R i) qzero one V := by
  let A := F*commonDenominator R
  let f := localFactor F R i
  let r := entry R i
  let d := rawDen r
  let t := f*S₀
  let S := t*d
  let L := f*(L₀*d)
  let U := f*(U₀*d)
  have hf := local_factor_correct F R i hF live
  have scale (x : PTm n) : Γ ⊢[PRAAx] A*x ≐ f*(x*d) :=
    (congrMul hf.andE₂ (.eqRefl x)).eqTrans (by ipra_ring)
  have es : Γ ⊢[PRAAx] A*S₀ ≐ S := (scale S₀).eqTrans (by dsimp [S,t]; ipra_ring)
  have hclock : Γ ⊢[PRAAx] le (requiredClock p B (H+two) S) K := by
    apply le_congr _ (.eqRefl K) clock
    ipra_congr (requiredClock (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl p,.eqRefl B,.eqRefl (H+two),es]
  have ht := positive_product _ _ hf.andE₁ hS₀
  have hL : Γ ⊢[PRAAx] le L (two*S) :=
    le_congr (.eqRefl _) (by dsimp [S,t]; ipra_ring) (mul_le_mul_left f (mul_le_mul_right d hL₀))
  have hxl : Γ ⊢[PRAAx] le S (num 4*L) :=
    le_congr (by dsimp [S,t]; ipra_ring) (by dsimp [L]; ipra_ring) (mul_le_mul_left f (mul_le_mul_right d hlo))
  have hY (A₀ : PTm n) (a : Γ ⊢[PRAAx] le U₀ (S₀*A₀)) : Γ ⊢[PRAAx] le U (S*A₀) :=
    le_congr (.eqRefl _) (by dsimp [S,t]; ipra_ring) (mul_le_mul_left f (mul_le_mul_right d a))
  have fact : Γ ⊢[PRAAx] le f S :=
    le_trans (le_congr (Common.mul_one_right f) (.eqRefl _) (mul_le_mul_left f hS₀))
      (le_congr (Common.mul_one_right t) (.eqRefl _) (mul_le_mul_left t (raw_den_positive r)))
  have result := excluded_column_tolerance p K B H C Q y h J S₀ L₀ U₀ f R i Hg V
    hS₀ hcap hden hV hp miss ⟨hy,hh,hB,ht,hL,hxl,hY H hU₀,hclock⟩ (hY Hg hW)
    (le_trans hm (le_trans (factor_ge F R i live) fact))
  exact distance_congr (column_congr_mesh K y h J Hg R i es (scale L₀) (scale U₀)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorWeightedCommonMesh
