import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianRatioProductMargin

/-!
# Selected margins for the actual generated vertex samples

The caps refer to the stored rational squared norms. The product uses
the corresponding array of scheduled Gaussian values at the same
vertex. These hypotheses give a rational margin at any live index.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedVertexRatioMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalMetric (qnormSq squaredTolerance)
open GaussianSampleMarginComparison (selectedMargin)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalIntegerNormalization (normalize)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (samples values vertexSamples values_length samples_length
  samples_qnormSq subst_values subst_samples)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The factor body reads its index from the actual Gaussian array. -/
def entryBody : PTm 2 := entry (var 1) (var 0)

theorem entryBody_at (i x : PTm n) : inst2 entryBody i x = entry x i := by
  simp only [entryBody,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The product over the actual Gaussian values at a common centered query. -/
def product (q J k w : PTm n) : PTm n :=
  qprod entryBody (length (samples q J k w)) (values q J k w)

/-- The product over the generated values at a given rational vertex. -/
def vertexProduct (q J k S H i j : PTm n) : PTm n :=
  product q J k (centeredVertex J S H i j)

/-- A rational cap on every stored squared norm in the sample array. -/
def storedCap (R P Q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (length R)) ⟶
    rationalLE (entry (Syn.shift R) (var 0))
      (normalize (ZT.ofNat (Syn.shift P)) (Syn.shift Q)))

/-- The stored principal sample is always a live slot. -/
theorem vertex_principal_live (q J k S H i j : PTm n) :
    Γ ⊢[PRAAx] lt zero (length (vertexSamples q J k S H i j)) :=
  Order.zero_lt_of_eq_succ (samples_length q J k (centeredVertex J S H i j))

/-- Each retained nonprincipal packet has a live slot after the principal slot. -/
theorem vertex_packet_live (q J k S H i j r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (count q)) :
    Γ ⊢[PRAAx] lt (succ r) (length (vertexSamples q J k S H i j)) := by
  have hh : Γ ⊢[PRAAx] lt (succ r) (succ (count q)) :=
    (succ_monus_succ (succ r) (count q)).eqTrans hr
  exact lt_congr (.eqRefl _) (samples_length q J k (centeredVertex J S H i j)).eqSymm hh

/-- A product margin and caps on the stored samples give the selected
rational margin at any live index of the actual generated array. -/
theorem selected_stored_margin (q J k w r A B P Q : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (length (samples q J k w)))
    (hB : Γ ⊢[PRAAx] le one B)
    (hP : Γ ⊢[PRAAx] le one P)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hcap : Γ ⊢[PRAAx] storedCap (samples q J k w) P Q)
    (hprod : Γ ⊢[PRAAx] rationalLE (squaredTolerance A B) (qnormSq (product q J k w))) :
    Γ ⊢[PRAAx] rationalLE (selectedMargin A B P Q (length (samples q J k w)))
      (entry (samples q J k w) r) := by
  let R := samples q J k w
  let V := values q J k w
  let L := length R
  have hL : Γ ⊢[PRAAx] length V ≐ L :=
    (values_length q J k w).eqTrans (samples_length q J k w).eqSymm
  change Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
    rationalLE (entry (Syn.shift R) (var 0))
      (normalize (ZT.ofNat (Syn.shift P)) (Syn.shift Q))) at hcap
  have gasCap : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      rationalLE (qnormSq (inst2 entryBody (var 0) (Syn.shift V)))
        (normalize (ZT.ofNat (Syn.shift P)) (Syn.shift Q))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
    have hsL : Δ ⊢[PRAAx] length (Syn.shift V) ≐ Syn.shift L := by
      simpa only [Syn.shift, length, subst_fstT] using (Order.shift_eq hL).wk
    have hV : Δ ⊢[PRAAx] lt (var 0) (length (Syn.shift V)) :=
      lt_congr (.eqRefl _) hsL.eqSymm Prf.hyp0
    have hv : Syn.shift V = values (Syn.shift q) (Syn.shift J) (Syn.shift k) (Syn.shift w) := by
      simp only [V,Syn.shift,subst_values]
    have hs : Syn.shift R = samples (Syn.shift q) (Syn.shift J) (Syn.shift k) (Syn.shift w) := by
      simp only [R,Syn.shift,subst_samples]
    have hnorm : Δ ⊢[PRAAx] qnormSq (entry (Syn.shift V) (var 0)) ≐ entry (Syn.shift R) (var 0) := by
      rw [hv,hs]
      exact samples_qnormSq _ _ _ _ _ (by rwa [← hv])
    rw [entryBody_at]
    exact rationalLE_congr hnorm.eqSymm (.eqRefl _) (.impE hcap.allOpen.wk Prf.hyp0)
  have hmargin := GaussianRatioProductMargin.selected_sample_margin
    entryBody V L r A B P Q hr hB hP hQ gasCap hprod
  rw [entryBody_at] at hmargin
  have hr' : Γ ⊢[PRAAx] lt r (length V) := lt_congr (.eqRefl _) hL.eqSymm hr
  exact rationalLE_congr (.eqRefl _) (samples_qnormSq q J k w r hr') hmargin

/-- The selected-factor inequality at a rational vertex, with hypotheses on
the actual product and the actual stored samples at that vertex. -/
theorem selected_vertex_margin (q J k S H i j r A B P Q : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (length (vertexSamples q J k S H i j)))
    (hB : Γ ⊢[PRAAx] le one B)
    (hP : Γ ⊢[PRAAx] le one P)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hcap : Γ ⊢[PRAAx] storedCap (vertexSamples q J k S H i j) P Q)
    (hprod : Γ ⊢[PRAAx] rationalLE (squaredTolerance A B) (qnormSq (vertexProduct q J k S H i j))) :
    Γ ⊢[PRAAx] rationalLE (selectedMargin A B P Q (length (vertexSamples q J k S H i j)))
      (entry (vertexSamples q J k S H i j) r) :=
  selected_stored_margin q J k (centeredVertex J S H i j) r A B P Q hr hB hP hQ hcap hprod

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedVertexRatioMargin
