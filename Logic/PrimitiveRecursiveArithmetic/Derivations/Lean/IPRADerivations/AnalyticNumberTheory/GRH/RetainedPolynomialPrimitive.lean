import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalPolynomialEulerSlope
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalUniformFirstOrderPolynomial
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaProductValue

/-! # The finite primitive of a stored Gaussian rational contour polynomial -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPolynomialPrimitive

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (qmul qzero evaluate hornerF horner_congr_entries horner_canonical)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (qone reciprocal bound_congr)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at subst_canonicalCoefficients qmul_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product natScale_congr)
open GaussianEulerBetaProductValue (natural_point_lower)
open GaussianRationalLinearProduct (padded_inside padded_outside)
open GaussianRationalPolynomialBuffers (appendZero append_lookup append_length append_evaluation subst_appendZero)
open GaussianRationalEulerCoefficients (euler euler_length euler_lookup euler_constant)
open GaussianRationalPolynomialEulerSlope (euler_slope)
open GaussianRationalFirstOrderPolynomial (slope remainder)
open GaussianRationalUniformFirstOrderPolynomial (constant first_order_bound)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def row (C N i : PTm n) : PTm n :=
  qmul (reciprocal (naturalPoint (monus (succ N) i))) (entry C i)

private def body : PTm 2 := row (fstT (var 1)) (sndT (var 1)) (var 0)

private def head (C N : PTm n) : PTm n := sequence body (succ N) (pairT C N)

/-- Divide each descending coefficient by its new exponent and append
the zero integration constant. -/
def primitive (C N : PTm n) : PTm n := appendZero (head C N)

ipra_subst row
ipra_subst head [subst_sequence]
ipra_subst primitive
ipra_subst euler [subst_sequence]

private theorem head_length (C N : PTm n) : Γ ⊢[PRAAx] length (head C N) ≐ succ N :=
  sequence_length _ _ _

theorem primitive_length (C N : PTm n) : Γ ⊢[PRAAx] length (primitive C N) ≐ succ (succ N) :=
  (append_length _).eqTrans (congrSucc (head_length C N))

private theorem head_at (C N i : PTm n) (h : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] entry (head C N) i ≐ row C N i := by
  refine (sequence_decode body h).eqTrans ?_
  simp only [body,inst2,subst_row,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (row (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair C N,snd_pair C N,.eqRefl i]

private theorem primitive_at (C N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] entry (primitive C N) i ≐ row C N i := by
  let P := head C N
  have ht : Γ ⊢[PRAAx] lt i (length P) := lt_congr (.eqRefl _) (head_length C N).eqSymm hi
  exact (append_lookup P i (le_of_lt ht)).eqTrans ((padded_inside P (length P) i ht).eqTrans (head_at C N i hi))

private theorem append_inside (C N i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hi : Γ ⊢[PRAAx] lt i (succ N)) : Γ ⊢[PRAAx] entry (appendZero C) i ≐ entry C i := by
  have ht : Γ ⊢[PRAAx] lt i (length C) := lt_congr (.eqRefl _) hC.eqSymm hi
  exact (append_lookup C i (le_of_lt ht)).eqTrans (padded_inside C (length C) i ht)

private theorem euler_interior (C N i : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] entry (euler (primitive C N) (succ N)) i ≐ entry (appendZero C) i := by
  let m := monus (succ N) i
  let t := naturalPoint m
  let u := entry C i
  let P := primitive C N
  have pos := Common.one_le_monus_of_lt i (succ N) hi
  have prod := reciprocal_identity_of_lower t m one pos (le_refl one) (natural_point_lower m)
  have hu := canonical_coefficient_at C i hc (lt_congr (.eqRefl _) hC.eqSymm hi)
  have eq : Γ ⊢[PRAAx] natScale m (row C N i) ≐ u :=
    (natScale_as_product m _).eqTrans ((qmul_associative t (reciprocal t) u).eqSymm.eqTrans
      ((qmul_congr prod (.eqRefl _)).eqTrans ((qmul_commutative qone u).eqTrans (qmul_one_right u hu))))
  exact (euler_lookup P (succ N) i (le_of_lt hi)).eqTrans
    ((natScale_congr (.eqRefl _) (primitive_at C N i hi)).eqTrans (eq.eqTrans (append_inside C N i hC hi).eqSymm))

private theorem euler_entry (C N i : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hi : Γ ⊢[PRAAx] lt i (succ (succ N))) :
    Γ ⊢[PRAAx] entry (euler (primitive C N) (succ N)) i ≐ entry (appendZero C) i := by
  let P := primitive C N
  let Q := euler P (succ N)
  have a : Γ ⊢[PRAAx] le i (succ N) := Order.le_of_lt_succ hi
  refine .orE (lt_or_eq_of_le a) (euler_interior C N i hC.wk hc.wk Prf.hyp0) ?_
  have eq : (i ≐ succ N) :: Γ ⊢[PRAAx] i ≐ succ N := .hyp0
  have same : (i ≐ succ N) :: Γ ⊢[PRAAx] i ≐ length C := eq.eqTrans hC.wk.eqSymm
  have right : (i ≐ succ N) :: Γ ⊢[PRAAx] entry (appendZero C) i ≐ qzero :=
    (append_lookup C i (le_congr same.eqSymm (.eqRefl _) (le_refl _))).eqTrans
      (padded_outside C (length C) i (le_congr (.eqRefl _) same.eqSymm (le_refl _)))
  exact ((entry_congr (.eqRefl Q) eq).eqTrans (euler_constant P (succ N))).eqTrans right.eqSymm

private theorem euler_value (C N z : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C) :
    Γ ⊢[PRAAx] evaluate (euler (primitive C N) (succ N)) z ≐ evaluate (appendZero C) z := by
  let P := euler (primitive C N) (succ N)
  let Q := appendZero C
  let J := succ (succ N)
  have leP : Γ ⊢[PRAAx] length P ≐ J := euler_length _ _
  have leQ : Γ ⊢[PRAAx] length Q ≐ J := (append_length C).eqTrans (congrSucc hC)
  have entries : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift J) ⟶ entry (Syn.shift P) (var 0) ≐ entry (Syn.shift Q) (var 0)) := by
    refine .allI (.impI ?_)
    let s (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (succ (succ (s N))) :: Γ.map Fm.shift
    have len : Δ ⊢[PRAAx] length (s C) ≐ succ (s N) := by simpa [Δ,s,Fm.shift,Syn.shift] using hC.shift.wk
    have can : Δ ⊢[PRAAx] canonicalCoefficients (s C) :=
      by simpa only [Δ,s,Fm.shift,Syn.shift,subst_canonicalCoefficients] using hc.shift.wk
    simpa [P,Q,J,s,i,Δ,Syn.shift] using euler_entry (s C) (s N) i len can (Prf.hyp0 : Δ ⊢[PRAAx] lt i (succ (succ (s N))))
  exact (congrAp3 hornerF leP (.eqRefl P) (.eqRefl z)).eqTrans
    ((horner_congr_entries P Q z J J entries (le_refl _)).eqTrans (congrAp3 hornerF leQ.eqSymm (.eqRefl Q) (.eqRefl z)))

/-- On the positive real-part rectangle, the actual finite slope of the
constructed primitive is exactly the input polynomial evaluation. -/
theorem derivative (C N z A B : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] lower z A B) :
    Γ ⊢[PRAAx] slope (primitive C N) z (succ N) ≐ evaluate C z := by
  let P := primitive C N
  let v := slope P z (succ N)
  let u := evaluate C z
  let r := reciprocal z
  have zR := reciprocal_identity_of_lower z A B ha hb hz
  have d : Γ ⊢[PRAAx] qmul z v ≐ qmul z u :=
    (euler_slope P (succ N) z).eqSymm.eqTrans
      ((euler_value C N z hC hc).eqTrans ((append_evaluation C z).eqTrans (qmul_commutative u z)))
  have recover (a : PTm n) (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical a) :
      Γ ⊢[PRAAx] qmul r (qmul z a) ≐ a :=
    (qmul_associative r z a).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative r z).eqTrans zR) (.eqRefl _)).eqTrans
        ((qmul_commutative qone a).eqTrans (qmul_one_right a hc)))
  exact (recover v (horner_canonical _ _ _)).eqSymm.eqTrans ((qmul_congr (.eqRefl _) d).eqTrans
    (recover u (horner_canonical _ _ _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPolynomialPrimitive
