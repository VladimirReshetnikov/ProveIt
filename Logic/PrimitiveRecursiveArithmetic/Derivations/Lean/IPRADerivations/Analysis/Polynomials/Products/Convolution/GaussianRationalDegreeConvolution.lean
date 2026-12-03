import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNonzeroSummand
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalLowCoefficientConvolution

/-!
# Convolution by degrees over the full coefficient horizon

Read each factor by its ascending degree. A summand is zero if the
degree split does not fit both coefficient buffers.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open GaussianRationalHorner (qzero qmul subst_qzero subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalLinearProduct (padded_inside padded_outside)
open GaussianRationalPolynomialProduct (product product_lookup contribution contribution_inside contribution_outside)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient
  exponent_inside exponent_outside sourceBody reverseBody data reflected_at reflected_sum
  getP getQ getN getM getE get_p get_q get_n get_m get_e)
open GaussianRationalFiniteSum (sum)
open GaussianRationalNonzeroSummand (firstNonzero subst_firstNonzero first_nonzero_of_sum)
open GaussianRationalPermutationSum (mappedBody)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The summand for the ascending split of degree (e) at (i).
The finite sum itself bounds the left buffer index. -/
def degreeTerm (P Q N M e i : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg (monus (succ e) i)) qzero
    (qmul (entry P (monus N i)) (exponentCoefficient Q M (monus e i)))

ipra_subst degreeTerm [RationalArithmetic.subst_select, Signum.sg, PTm.subst_monus,
  ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_qzero, subst_qmul,
  subst_entry, subst_exponentCoefficient]

private def degreeBody : PTm 2 :=
  degreeTerm (getP (var 1)) (getQ (var 1)) (getN (var 1)) (getM (var 1)) (getE (var 1)) (var 0)

/-- The all-degree Cauchy sum, over the full left factor horizon. -/
def degreeConvolution (P Q N M e : PTm n) : PTm n :=
  sum degreeBody (succ N) (data P Q N M e)

ipra_subst degreeConvolution [GaussianRationalFiniteSum.subst_sum,
  GaussianRationalLowCoefficientConvolution.subst_data, ConciseIPRA.PTm.subst_succ]

private theorem degree_body_at (P Q N M e i : PTm n) :
    Γ ⊢[PRAAx] inst2 degreeBody i (data P Q N M e) ≐ degreeTerm P Q N M e i := by
  simp only [degreeBody, inst2, subst_degreeTerm, getP, getQ, getN, getM, getE,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (degreeTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [get_p P Q N M e, get_q P Q N M e, get_n P Q N M e, get_m P Q N M e,
      get_e P Q N M e, .eqRefl i] using [getP, getQ, getN, getM, getE]

private theorem term_inside (P Q N M e i : PTm n) (h : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] degreeTerm P Q N M e i ≐
      qmul (entry P (monus N i)) (exponentCoefficient Q M (monus e i)) :=
  RationalArithmetic.select_one _ _ _ (AnalyticNumberTheory.Totatives.sg_lt ((succ_monus_succ _ _).eqTrans h))

private theorem term_after (P Q N M e i : PTm n) (h : Γ ⊢[PRAAx] lt e i) :
    Γ ⊢[PRAAx] degreeTerm P Q N M e i ≐ qzero :=
  RationalArithmetic.select_zero _ _ _ (AnalyticNumberTheory.Totatives.sg_le h)

private theorem reflected_degree_term (P Q N M e i : PTm n) (he : Γ ⊢[PRAAx] le e (N+M))
    (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] contribution P Q M (monus (N+M) e) (monus N i) ≐ degreeTerm P Q N M e i := by
  let a := monus N i
  let s := monus (N+M) e
  let j := monus e i
  refine .orE (lt_or_le e i) ?_ ?_
  · let Δ := lt e i :: Γ
    let tail := monus i (succ e)
    have segment : Δ ⊢[PRAAx] s ≐ (M+succ tail)+a := by
      ipra_lc natEq (eq_add_of_le hi.wk)-natEq (eq_add_of_le he.wk)+
        natEq (eq_add_of_le (Prf.hyp0 : Δ ⊢[PRAAx] lt e i))
    have inside : Δ ⊢[PRAAx] le a s :=
      le_congr (.eqRefl _) ((add_comm a _).eqTrans segment.eqSymm) (le_add_right a _)
    have difference : Δ ⊢[PRAAx] monus s a ≐ M+succ tail :=
      (congrMonus segment (.eqRefl a)).eqTrans (add_monus _ _)
    have outside : Δ ⊢[PRAAx] lt M (monus s a) :=
      lt_congr (.eqRefl _) ((by ipra_ring : Δ ⊢[PRAAx] succ (M+tail) ≐ M+succ tail).eqTrans difference.eqSymm)
        (Order.lt_succ_of_le (le_add_right M tail))
    exact (contribution_inside _ _ _ _ _ inside).eqTrans
      ((qmul_congr (.eqRefl _) (padded_outside _ _ _ outside)).eqTrans
        ((qmul_zero_right _).eqTrans (term_after P Q N M e i Prf.hyp0).eqSymm))
  · let Δ := le i e :: Γ
    have split : Δ ⊢[PRAAx] le i e := Prf.hyp0
    refine .orE (lt_or_le M j) ?_ ?_
    · let Ξ := lt M j :: Δ
      let tail := monus j (succ M)
      have oldBound : Ξ ⊢[PRAAx] le i N := hi.wk.wk
      have wholeBound : Ξ ⊢[PRAAx] le e (N+M) := he.wk.wk
      have splitBound : Ξ ⊢[PRAAx] le i e := split.wk
      have segment : Ξ ⊢[PRAAx] a ≐ succ (s+tail) := by
        ipra_lc natEq (eq_add_of_le wholeBound)-natEq (eq_add_of_le oldBound)+
          natEq (eq_add_of_le splitBound)+natEq (eq_add_of_le (Prf.hyp0 : Ξ ⊢[PRAAx] lt M j))
      have outside := lt_congr (.eqRefl s) segment.eqSymm (Order.lt_succ_of_le (le_add_right s tail))
      exact (contribution_outside _ _ _ _ _ outside).eqTrans
        ((term_inside P Q N M e i split.wk).eqTrans
          ((qmul_congr (.eqRefl _) (exponent_outside _ _ _ Prf.hyp0)).eqTrans (qmul_zero_right _))).eqSymm
    · let Ξ := le j M :: Δ
      have hj : Ξ ⊢[PRAAx] le j M := Prf.hyp0
      have oldBound : Ξ ⊢[PRAAx] le i N := hi.wk.wk
      have wholeBound : Ξ ⊢[PRAAx] le e (N+M) := he.wk.wk
      have splitBound : Ξ ⊢[PRAAx] le i e := split.wk
      have segment : Ξ ⊢[PRAAx] s ≐ monus M j+a := by
        ipra_lc natEq (eq_add_of_le oldBound)-natEq (eq_add_of_le wholeBound)-
          natEq (eq_add_of_le splitBound)+natEq (eq_add_of_le hj)
      have inside : Ξ ⊢[PRAAx] le a s :=
        le_congr (.eqRefl _) ((add_comm a _).eqTrans segment.eqSymm) (le_add_right a _)
      have difference : Ξ ⊢[PRAAx] monus s a ≐ monus M j :=
        (congrMonus segment (.eqRefl a)).eqTrans (add_monus _ _)
      have bound : Ξ ⊢[PRAAx] lt (monus s a) (succ M) :=
        lt_congr difference.eqSymm (.eqRefl _) (Order.lt_succ_of_le (Common.monus_le_self M j))
      exact (contribution_inside _ _ _ _ _ inside).eqTrans
        ((qmul_congr (.eqRefl _) ((padded_inside _ _ _ bound).eqTrans
          ((entry_congr (.eqRefl Q) difference).eqTrans (exponent_inside _ _ _ hj).eqSymm))).eqTrans
            (term_inside P Q N M e i split.wk).eqSymm)

/-- At any degree within the product horizon, read the coefficient
using the actual convolution and guarded ascending degree splits. -/
theorem product_coefficient_at_degree (P Q N M e : PTm n) (he : Γ ⊢[PRAAx] le e (N+M)) :
    Γ ⊢[PRAAx] entry (product P Q N M) (monus (N+M) e) ≐ degreeConvolution P Q N M e := by
  refine (product_lookup P Q N M _ (Common.monus_le_self _ _)).eqTrans
    ((reflected_sum P Q N M e).eqSymm.eqTrans ?_)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let P' := Syn.shift P
  let Q' := Syn.shift Q
  let N' := Syn.shift N
  let M' := Syn.shift M
  let e' := Syn.shift e
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ N') :: Γ.map Fm.shift
  have bound : Δ ⊢[PRAAx] le e' (N'+M') := by
    simpa only [Δ, e', N', M', Syn.shift, PTm.subst_add] using (Order.shift_le he).wk
  have index : Δ ⊢[PRAAx] le i N' := Order.le_of_lt_succ Prf.hyp0
  simpa only [Δ, P', Q', N', M', e', i, Syn.shift, ConciseIPRA.PTm.subst_succ,
    GaussianRationalLowCoefficientConvolution.subst_data] using
      (reflected_at P' Q' N' M' e' i).eqTrans
        ((reflected_degree_term P' Q' N' M' e' i bound index).eqTrans (degree_body_at P' Q' N' M' e' i).eqSymm)

/-- This ascending reader is the same coefficient as the numerical
split sum for the whole degree horizon. -/
theorem product_exponent_at_degree (P Q N M e : PTm n) (he : Γ ⊢[PRAAx] le e (N+M)) :
    Γ ⊢[PRAAx] exponentCoefficient (product P Q N M) (N+M) e ≐ degreeConvolution P Q N M e :=
  (exponent_inside _ _ _ he).eqTrans (product_coefficient_at_degree P Q N M e he)

/-- The index computed by looking for a nonzero summand of the actual
Cauchy sum. For a nonzero coefficient this is a valid degree split. -/
def degreeSplit (P Q N M e : PTm n) : PTm n :=
  firstNonzero degreeBody (succ N) (data P Q N M e)

ipra_subst degreeSplit [subst_firstNonzero,
  GaussianRationalLowCoefficientConvolution.subst_data, ConciseIPRA.PTm.subst_succ]

/-- A split is within both factor horizons and both corresponding
coefficients are nonzero. -/
def splitSupported (P Q N M e i : PTm n) : Fm PTm n :=
  le i N ⋏ (le i e ⋏ (le (monus e i) M ⋏
    (neg (exponentCoefficient P N i ≐ qzero) ⋏ neg (exponentCoefficient Q M (monus e i) ≐ qzero))))

ipra_subst splitSupported [subst_le, subst_neg, subst_exponentCoefficient, PTm.subst_monus, subst_qzero]

/-- Any nonzero Cauchy sum supplies a supported split, by a bounded
search over the exact summands in the convolution. -/
theorem degree_split_supported (P Q N M e : PTm n) (h : Γ ⊢[PRAAx] neg (degreeConvolution P Q N M e ≐ qzero)) :
    Γ ⊢[PRAAx] splitSupported P Q N M e (degreeSplit P Q N M e) := by
  let i := degreeSplit P Q N M e
  let j := monus e i
  have found := first_nonzero_of_sum degreeBody (succ N) (data P Q N M e) h
  have within := Order.le_of_lt_succ found.andE₁
  have live : Γ ⊢[PRAAx] neg (degreeTerm P Q N M e i ≐ qzero) := by
    refine .impI (.impE found.andE₂.wk ?_)
    exact ((degree_body_at P Q N M e i).wk).eqTrans Prf.hyp0
  have bound : Γ ⊢[PRAAx] le i e :=
    .orE (lt_or_le e i) (.botE _ (.impE live.wk (term_after P Q N M e i Prf.hyp0))) Prf.hyp0
  have factor : Γ ⊢[PRAAx] degreeTerm P Q N M e i ≐
      qmul (exponentCoefficient P N i) (exponentCoefficient Q M j) :=
    (term_inside P Q N M e i bound).eqTrans
      (qmul_congr (exponent_inside P N i within).eqSymm (.eqRefl _))
  have rightBound : Γ ⊢[PRAAx] le j M := by
    refine .orE (lt_or_le M j) ?_ Prf.hyp0
    exact .botE _ (.impE live.wk (factor.wk.eqTrans
      ((qmul_congr (.eqRefl _) (exponent_outside Q M j Prf.hyp0)).eqTrans (qmul_zero_right _))))
  have leftLive : Γ ⊢[PRAAx] neg (exponentCoefficient P N i ≐ qzero) := by
    refine .impI (.impE live.wk (factor.wk.eqTrans ?_))
    exact (qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _)
  have rightLive : Γ ⊢[PRAAx] neg (exponentCoefficient Q M j ≐ qzero) := by
    refine .impI (.impE live.wk (factor.wk.eqTrans ?_))
    exact (qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _)
  exact .andI within (.andI bound (.andI rightBound (.andI leftLive rightLive)))

/-- A nonzero product coefficient has a supported degree split in the
two actual factor buffers. -/
theorem product_degree_support (P Q N M e : PTm n) (he : Γ ⊢[PRAAx] le e (N+M))
    (h : Γ ⊢[PRAAx] neg (exponentCoefficient (product P Q N M) (N+M) e ≐ qzero)) :
    Γ ⊢[PRAAx] splitSupported P Q N M e (degreeSplit P Q N M e) :=
  degree_split_supported _ _ _ _ _ (.impI (.impE h.wk ((product_exponent_at_degree _ _ _ _ _ he).wk.eqTrans Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution
