import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctanQuadratureTranspose
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-!
# Finite comparison of the Machin and Cayley arctangent samples

On the reciprocal mesh with denominator `b*N`, the sum of the original
Cayley increments differs from (2I) times the Machin truncation by at most
`(2*N)/((b*N)*(b*b)^P) + (2*P)/N`. The two errors are the original
geometric row remainder and the signed monomial integration error.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanFiniteComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianArctangentCayleyStep (increment incrementCode)
open GaussianArctangentCayleyValues (denominator)
open GaussianRationalHorner (ofGaussian_represents positive_product qmul)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (rowFirst columnFirst rowSumBody columnSumBody)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open CharacterArctanQuadratureAtoms (doubleImaginary subst_doubleImaginary)
open CharacterArctanQuadratureBridge (reciprocal_grid_error)
open CharacterArctanQuadratureTranspose (arrayBody row_eq column_eq transpose)
open CharacterArctanMonomialIntegral (monomialGridTerm monomial_error)
open CharacterPiObservation (arctanBody arctanTerm arctanSample arctan_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst increment [incrementCode, denominator]

def incrementBody : PTm 2 := increment (var 1) (var 0)

@[simp] theorem increment_at (M i : PTm n) : inst2 incrementBody i M = increment M i := by
  simp only [incrementBody, inst2, subst_increment, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

def gridSum (b N : PTm n) : PTm n := sum incrementBody N (b*N)

def rowDenominator (b N P : PTm n) : PTm n := (b*N)*pw (b*b) P
ipra_subst rowDenominator [pw]

theorem row_denominator_positive (b N P : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (rowDenominator b N P) :=
  positive_product _ _ (positive_product b N hb hN)
    (GaussianFactorBudget.power_positive _ P (positive_product b b hb hb))

theorem row_sum_error (b N P : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (gridSum b N) (rowFirst arrayBody N P (b*N))
      (N*two) (rowDenominator b N P) := by
  refine sum_distance incrementBody (rowSumBody arrayBody) N (b*N) (pairT P (b*N))
    two (rowDenominator b N P) (row_denominator_positive b N P hb hN) ?_
  refine .allI (.impI ?_)
  let bs := Syn.shift b
  let ns := Syn.shift N
  let ps := Syn.shift P
  let Δ := lt (var 0) ns :: Γ.map Fm.shift
  have hb' : Γ.map Fm.shift ⊢[PRAAx] le one bs := by simpa [Fm.shift, Syn.shift, bs] using hb.shift
  have hN' : Γ.map Fm.shift ⊢[PRAAx] le one ns := by simpa [Fm.shift, Syn.shift, ns] using hN.shift
  have hi : Δ ⊢[PRAAx] le (var 0) ns := le_of_lt Prf.hyp0
  have hr := reciprocal_grid_error (Γ := Δ) bs ns (var 0) ps hb'.wk hN'.wk hi
  have he := (GaussianRationalFubini.row_sum_at (Γ := Δ) arrayBody (var 0) ps (bs*ns)).eqTrans
    (row_eq (bs*ns) (var 0) ps)
  simpa only [Syn.shift, subst_pairT, PTm.subst_mul, subst_rowDenominator, pw, subst_ap2, two,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, rowDenominator,
    increment_at, bs, ns, ps, Δ] using distance_congr (.eqRefl _) he.eqSymm (.eqRefl _) (.eqRefl _) hr

private theorem double_bound : Γ ⊢[PRAAx] bounded (doubleImaginary : PTm n) two one := by
  have hs : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (incrementCode one : PTm n) ≐ two*two := by
    apply deriveNat
    simp only [ComplexLogarithmRemainder.normSq_eval, incrementCode, ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]
    ipra_simps
    ring
  exact bounded_of_same_denominator (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (le_congr hs.eqSymm (.eqRefl _) (le_refl _))

private theorem scaled_monomial_error (b N j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (qmul doubleImaginary (arctanTerm b j))
      (qmul doubleImaginary (monomialGridTerm b N j)) two N := by
  let B := pw b (succ (two*j))
  have hB := GaussianFactorBudget.power_positive b (succ (two*j)) hb
  have hNB := positive_product N B hN hB
  have hle : Γ ⊢[PRAAx] le N (N*B) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left N hB)
  have h := GaussianRationalRoundedPower.distance_mul_left_one hNB double_bound
    (monomial_error b N j hb hN)
  exact distance_radius_mono_den hN hle
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) h)

theorem column_sum_error (b N P : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (qmul doubleImaginary (arctanSample b P))
      (columnFirst arrayBody N P (b*N)) (P*two) N := by
  have h := sum_distance (multiplyBody arctanBody) (columnSumBody arrayBody)
    P (pairT doubleImaginary b) (pairT N (b*N)) two N hN ?_
  · exact distance_congr (sum_multiply arctanBody doubleImaginary P b) (.eqRefl _)
      (.eqRefl _) (.eqRefl _) h
  · refine .allI (.impI ?_)
    let bs := Syn.shift b
    let ns := Syn.shift N
    let ps := Syn.shift P
    let Δ := lt (var 0) ps :: Γ.map Fm.shift
    have hb' : Γ.map Fm.shift ⊢[PRAAx] le one bs := by simpa [Fm.shift, Syn.shift, bs] using hb.shift
    have hN' : Γ.map Fm.shift ⊢[PRAAx] le one ns := by simpa [Fm.shift, Syn.shift, ns] using hN.shift
    have hl := (multiply_body_at (Γ := Δ) arctanBody doubleImaginary (var 0) bs).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (arctan_body_at (var 0) bs))
    have hr := (GaussianRationalFubini.column_sum_at (Γ := Δ) arrayBody (var 0) ns (bs*ns)).eqTrans
      (column_eq bs ns (var 0) hb'.wk hN'.wk)
    simpa only [Syn.shift, subst_pairT, PTm.subst_mul, subst_doubleImaginary, two,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, bs, ns, ps, Δ] using
      distance_congr hl.eqSymm hr.eqSymm (.eqRefl _) (.eqRefl _)
        (scaled_monomial_error bs ns (var 0) hb'.wk hN'.wk)

/-- Uniform finite comparison at the original reciprocal arctangent grid. -/
theorem finite_comparison (b N P : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (gridSum b N) (qmul doubleImaginary (arctanSample b P))
      ((N*two)*N+(P*two)*rowDenominator b N P) (rowDenominator b N P*N) := by
  have hr := distance_congr (.eqRefl _) (transpose (b*N) N P) (.eqRefl _) (.eqRefl _)
    (row_sum_error b N P hb hN)
  have hc := distance_symmetric _ _ _ _ hN (column_sum_error b N P hb hN)
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _
    (row_denominator_positive b N P hb hN) hN hr hc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanFiniteComparison
