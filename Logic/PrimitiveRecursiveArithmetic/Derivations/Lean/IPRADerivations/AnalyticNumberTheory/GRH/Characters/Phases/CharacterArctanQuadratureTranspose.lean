import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctanQuadratureAtoms
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-!
# Exact transpose of the truncated arctangent quadrature

The rows of the array are the original truncated geometric observations.
Each column is (2I) times the signed normalized power sum that approximates
the corresponding term of the Machin series.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanQuadratureTranspose

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale zeroCode)
open GaussianRationalHorner (ofGaussian qmul canonical_unique qzero ofGaussian_canonical
  ofGaussian_represents qadd_canonical qadd_represents represents_congr zero_represents)
open GaussianRationalSyntheticDivision (qzero_canonical qadd_congr)
open GaussianRationalReciprocal (power)
open GaussianRootAlgebra (equal equal_of_values re_scale im_scale re_zero im_zero re_add im_add)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open CharacterPiObservation (arctanNumerator)
open CharacterArctanQuadratureAtoms
open CharacterArctanQuadratureBridge (gridWeight ratio approximateRow)
open CharacterArctanMonomialIntegral (monomialGridTerm)
open ArctanMonomialGrid (powerBody powerSum power_sum_succ)
open GaussianRationalFubini (row column rowFirst columnFirst)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def arrayBody : PTm 3 := qmul (gridWeight (var 2)) (power (ratio (var 2) (var 0)) (var 1))

private def monoBody : PTm 2 := monomialAtom (fstT (var 1)) (var 0) (sndT (var 1))
private def monoPrefix (M j N : PTm n) : PTm n := sum monoBody N (pairT M j)
private def monoValue (M j N : PTm n) : PTm n :=
  ofGaussian (scale (powerSum (two*j) N) (arctanNumerator j)) (pw M (succ (two*j)))

ipra_subst monoPrefix [GaussianRationalFiniteSum.subst_sum]
ipra_subst monoValue [ArctanMonomialGrid.subst_powerSum, subst_arctanNumerator, two]

@[simp] theorem array_at (M i j : PTm n) :
    inst3 arrayBody i j M = qmul (gridWeight M) (power (ratio M i) j) := by
  simp [arrayBody, inst3, CharacterArctanQuadratureBridge.subst_gridWeight,
    CharacterArctanQuadratureBridge.subst_ratio]

private theorem mono_body_at (M i j : PTm n) :
    Γ ⊢[PRAAx] inst2 monoBody i (pairT M j) ≐ monomialAtom M i j := by
  simp only [monoBody, inst2, subst_monomialAtom, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (monomialAtom (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair M j, .eqRefl i, snd_pair M j] using [subst_monomialAtom]

private def monoLaw (M j N : PTm n) : Fm PTm n := monoPrefix M j N ≐ monoValue M j N
ipra_subst monoLaw

private theorem mono_zero (M j : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] monoLaw M j zero := by
  let d := pw M (succ (two*j))
  have hd := GaussianFactorBudget.power_positive M (succ (two*j)) hM
  have hz : Γ ⊢[PRAAx] powerSum (two*j) zero ≐ zero := sum_zero powerBody (two*j)
  have hs : Γ ⊢[PRAAx] equal zeroCode (scale (powerSum (two*j) zero) (arctanNumerator j)) := by
    have he := natEq hz
    apply equal_of_values <;> simp only [re_zero, im_zero, re_scale, im_scale, he] <;> ipra_simps <;> ring
  exact (GaussianRationalFiniteSum.sum_zero monoBody (pairT M j)).eqTrans
    (canonical_unique qzero (monoValue M j zero) _ d qzero_canonical
      (ofGaussian_canonical _ _ hd) hd (represents_congr (.eqRefl _) hs (.eqRefl _) (zero_represents d))
      (ofGaussian_represents _ _ hd))

private theorem mono_step (M j N : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (ih : Γ ⊢[PRAAx] monoLaw M j N) : Γ ⊢[PRAAx] monoLaw M j (succ N) := by
  let k := two*j
  let s := arctanNumerator j
  let d := pw M (succ k)
  let a := scale (powerSum k N) s
  let b := scale (pw N k) s
  let c := scale (powerSum k (succ N)) s
  have hd := GaussianFactorBudget.power_positive M (succ k) hM
  have he : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.add a b) c := by
    have h := natEq (power_sum_succ (Γ := Γ) k N)
    apply equal_of_values <;> simp only [a, b, c, re_add, im_add, re_scale, im_scale, h] <;>
      ipra_simps <;> ring
  have rep := qadd_represents (monoValue M j N) (monomialAtom M N j) a b d hd
    (ofGaussian_represents _ _ hd) (ofGaussian_represents _ _ hd)
  have hsum :=
    (GaussianRationalFiniteSum.sum_succ (Γ := Γ) monoBody N (pairT M j)).eqTrans
      (qadd_congr ih (mono_body_at M N j))
  exact hsum.eqTrans (canonical_unique _ (monoValue M j (succ N)) c d (qadd_canonical _ _)
    (ofGaussian_canonical _ _ hd) hd (represents_congr (.eqRefl _) he (.eqRefl _) rep)
    (ofGaussian_represents _ _ hd))

private theorem mono_fold (M j N : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] monoLaw M j N := by
  have hM' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift M) := by
    simpa [Fm.shift, Syn.shift] using hM.shift
  have all : Γ ⊢[PRAAx] .all (monoLaw (Syn.shift M) (Syn.shift j) (var 0)) := by
    ipra_qfind [subst_monoLaw]
    · exact mono_zero M j hM
    · exact mono_step (Syn.shift M) (Syn.shift j) (var 0) hM'.wk Prf.hyp0
  ipra_simpa_inst [subst_monoLaw] using all.allE N

/-- The row is the finite geometric approximation of one actual quadrature increment. -/
theorem row_eq (M i P : PTm n) :
    Γ ⊢[PRAAx] row arrayBody i P M ≐ approximateRow M i P := by
  let y := ratio M i
  let w := gridWeight M
  let f := GaussianRationalFiniteGeometric.body
  refine (GaussianRationalFiniteSum.sum_congr_bounded (GaussianRationalFubini.rowBody arrayBody)
    (multiplyBody f) P (pairT i M) (pairT w y) ?_).eqTrans (sum_multiply f w P y)
  refine .allI (.impI ?_)
  let ms := Syn.shift M
  let is := Syn.shift i
  let ps := Syn.shift P
  let Δ := lt (var 0) ps :: Γ.map Fm.shift
  have hl := GaussianRationalFubini.row_entry (Γ := Δ) arrayBody is (var 0) ms
  have hr := multiply_body_at (Γ := Δ) f (gridWeight ms) (var 0) (ratio ms is)
  rw [array_at] at hl
  rw [GaussianRationalFiniteGeometric.body_at] at hr
  simpa only [Syn.shift, subst_pairT, CharacterArctanQuadratureBridge.subst_gridWeight,
    CharacterArctanQuadratureBridge.subst_ratio, ms, is, ps, Δ, y, w] using hl.eqTrans hr.eqSymm

/-- A column at the reciprocal mesh is exactly the normalized signed monomial sum. -/
theorem column_eq (b N j : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] column arrayBody j N (b*N) ≐ qmul doubleImaginary (monomialGridTerm b N j) := by
  let M := b*N
  have hM := GaussianRationalHorner.positive_product b N hb hN
  refine (GaussianRationalFiniteSum.sum_congr_bounded (GaussianRationalFubini.columnBody arrayBody) (multiplyBody monoBody)
    N (pairT j M) (pairT doubleImaginary (pairT M j)) ?_).eqTrans ?_
  · refine .allI (.impI ?_)
    let ms := Syn.shift M
    let js := Syn.shift j
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hM' : Γ.map Fm.shift ⊢[PRAAx] le one ms := by
      simpa [Fm.shift,Syn.shift,ms,M] using hM.shift
    have hl := GaussianRationalFubini.column_entry (Γ := Δ) arrayBody (var 0) js ms
    rw [array_at] at hl
    have hr := multiply_body_at (Γ := Δ) monoBody doubleImaginary (var 0) (pairT ms js)
    have ha := exact_atom (Γ := Δ) ms (var 0) js hM'.wk
    have he := GaussianRationalSyntheticDivision.qmul_congr (Prf.eqRefl doubleImaginary)
      (mono_body_at (Γ := Δ) ms (var 0) js).eqSymm
    simpa only [Syn.shift, subst_pairT, subst_doubleImaginary, ms, js, Δ] using
      hl.eqTrans (ha.eqTrans (he.eqTrans hr.eqSymm))
  · exact (sum_multiply monoBody doubleImaginary N (pairT M j)).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (mono_fold M j N hM))

theorem transpose (M N P : PTm n) :
    Γ ⊢[PRAAx] rowFirst arrayBody N P M ≐ columnFirst arrayBody N P M :=
  GaussianRationalFubini.fubini arrayBody N P M

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanQuadratureTranspose
