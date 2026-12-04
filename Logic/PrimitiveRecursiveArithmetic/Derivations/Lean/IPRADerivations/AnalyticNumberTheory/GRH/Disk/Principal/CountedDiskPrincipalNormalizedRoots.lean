import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitChart
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeFactorization
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Affine factorization of the literal principal split after its roots
are expressed in the original counted chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalNormalizedRoots

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskBlaschkeFactorization (linearProduct linearBody linear_at subst_linearProduct)
open CountedDiskPrincipalSplitChart (reference reference_product splitDegree)
open CountedDiskRetainedTaylorChart (circleRadius chartPoint)
open GaussianNameArithmetic (sum_difference_cancel_left)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalHorner (qadd qmul evaluate canonical qmul_canonical canonical_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (power subst_power power_zero power_succ)
open GaussianRationalReconstruction (factors factors_zero factors_succ subst_factors)
open GaussianRationalSyntheticDivision
  (qone qone_canonical canonicalCoefficients subst_canonicalCoefficients qmul_congr qsub_congr)
open GaussianRationalTravelScaling (inverse inverse_radius)
open GaussianReciprocalHorner (qadd_commutative qmul_one_right qmul_associative)
open PrincipalTaylorSplit (source status roots leading)
open QuadraticTaylorSplit (horizon splitStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normalized (r c : PTm n) : PTm n := qmul (inverse (num 15) (num 8)) (qsub r c)
def rootBody : PTm 2 := normalized
  (entry (fstT (var 1)) (monus (fstT (sndT (var 1))) (succ (var 0)))) (sndT (sndT (var 1)))

/-- Keep the literal reverse order in which the reconstruction consumes its roots. -/
def normalizedRoots (R N c : PTm n) : PTm n := sequence rootBody N (pairT R (pairT N c))

def chartLeading (q J t : PTm n) : PTm n :=
  qmul (leading q J t) (power circleRadius (splitDegree q J t))

def packet (q J t c : PTm n) : PTm n :=
  normalizedRoots (roots q J t) (splitDegree q J t) c

@[simp] theorem subst_circleRadius {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (circleRadius : PTm n) = circleRadius := by
  simp [circleRadius, GaussianRationalTravelScaling.radius, GaussianDominantPairAlgebra.radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator]

@[simp] theorem subst_normalized {m : ℕ} (σ : Fin n → PTm m) (r c : PTm n) :
    Syn.subst σ (normalized r c) = normalized (Syn.subst σ r) (Syn.subst σ c) := by
  simp [normalized, inverse, GaussianDominantPairAlgebra.radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator]

ipra_subst normalizedRoots

private theorem root_body_at (R N c i : PTm n) : Γ ⊢[PRAAx]
    inst2 rootBody i (pairT R (pairT N c)) ≐ normalized (entry R (monus N (succ i))) c := by
  simp only [rootBody, inst2, subst_normalized, subst_entry, subst_fstT, subst_sndT, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have eq := LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (Γ := Γ) (fst_pair R (pairT N c))
    (congrMonus (snd_pair R (pairT N c)).fstE (.eqRefl (succ i)))
  ipra_congr (normalized (var 0) (var 1) : PTm 2)
    with [eq, (snd_pair R (pairT N c)).sndE] using [subst_normalized]

theorem normalized_length (R N c : PTm n) : Γ ⊢[PRAAx] length (normalizedRoots R N c) ≐ N :=
  sequence_length _ _ _

theorem normalized_entry (R N c i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (normalizedRoots R N c) i ≐ normalized (entry R (monus N (succ i))) c :=
  (sequence_decode rootBody (x := pairT R (pairT N c)) hi).eqTrans (root_body_at R N c i)

theorem normalized_canonical (R N c : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (normalizedRoots R N c) := by
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let U := normalizedRoots (Syn.shift R) (Syn.shift N) (Syn.shift c)
  let Δ := lt i (length U) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (length U) := Prf.hyp0
  have hn := lt_congr (.eqRefl _) (normalized_length _ _ _) hi
  have eq := normalized_entry (Syn.shift R) (Syn.shift N) (Syn.shift c) i hn
  simpa [Δ, U, i, Syn.shift] using canonical_congr eq (qmul_canonical _ _)

theorem affine_factor (r c z : PTm n) (hr : Γ ⊢[PRAAx] canonical r) :
    Γ ⊢[PRAAx] qsub (chartPoint c z) r ≐ qmul circleRadius (qsub z (normalized r c)) := by
  have inv : Γ ⊢[PRAAx] qmul circleRadius (inverse (num 15) (num 8)) ≐ qone :=
    (qmul_commutative _ _).eqTrans
      (inverse_radius _ _ (Common.one_le_succ (num 14)) (Common.one_le_succ (num 7)))
  have scale := GaussianRationalInvertibleNorm.qmul_roundtrip circleRadius (inverse (num 15) (num 8))
    (qsub r c) inv (qsub_canonical r c)
  have diff := GaussianRationalRoundedPower.multiplication_difference (Γ := Γ) circleRadius z (normalized r c)
  exact (qsub_congr (.eqRefl _) (GaussianRationalLinearProduct.add_sub_right c r hr).eqSymm).eqTrans
    ((sum_difference_cancel_left c (qmul circleRadius z) (qsub r c)).eqTrans
      ((qsub_congr (.eqRefl _) scale.eqSymm).eqTrans diff))

private theorem original_root_canonical (R N i : PTm n)
    (hR : Γ ⊢[PRAAx] canonicalCoefficients R) (hN : Γ ⊢[PRAAx] length R ≐ N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] canonical (entry R (monus N (succ i))) := by
  let j := monus N (succ i)
  have read := hR.allE j
  have h : Γ ⊢[PRAAx] lt j (length R) ⟶ canonical (entry R j) := by
    simpa only [Fm.subst_imp, subst_lt, subst_length, Syn.inst_zero, Syn.subst_inst_shift,
      subst_entry, GaussianRationalHorner.subst_canonical, Syn.subst_var] using read
  exact h.impE (lt_congr (.eqRefl _) hN.eqSymm (Common.monus_succ_lt N i hi))

private theorem factor_step (R N c z i : PTm n)
    (hr : Γ ⊢[PRAAx] canonicalCoefficients R) (hn : Γ ⊢[PRAAx] length R ≐ N) (hi : Γ ⊢[PRAAx] lt i N)
    (ih : Γ ⊢[PRAAx] factors R N (chartPoint c z) i ≐
      qmul (power circleRadius i) (linearProduct (normalizedRoots R N c) i z)) :
    Γ ⊢[PRAAx] factors R N (chartPoint c z) (succ i) ≐
      qmul (power circleRadius (succ i)) (linearProduct (normalizedRoots R N c) (succ i) z) := by
  let U := normalizedRoots R N c
  let row := inst2 linearBody i (pairT U z)
  let P := linearProduct U i z
  have eRow : Γ ⊢[PRAAx] row ≐ qsub z (normalized (entry R (monus N (succ i))) c) :=
    (linear_at U z i).eqTrans (qsub_congr (.eqRefl _) (normalized_entry R N c i hi))
  have fac := (affine_factor (entry R (monus N (succ i))) c z (original_root_canonical _ _ _ hr hn hi)).eqTrans
    (qmul_congr (.eqRefl _) eRow.eqSymm)
  have fstep : Γ ⊢[PRAAx] linearProduct U (succ i) z ≐ qmul P row := product_succ _ _ _
  exact (factors_succ R N (chartPoint c z) i).eqTrans
    ((qmul_congr fac ih).eqTrans
      ((qmul_shuffle circleRadius row (power circleRadius i) P).eqTrans
        (qmul_congr ((qmul_commutative _ _).eqTrans (power_succ _ _).eqSymm)
          ((qmul_commutative _ _).eqTrans fstep.eqSymm))))

@[simp] theorem subst_chartPoint {m : ℕ} (σ : Fin n → PTm m) (c z : PTm n) :
    Syn.subst σ (chartPoint c z) = chartPoint (Syn.subst σ c) (Syn.subst σ z) := by
  simp [chartPoint]

theorem normalized_product (R N c z : PTm n)
    (hr : Γ ⊢[PRAAx] canonicalCoefficients R) (hn : Γ ⊢[PRAAx] length R ≐ N) :
    Γ ⊢[PRAAx] GaussianRationalReconstruction.product R N (chartPoint c z) ≐
      qmul (power circleRadius N) (linearProduct (normalizedRoots R N c) N z) := by
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let law := factors (sh R) (sh N) (chartPoint (sh c) (sh z)) i ≐
      qmul (power circleRadius i) (linearProduct (normalizedRoots (sh R) (sh N) (sh c)) i (sh z))
  suffices result : Γ ⊢[PRAAx] law.subst (Syn.inst N) by
    simpa [law, i, sh, GaussianRationalReconstruction.product] using result
  refine qfIndUpTo N trivial ?_ ?_
  · have e := (factors_zero (Γ := Γ) R N (chartPoint c z)).eqTrans
      ((qmul_congr (power_zero circleRadius) (product_zero linearBody (pairT (normalizedRoots R N c) z))).eqTrans
        (qmul_one_right qone qone_canonical)).eqSymm
    simpa [law, i, sh, linearProduct] using e
  · simp [law, i, sh]
    refine .impI ?_
    let Δ := lt i (sh N) :: law :: Γ.map Fm.shift
    have hr' : Δ ⊢[PRAAx] canonicalCoefficients (sh R) := by
      simpa only [sh, Fm.shift, Syn.shift, subst_canonicalCoefficients] using hr.shift.wk.wk
    have hn' : Δ ⊢[PRAAx] length (sh R) ≐ sh N := by
      simpa only [sh, Fm.shift, Syn.shift, Fm.subst_eq, subst_length] using hn.shift.wk.wk
    exact factor_step _ _ _ _ _ hr' hn' Prf.hyp0 Prf.hyp1

/-- The complete normalized occurrence product equals the actual
returned polynomial on its original chart. -/
theorem reference_normalized_product (q J t c z : PTm n) (hs : Γ ⊢[PRAAx] status q J t ≐ one) :
    Γ ⊢[PRAAx] evaluate (reference q J t c) z ≐
      qmul (chartLeading q J t) (linearProduct (packet q J t c) (length (packet q J t c)) z) := by
  let S := source q J (succ t)
  let B := horizon q J (succ t)
  let T := splitStage q J t
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B T).eqSymm.eqTrans hs
  have hRoot := GaussianTaylorSplitCore.returned_roots_canonical S B T htag
  have hLen := GaussianTaylorSplitCore.root_count S B T htag
  have h := normalized_product (roots q J t) (splitDegree q J t) c z hRoot hLen
  have e : Γ ⊢[PRAAx] linearProduct (packet q J t c) (splitDegree q J t) z ≐
      linearProduct (packet q J t c) (length (packet q J t c)) z := by
    ipra_congr (linearProduct (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (packet q J t c), (normalized_length (roots q J t) (splitDegree q J t) c).eqSymm, .eqRefl z]
      using [packet, subst_linearProduct]
  exact (reference_product q J t c z hs).eqTrans ((qmul_congr (.eqRefl _) h).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) e)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalNormalizedRoots
