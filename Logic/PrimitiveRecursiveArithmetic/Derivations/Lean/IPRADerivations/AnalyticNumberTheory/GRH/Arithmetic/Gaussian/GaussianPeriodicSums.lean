import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums

/-!
# Periodic Gaussian-rational prefixes and windows

The Gaussian fold over the actual remainder-indexed body reduces to a
partial period whenever the period sum vanishes. A bound on a single
period therefore controls every prefix and every shifted window.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianPeriodicSums

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalBlockSums (blockBody blockTotal block_body_at sum_blocks)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr termsEqual)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qzero_add qadd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def periodicBody (f : PTm 2) : PTm 2 :=
  inst2 f (rem (var 0) (fstT (var 1))) (sndT (var 1))

def periodicPrefix (f : PTm 2) (N q x : PTm n) : PTm n :=
  sum (periodicBody f) N (pairT q x)

def periodicWindow (f : PTm 2) (A N q x : PTm n) : PTm n :=
  sum (offB (periodicBody f)) N (pairT A (pairT q x))

ipra_subst periodicPrefix
ipra_subst periodicWindow

theorem periodic_body_at (f : PTm 2) (q i x : PTm n) : Γ ⊢[PRAAx]
    inst2 (periodicBody f) i (pairT q x) ≐ inst2 f (rem i q) x := by
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT q x] (periodicBody f) ≐ inst2 f (rem i q) x
  simp only [periodicBody, subst_inst2, rem, subst_ap2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (congrAp2 remF (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)

theorem periodic_window_body_at (f : PTm 2) (A q i x : PTm n) : Γ ⊢[PRAAx]
    inst2 (offB (periodicBody f)) i (pairT A (pairT q x)) ≐ inst2 f (rem (A+i) q) x :=
  (GaussianRationalFiniteProduct.offset_at _ A i (pairT q x)).eqTrans
    (periodic_body_at f q (A+i) x)

/-- A window starting at a whole-period boundary reads the original
table entry for entry as long as its length is at most one period. -/
theorem aligned_partial_period (f : PTm 2) (K N q x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le N q) : Γ ⊢[PRAAx]
    periodicWindow f (q*K) N q x ≐ sum f N x := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hqs : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have hNs : Δ ⊢[PRAAx] le (Syn.shift N) (Syn.shift q) := by
    simpa only [Fm.shift, Syn.shift, subst_le] using hN.shift.wk
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift q) := lt_of_lt_of_le Prf.hyp0 hNs
  have he := Multiplicative.rem_eq' (Common.pos_of_one_le hqs)
    (.eqRefl (Syn.shift q*Syn.shift K+var 0)) hi
  simpa only [Δ, Syn.shift, subst_pairT, PTm.subst_mul] using
    (periodic_window_body_at f (Syn.shift q*Syn.shift K) (Syn.shift q) (var 0)
      (Syn.shift x)).eqTrans (congrInst2 f he (.eqRefl _))

theorem periodic_split (f : PTm 2) (A N q x : PTm n) : Γ ⊢[PRAAx]
    periodicPrefix f (A+N) q x ≐ GaussianRationalHorner.qadd
      (periodicPrefix f A q x) (periodicWindow f A N q x) :=
  GaussianRationalMatrixFiniteSums.sum_split _ _ _ _

/-- The complete aligned blocks of a zero-mean table sum to zero. -/
theorem whole_periods_zero (f : PTm 2) (K q x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hzero : Γ ⊢[PRAAx] sum f q x ≐ qzero) : Γ ⊢[PRAAx]
    periodicPrefix f (q*K) q x ≐ qzero := by
  refine (sum_blocks (periodicBody f) q K (pairT q x)).eqTrans ?_
  apply GaussianRationalMatrixFiniteSums.sum_zero_of_terms
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
  have hqs : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have hzs : Δ ⊢[PRAAx] sum f (Syn.shift q) (Syn.shift x) ≐ qzero := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_eq, GaussianRationalFiniteSum.subst_sum,
      GaussianRationalHorner.subst_qzero] using hzero.shift.wk
  simpa only [Δ, Syn.shift, subst_pairT] using
    (block_body_at (periodicBody f) (Syn.shift q) (var 0) (pairT (Syn.shift q) (Syn.shift x))).eqTrans
      ((aligned_partial_period f (var 0) (Syn.shift q) (Syn.shift q) (Syn.shift x) hqs
        (le_refl _)).eqTrans hzs)

/-- Divide the prefix length by the actual modulus and discard the whole
blocks. The remaining fold reads the original table without reindexing. -/
theorem prefix_remainder (f : PTm 2) (N q x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hzero : Γ ⊢[PRAAx] sum f q x ≐ qzero) : Γ ⊢[PRAAx]
    periodicPrefix f N q x ≐ sum f (rem N q) x := by
  have hdiv := div_mod_at (x := N) (Common.pos_of_one_le hq)
  exact (sum_index_congr (periodicBody f) hdiv.andE₁ (.eqRefl _)).eqTrans
    ((periodic_split f (q*quo N q) (rem N q) q x).eqTrans
      ((qadd_congr (whole_periods_zero f (quo N q) q x hq hzero)
        (aligned_partial_period f (quo N q) (rem N q) q x hq (le_of_lt hdiv.andE₂))).eqTrans
        (qzero_add _ (sum_canonical f (rem N q) x))))

/-- Every live entry of the original table has radius at most R/D. -/
def rowRadius (f : PTm 2) (q x R D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift q) ⟶ bounded (inst2 f (var 0) (Syn.shift x)) (Syn.shift R) (Syn.shift D))

ipra_subst rowRadius [Syn.subst_shift, Syn.shift_subst]

theorem row_radius_at (f : PTm 2) (q x R D i : PTm n)
    (h : Γ ⊢[PRAAx] rowRadius f q x R D) (hi : Γ ⊢[PRAAx] lt i q) : Γ ⊢[PRAAx]
    bounded (inst2 f i x) R D := by
  have h' := h.allE i
  simp only [rowRadius, Fm.subst_imp, subst_lt, GaussianRationalMetric.subst_bounded, subst_inst2,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h'
  exact .impE h' hi

theorem partial_period_bound (f : PTm 2) (N q x R D : PTm n) (hN : Γ ⊢[PRAAx] le N q)
    (hD : Γ ⊢[PRAAx] le one D) (hrows : Γ ⊢[PRAAx] rowRadius f q x R D) : Γ ⊢[PRAAx]
    bounded (sum f N x) (N*R) D := by
  have hd : Γ ⊢[PRAAx] GaussianRationalRiemannRefinement.termsDistance f (qzero : PTm 2) N x x R D := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hNs : Δ ⊢[PRAAx] le (Syn.shift N) (Syn.shift q) := by
      simpa only [Fm.shift, Syn.shift, subst_le] using hN.shift.wk
    have hDs : Δ ⊢[PRAAx] le one (Syn.shift D) := (Order.shift_one_le hD).wk
    have hrs : Δ ⊢[PRAAx] rowRadius f (Syn.shift q) (Syn.shift x) (Syn.shift R) (Syn.shift D) := by
      simpa only [Fm.shift, Syn.shift, subst_rowRadius] using hrows.shift.wk
    have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift q) := lt_of_lt_of_le Prf.hyp0 hNs
    simpa only [Δ, Syn.shift, inst2, GaussianRationalHorner.subst_qzero] using
      (GaussianReconstructionRoots.distance_zero_iff _ _ _ hDs).iffMpr
        (row_radius_at f _ _ _ _ _ hrs hi)
  have hs := GaussianRationalRiemannRefinement.sum_distance f _ N x x R D hD hd
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ hD).iffMp
    (GaussianRationalDistanceOrder.distance_congr (.eqRefl _)
      (GaussianRationalFubini.zero_body_sum N x) (.eqRefl _) (.eqRefl _) hs)

theorem prefix_bound (f : PTm 2) (N q x R D : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hD : Γ ⊢[PRAAx] le one D) (hzero : Γ ⊢[PRAAx] sum f q x ≐ qzero)
    (hrows : Γ ⊢[PRAAx] rowRadius f q x R D) : Γ ⊢[PRAAx]
    bounded (periodicPrefix f N q x) (q*R) D := by
  have hr := le_of_lt (Multiplicative.rem_lt' (Common.pos_of_one_le hq) N)
  exact bound_congr (prefix_remainder f N q x hq hzero).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianCoefficientNameBounds.bounded_radius_mono_same hD
      (Common.mul_le_mul hr (le_refl R)) (partial_period_bound f (rem N q) q x R D hr hD hrows))

theorem window_eq_prefix_difference (f : PTm 2) (A N q x : PTm n) : Γ ⊢[PRAAx]
    qsub (periodicPrefix f (A+N) q x) (periodicPrefix f A q x) ≐ periodicWindow f A N q x :=
  (qsub_congr (periodic_split f A N q x) (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical _ _ _))

/-- A window between two whole-period boundaries has exact zero sum. -/
theorem aligned_window_zero (f : PTm 2) (K L q x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hzero : Γ ⊢[PRAAx] sum f q x ≐ qzero) : Γ ⊢[PRAAx]
    periodicWindow f (q*K) (q*L) q x ≐ qzero := by
  have h := (sum_index_congr (periodicBody f) (by ipra_ring : Γ ⊢[PRAAx] q*K+q*L ≐ q*(K+L))
    (.eqRefl (pairT q x))).eqTrans (whole_periods_zero f (K+L) q x hq hzero)
  exact (window_eq_prefix_difference f (q*K) (q*L) q x).eqSymm.eqTrans
    ((qsub_congr h (whole_periods_zero f K q x hq hzero)).eqTrans
      (GaussianRationalReconstruction.qsub_zero_right qzero GaussianRationalSyntheticDivision.qzero_canonical))

/-- Any window with length divisible by the period has exact zero sum,
including when the start is in the interior of a period. -/
theorem whole_window_zero (f : PTm 2) (A L q x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hzero : Γ ⊢[PRAAx] sum f q x ≐ qzero) : Γ ⊢[PRAAx]
    periodicWindow f A (q*L) q x ≐ qzero := by
  have hr := (Division.div_mod_add_mul (x := A) (k := L) (Common.pos_of_one_le hq)).andE₂
  have equalPrefixes := (prefix_remainder f (A+q*L) q x hq hzero).eqTrans
    ((sum_index_congr f hr (.eqRefl x)).eqTrans (prefix_remainder f A q x hq hzero).eqSymm)
  exact (window_eq_prefix_difference f A (q*L) q x).eqSymm.eqTrans
    ((qsub_congr equalPrefixes (.eqRefl _)).eqTrans (GaussianCoefficientNormOrder.qsub_self _))

/-- An arbitrary shifted window is the difference of two bounded prefixes. -/
theorem window_bound (f : PTm 2) (A N q x R D : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hD : Γ ⊢[PRAAx] le one D) (hzero : Γ ⊢[PRAAx] sum f q x ≐ qzero)
    (hrows : Γ ⊢[PRAAx] rowRadius f q x R D) : Γ ⊢[PRAAx]
    bounded (periodicWindow f A N q x) (two*(q*R)) D :=
  bound_congr (window_eq_prefix_difference f A N q x) (by ipra_ring) (.eqRefl _)
    (GaussianMonicResidualRadius.bounded_difference_same_den _ _ _ _ D hD
      (prefix_bound f (A+N) q x R D hq hD hzero hrows)
      (prefix_bound f A q x R D hq hD hzero hrows))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianPeriodicSums
