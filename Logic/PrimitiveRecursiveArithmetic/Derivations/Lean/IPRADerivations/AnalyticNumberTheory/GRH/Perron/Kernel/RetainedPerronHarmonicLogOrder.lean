import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicDyadic
import IPRADerivations.Analysis.Gamma.EulerProducts.Approximants.GaussianGammaFiniteApproximantName
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianSignedNameExponentialOrder

/-! Same-stage real order for the exact harmonic-log programs used by
the common Perron numerator. The stage is shared even when the source
factorial denominators differ. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronHarmonicLogOrder

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB inst2_h)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open Products (fact)
open GammaEulerMesh (factorial_quotient factorial_positive)
open GammaMeshRobinLogBridge (harmonicLog harmonicNumerator)
open GammaEulerConstantName (mesh mesh_positive)
open GaussianGammaFiniteApproximantName (logF log_sample_at)
open RationalIntegerNormalization (normalize_preserves_value)
open GaussianRationalHorner (canonical canonical_congr scalar_congr scalar_rescale)
open RationalArithmetic (represents recode recode_equal order_of_representations)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (embed axis axis_congr embed_axis embed_canonical)
open GaussianNamedPositiveExponentialOrder (sampleOrder)
open GaussianSignedNameExponentialOrder (realSamples)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every term up to the factorial's cutoff scales exactly. The
multiplying factor can be the denominator of a second harmonic log. -/
theorem factorial_harmonic_scale (N L K : PTm n) (hN : Γ ⊢[PRAAx] le N L) :
    Γ ⊢[PRAAx] S N (fact L*K) ≐ K*S N (fact L) := by
  refine sum_scale_bounded hB hB N K (fact L) (fact L*K) (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have leL : Δ ⊢[PRAAx] le (s N) (s L) := (Order.shift_le hN).wk
  have hq := factorial_quotient (Γ := Δ) (succ i) (s L) (Common.one_le_succ i)
    (le_trans (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s N)) leL)
  have hs : s (fact L) = fact (s L) := by simp [s,Syn.shift,fact]
  have hp : s (fact L*K) = fact (s L)*s K := by
    rw [show s (fact L*K) = s (fact L)*s K from PTm.subst_mul _ _ _,hs]
  have e : Δ ⊢[PRAAx] fact (s L)*s K ≐ succ i*(s K*quo (fact (s L)) (succ i)) :=
    (congrMul hq.eqSymm (.eqRefl _)).eqTrans (by ipra_ring)
  simp only [inst2_h]
  change Δ ⊢[PRAAx] quo (s (fact L*K)) (succ i) ≐ s K*quo (s (fact L)) (succ i)
  rw [hs,hp]
  exact Division.quo_eq_mul (.eqRefl (succ i)) e

/-- The original normalized log reads back over every multiple of its
own factorial denominator, without changing its represented value. -/
theorem harmonic_log_multiple (X Q K : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    let F := fact (Q*X)*K
    Γ ⊢[PRAAx] represents (harmonicLog X Q) (ZT.ofNat (harmonicLogNumerator Q X F)) F := by
  let D := fact (Q*X)
  let F := D*K
  have hQ : Γ ⊢[PRAAx] le Q (Q*X) :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hX)
  have e₀ := natEq (factorial_harmonic_scale Q (Q*X) K hQ)
  have e₁ := natEq (factorial_harmonic_scale (Γ := Γ) (Q*X) (Q*X) K (le_refl _))
  have diff := natEq (eq_add_of_le (S_mono F hQ))
  have rep : Γ ⊢[PRAAx] represents (harmonicLog X Q) (harmonicNumerator X Q) D :=
    normalize_preserves_value _ _ (factorial_positive _)
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) (scalar_rescale _ _ D K rep)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [harmonicNumerator,ZT.toZ]
  ipra_simps
  linear_combination diff-e₁+e₀

/-- At a common mesh, each original normalized harmonic logarithm is
ordered by its natural argument. -/
theorem harmonic_log_order (X Y Q : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hXY : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] rationalLE (harmonicLog X Q) (harmonicLog Y Q) := by
  let D := fact (Q*X)
  let E := fact (Q*Y)
  let F := D*E
  let a := harmonicLogNumerator Q X F
  let b := harmonicLogNumerator Q Y F
  have hF := GaussianRationalHorner.positive_product _ _ (factorial_positive (Γ := Γ) (Q*X)) (factorial_positive (Q*Y))
  have ra : Γ ⊢[PRAAx] represents (harmonicLog X Q) (ZT.ofNat a) F := harmonic_log_multiple X Q E hX
  have ed : Γ ⊢[PRAAx] E*D ≐ F := mul_comm E D
  have en : Γ ⊢[PRAAx] harmonicLogNumerator Q Y (E*D) ≐ b := by
    ipra_congr (harmonicLogNumerator (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl Q,.eqRefl Y,ed] using [b]
  have ez : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (harmonicLogNumerator Q Y (E*D))) (ZT.ofNat b) := by
    apply ZT.derive
    simpa only [ZT.toZ_ofNat] using natEq en
  have rb : Γ ⊢[PRAAx] represents (harmonicLog Y Q) (ZT.ofNat b) F :=
    scalar_congr (.eqRefl _) ez ed (harmonic_log_multiple Y Q D (le_trans hX hXY))
  refine order_of_representations _ _ (ZT.ofNat a) (ZT.ofNat b) F F ra rb hF hF ?_
  have mono : Γ ⊢[PRAAx] le a b := harmonic_log_numerator_mono hXY
  have scale := natEq (eq_add_of_le mono)
  apply zle_of_toZ (monus b a*F)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  linear_combination -(Groth.ι (IPRA.Q.mk Γ F))*scale

private theorem log_axis_at (p X : PTm n) :
    Γ ⊢[PRAAx] canonical (ap2 logF p X) ⋏ axis (ap2 logF p X) :=
  let e := (log_sample_at (Γ := Γ) p X).eqSymm
  .andI (canonical_congr e.eqSymm (embed_canonical _)) (axis_congr e (embed_axis _))

/-- The original sampler is on the rational real axis at every stage. -/
theorem log_real_samples (X : PTm n) : Γ ⊢[PRAAx] realSamples logF X := by
  exact .allI (log_axis_at (Γ := Γ.map Fm.shift) (var 0) (Syn.shift X))

private theorem log_real_at (p X : PTm n) :
    Γ ⊢[PRAAx] fstT (ap2 logF p X) ≐ recode (harmonicLog X (mesh p)) :=
  (congrFst (log_sample_at p X)).eqTrans (fst_pair _ _)

/-- Exact comparison of the real coordinates at the same original
logarithm stage, despite their different factorial denominators. -/
theorem log_sample_order_at (p X Y : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hXY : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] rationalLE (fstT (ap2 logF p X)) (fstT (ap2 logF p Y)) := by
  let a := harmonicLog X (mesh p)
  let b := harmonicLog Y (mesh p)
  exact rationalLE_congr (log_real_at p X).eqSymm (log_real_at p Y).eqSymm
    (RationalArgmin.transitive (RationalArgmin.eq_le (recode_equal a))
      (RationalArgmin.transitive (harmonic_log_order X Y (mesh p) hX hXY)
        (RationalArgmin.eq_le (recode_equal b).eqSymm)))

/-- Same-stage order for the original gamma-derived harmonic log name. -/
theorem log_sample_order (X Y : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hXY : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] sampleOrder logF logF X Y := by
  exact .allI (log_sample_order_at (var 0) (Syn.shift X) (Syn.shift Y)
    (Order.shift_one_le hX) (Order.shift_le hXY))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronHarmonicLogOrder
