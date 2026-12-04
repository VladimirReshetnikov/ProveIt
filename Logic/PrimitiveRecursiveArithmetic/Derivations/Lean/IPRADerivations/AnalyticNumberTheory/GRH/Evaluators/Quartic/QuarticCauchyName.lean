import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticDyadic
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.LogReading
import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianL1

/-!
# A Gaussian Cauchy name for the real-axis quartic evaluator

At requested precision `s`, the clock uses `t = s + 1 + floor(log₂(4p+1))`.
The sample is the original Gaussian table at cutoff `2^(b*t)` and root
precision `b*t+t`, divided by `2^(b*t+t)`. The quartic clock bounds each
later sample within `2^−s` of this sample. This supplies the repository's
Euclidean `pointCN` for the actual PR sampler at positive rational real
exponents. Identification of the name with the analytic Dirichlet
function and treatment of complex exponents are separate steps.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticCauchyName

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code re im scale eval_re_code eval_im_code)
open GaussianRootAlgebra (sub re_sub im_sub re_scale im_scale equal_refl)
open GaussianRationalHorner (ofGaussian ofGaussian_congr ofGaussian_represents represents_rescale represents_congr)
open GaussianRationalMetric (distanceBounded qsub_represents)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalDistanceOrder (distance_congr distance_from_later_observations)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The clock for an absolute dyadic error at the given modulus. -/
def clock (p s : PTm k) : PTm k := s + succ (blog (succ (num 4 * p)))

private abbrev bits (b t : PTm k) : PTm k := b * t + t
private abbrev cutoff (b t : PTm k) : PTm k := pw two (b * t)
private abbrev denominator (b t : PTm k) : PTm k := pw two (bits b t)

private abbrev table (p m a b t : PTm k) (j : Fin 4) : PTm k :=
  quarticTableValues rwG p m (pairT (bits b t) (pairT a b)) (cutoff b t) j

private def numerator (u : Fin 4 → PTm k) : PTm k := code ⟨u 0, u 2⟩ ⟨u 1, u 3⟩

/-- Normalize the actual quartic table at cutoff `N` and weight precision `K`. -/
def tableValue (N K p m a b : PTm k) : PTm k :=
  ofGaussian (numerator (quarticTableValues rwG p m (pairT K (pairT a b)) N)) (pw two K)

/-- The actual normalized quartic table at requested precision `s`. -/
def sample (s p m a b : PTm k) : PTm k :=
  tableValue (cutoff b (clock p s)) (bits b (clock p s)) p m a b

/-- Pack the modulus, quarter-period parameter and rational exponent. -/
def data (p m a b : PTm k) : PTm k := pairT p (pairT m (pairT a b))

private def packed (s x : PTm k) : PTm k :=
  sample s (fstT x) (fstT (sndT x)) (fstT (sndT (sndT x))) (sndT (sndT (sndT x)))

/-- A fixed primitive-recursive observation program for the Cauchy name. -/
def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

ipra_subst clock [blog]

@[simp] theorem subst_sample {l : Nat} (σ : Fin k → PTm l) (s p m a b : PTm k) :
    Syn.subst σ (sample s p m a b) =
      sample (Syn.subst σ s) (Syn.subst σ p) (Syn.subst σ m) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [sample, tableValue, GaussianRationalHorner.subst_ofGaussian, numerator, bits,
    ComplexLogarithmRemainder.subst_code, ZT.subst, quarticTableValues, evP, tabPar, cutoff,
    subst_clock, pw, two, one, subst_ap2, subst_pairT, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

ipra_subst data
private theorem subst_packed {l : Nat} (σ : Fin k → PTm l) (s x : PTm k) :
    Syn.subst σ (packed s x) = packed (Syn.subst σ s) (Syn.subst σ x) := by
  simp only [packed, subst_sample, subst_fstT, subst_sndT]

private theorem sample_congr (s : PTm k) {p P m M a A b B : PTm k}
    (hp : Γ ⊢[PRAAx] p ≐ P) (hm : Γ ⊢[PRAAx] m ≐ M)
    (ha : Γ ⊢[PRAAx] a ≐ A) (hb : Γ ⊢[PRAAx] b ≐ B) :
    Γ ⊢[PRAAx] sample s p m a b ≐ sample s P M A B := by
  ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl s, hp, hm, ha, hb]

/-- The program reads the original sample, including normalization by the actual root precision. -/
theorem sample_at (s p m a b : PTm k) : Γ ⊢[PRAAx] ap2 nameF s (data p m a b) ≐ sample s p m a b := by
  let x := data p m a b
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF, ap2, subst_packed, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      using toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s, x]
  have hp : Γ ⊢[PRAAx] fstT x ≐ p := fst_pair _ _
  have hm : Γ ⊢[PRAAx] fstT (sndT x) ≐ m := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have hab : Γ ⊢[PRAAx] sndT (sndT x) ≐ pairT a b := (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  exact run.eqTrans (sample_congr s hp hm ((congrFst hab).eqTrans (fst_pair a b))
    ((congrSnd hab).eqTrans (snd_pair a b)))

private theorem weight_exponent_congr (j : Fin 4) (p m a b N : PTm k) {K L : PTm k}
    (e : Γ ⊢[PRAAx] K ≐ L) :
    Γ ⊢[PRAAx] quarticTableValues rwG p m (pairT K (pairT a b)) N j ≐
      quarticTableValues rwG p m (pairT L (pairT a b)) N j :=
  congrAp2 _ (.eqRefl _) (congrPairT (congrPairT (.eqRefl N) (congrPairT (.eqRefl p)
    (congrPairT e (.eqRefl _)))) (.eqRefl m))

/-- Equal weight precision terms give equal normalized table values. -/
theorem tableValue_precision_congr (N p m a b : PTm k) {K L : PTm k} (h : Γ ⊢[PRAAx] K ≐ L) :
    Γ ⊢[PRAAx] tableValue N K p m a b ≐ tableValue N L p m a b := by
  have part (j : Fin 4) := weight_exponent_congr j p m a b N h
  exact ofGaussian_congr (congrPairT (congrPairT (part 0) (part 2)) (congrPairT (part 1) (part 3)))
    (congrAp2 powF h (.eqRefl two))

private theorem difference_norm (u v : Fin 4 → PTm k) (S : PTm k) :
    Γ ⊢[PRAAx] GaussianL1.norm1 (sub (numerator u) (scale S (numerator v))) ≐
      quarticDist u (fun j => S * v j) := by
  unfold GaussianL1.norm1
  apply congrAdd
  · refine Foundations.GapDecision.zabs_congr (v := ⟨u 0 + S * v 2, u 2 + S * v 0⟩) ?_
    rw [re_sub, re_scale]
    simp only [numerator, eval_re_code]
    simp only [ZT.toZ, Q.mk_add, Q.mk_mul, map_add, map_mul]
    ring
  · refine Foundations.GapDecision.zabs_congr (v := ⟨u 1 + S * v 3, u 3 + S * v 1⟩) ?_
    rw [im_sub, im_scale]
    simp only [numerator, eval_im_code]
    simp only [ZT.toZ, Q.mk_add, Q.mk_mul, map_add, map_mul]
    ring

/-- Every table with a longer cutoff and at least the requested weight precision lies within one dyadic unit. -/
theorem later_table (s a b r M : PTm k) {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hM : Γ ⊢[PRAAx] le (pw two (b * clock p s)) M) :
    Γ ⊢[PRAAx] distanceBounded (tableValue M (b * clock p s + clock p s + r) p m a b)
      (sample s p m a b) one (pw two s) := by
  let t := clock p s
  let S := pw two r
  let U := quarticTableValues rwG p m (pairT (bits b t + r) (pairT a b)) M
  let V := table p m a b t
  let E := pw two (bits b t + r)
  let F := denominator b t
  let H := pw two (succ (blog (succ (num 4 * p))))
  have denEq : Γ ⊢[PRAAx] E ≐ F * S := pw_add _ _ _
  have raw := quartic_eval_dyadic_clock hp hpm a b t r ha hb hM
  have pay : Γ ⊢[PRAAx] le (num 4 * p + one) H :=
    le_congr (succ_eq_add_one _) (.eqRefl _) (le_of_lt (lt_blog (num 4 * p)))
  have err : Γ ⊢[PRAAx] le (pw two s * quarticDist U (fun j => S * V j)) E := by
    apply Common.mul_cancel_le (c := H) (pw_one_le (le_succ_self one) _)
    exact le_congr ((congrMul (pw_add two s _) (.eqRefl _)).eqTrans (by ipra_ring))
      (.eqRefl _) (le_trans raw (mul_le_mul_right E pay))
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le (le_succ_self one) _
  have hF : Γ ⊢[PRAAx] le one F := pw_one_le (le_succ_self one) _
  have hU := ofGaussian_represents (numerator U) E hE
  have hV := represents_congr (.eqRefl _) (equal_refl _) denEq.eqSymm
    (represents_rescale _ (numerator V) F S (ofGaussian_represents (numerator V) F hF))
  have hDiff := qsub_represents _ _ _ _ E hE hU hV
  let z := sub (numerator U) (scale S (numerator V))
  let d := GaussianL1.norm1 z
  have scaled : Γ ⊢[PRAAx] le (pw two s * d) E :=
    le_congr (congrMul (.eqRefl _) (difference_norm U V S).eqSymm) (.eqRefl _) err
  apply GaussianRationalMetric.bounded_of_cleared _ z E one (pw two s) hE (pw_one_le (le_succ_self one) s) hDiff
  exact le_trans (mul_le_mul_left (pw two s * pw two s) (GaussianL1.normSq_le_norm1_square z))
    (le_congr (by ipra_ring) (by ipra_ring) (PhiLower.le_mul_mono scaled scaled))

/-- Any later sample lies within one unit of the requested precision. -/
theorem later_sample (s v a b : PTm k) {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hsv : Γ ⊢[PRAAx] le s v) :
    Γ ⊢[PRAAx] distanceBounded (sample v p m a b) (sample s p m a b) one (pw two s) := by
  let t := clock p s
  let u := clock p v
  let r := bits b (monus v s)
  have bitEq : Γ ⊢[PRAAx] bits b u ≐ bits b t + r := by
    have hv := natEq (eq_add_of_le hsv)
    apply deriveNat
    simp only [t, u, r, clock, Q.mk_add, Q.mk_mul, map_add, map_mul] at hv ⊢
    linear_combination (Groth.ι (IPRA.Q.mk Γ b) + 1) * hv
  have hN : Γ ⊢[PRAAx] le (cutoff b t) (cutoff b u) :=
    pw_le_pw_exp (le_succ_self one) (mul_le_mul_left b (add_le_add_right _ hsv))
  exact distance_congr (tableValue_precision_congr (cutoff b u) p m a b bitEq.eqSymm) (.eqRefl _)
    (.eqRefl _) (.eqRefl _) (later_table s a b r (cutoff b u) hp hpm ha hb hN)

/-- The actual program satisfies the Euclidean Cauchy condition at independent precisions. -/
theorem name_pointCN {p m a b : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] pointCN nameF (data p m a b) := by
  let sh (x : PTm k) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (k + 2) := var 1
  let t : PTm (k + 2) := var 0
  have hp' : Δ ⊢[PRAAx] Primes.prime (sh p) := Fermat.prime_shift (Fermat.prime_shift hp)
  have hm' : Δ ⊢[PRAAx] sh p ≐ qchP (sh m) := qch_shift_pm (qch_shift_pm hpm)
  have ha' : Δ ⊢[PRAAx] le one (sh a) := Order.shift_one_le (Order.shift_one_le ha)
  have hb' : Δ ⊢[PRAAx] le one (sh b) := Order.shift_one_le (Order.shift_one_le hb)
  have h := distance_from_later_observations (sample s (sh p) (sh m) (sh a) (sh b))
    (sample t (sh p) (sh m) (sh a) (sh b)) s t
    (later_sample s t _ _ hp'.wk hm'.wk ha'.wk hb'.wk Prf.hyp0)
    (later_sample t s _ _ hp'.wk hm'.wk ha'.wk hb'.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN, s, t, sh, Syn.shift, subst_data, Δ, GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh p) (sh m) (sh a) (sh b)).eqSymm
      (sample_at t (sh p) (sh m) (sh a) (sh b)).eqSymm (.eqRefl _) (.eqRefl _) h

/-- The uniform guarded name theorem as a closed iPRA derivation. -/
theorem name_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    ((Primes.prime (var 0) ⋏ (var 0 ≐ qchP (var 1))) ⋏ (le one (var 2) ⋏ le one (var 3)) ⟶
      pointCN nameF (data (var 0) (var 1) (var 2) (var 3))) :=
  closeUniv 4 (.impI (name_pointCN Prf.hyp0.andE₁.andE₁ Prf.hyp0.andE₁.andE₂
    Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticCauchyName
