import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterMeshExponential
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicIntervalVariation
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-!
# Consecutive integer inputs to the literal mesh logarithm

Both logarithms are aligned to one exact factorial denominator.
The difference is nonnegative and at most the reciprocal of the
smaller integer input.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterLogIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.MeshChange (S_denom)
open GammaMeshRobinLogBridge (harmonicLog harmonicNumerator)
open GaussianPositiveRealArithmetic (positive positive_from_representation positive_embed positive_multiply)
open GaussianRationalHorner (canonical_unique positive_product qadd qadd_canonical qadd_represents
  qmul qmul_represents represents represents_congr scalar_congr)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open NonprincipalOuterExponentialStep (outerScale)
open NonprincipalOuterMeshExponential (scaledLog)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation native)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalHarmonicInterval (common common_value numerator)
open RationalHarmonicIntervalVariation (harmonic_increment)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The literal block of Q reciprocal terms between N and N+1. -/
def increment (N Q : PTm n) : PTm n := embed (common (succ N) N Q (Q*succ N))

private theorem core_represents (N Q L : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hL : Γ ⊢[PRAAx] le (Q*N) L) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (harmonicLog N Q)
      (⟨S (Q*N) (fact L),S Q (fact L)⟩ : ZT n) (fact L) := by
  let V := Q*N
  let F := fact L
  let T := normalize (⟨S V F,S Q F⟩ : ZT n) F
  have hV : Γ ⊢[PRAAx] le Q V :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  have eq : Γ ⊢[PRAAx] harmonicLog N Q ≐ T := by
    have h₀ := GammaEulerMesh.factorial_positive (Γ := Γ) V
    have h₁ := GammaEulerMesh.factorial_positive (Γ := Γ) L
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
      (RationalNormalForm.normalize_well_formed _ _ h₀) (RationalNormalForm.normalize_well_formed _ _ h₁)
      (normalize_preserves_value _ _ h₀) (normalize_preserves_value _ _ h₁) h₀ h₁
    have hu := natEq (S_denom (le_refl V) hL)
    have hv := natEq (S_denom hV hL)
    apply ZT.derive
    change ZT.toZ Γ (harmonicNumerator N Q * ZT.ofNat F) =
      ZT.toZ Γ ((⟨S V F,S Q F⟩ : ZT n) * ZT.ofNat (fact V))
    rw [ZT.toZ_mul,ZT.toZ_mul]
    simp only [ZT.toZ_ofNat]
    simp only [harmonicNumerator,ZT.toZ]
    dsimp only [V,F] at hu hv ⊢
    ipra_simps
    linear_combination -hu+hv
  exact scalar_congr eq.eqSymm (by apply ZT.derive; rfl) (.eqRefl _) (normalize_preserves_value _ _
    (GammaEulerMesh.factorial_positive L))

/-- Exact addition by the literal consecutive-index harmonic block. -/
theorem log_succ (N Q : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] embed (harmonicLog (succ N) Q) ≐ qadd (embed (harmonicLog N Q)) (increment N Q) := by
  let U := Q*succ N
  let V := Q*N
  let F := fact U
  let x : ZT n := ⟨S V F,S Q F⟩
  let d := numerator (succ N) N Q U
  let v := harmonicNumerator (succ N) Q
  have hu := GammaEulerMesh.factorial_positive (Γ := Γ) U
  have hVU : Γ ⊢[PRAAx] le V U := mul_le_mul_left Q (le_succ_self N)
  have rx := embed_from_representation _ _ _ (core_represents N Q U hN hVU)
  have rd := embed_from_representation _ _ _ (common_value (Γ := Γ) (succ N) N Q U)
  have rv := embed_from_representation _ _ _ (normalize_preserves_value v F hu)
  have sum := qadd_represents _ _ (native x) (native d) F hu rx rd
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.add (native x) (native d)) (native v) := by
    apply GaussianRootAlgebra.equal_of_values
    · rw [GaussianRootAlgebra.re_add]
      simp only [native,ComplexLogarithmRemainder.eval_re_code]
      simp only [x,d,numerator,v,harmonicNumerator,U,V,F,ZT.toZ]
      ring
    · simp only [GaussianRootAlgebra.im_add,native,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      ring
  exact canonical_unique _ _ _ F (embed_canonical _) (qadd_canonical _ _) hu rv
    (represents_congr (.eqRefl _) e (.eqRefl _) sum)

private theorem increment_representation (N Q : PTm n) :
    let U := Q*succ N
    let V := Q*N
    let F := fact U
    let C := monus (S U F) (S V F)
    Γ ⊢[PRAAx] represents (increment N Q) (native (ZT.ofNat C)) F := by
  let U := Q*succ N
  let V := Q*N
  let F := fact U
  let C := monus (S U F) (S V F)
  have e := natEq (eq_add_of_le (S_mono (Γ := Γ) F (mul_le_mul_left Q (le_succ_self N))))
  refine embed_from_representation _ _ _ (scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (common_value (succ N) N Q U))
  apply ZT.derive
  change 𝔞(S U F)-𝔞(S V F) = ZT.toZ Γ (ZT.ofNat C)
  simp only [ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_add,map_add] at e ⊢
  linear_combination e

private theorem increment_cleared_bound (N Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    let U := Q*succ N
    let V := Q*N
    let F := fact U
    let C := monus (S U F) (S V F)
    Γ ⊢[PRAAx] le (N*C) F := by
  let U := Q*succ N
  let V := Q*N
  let F := fact U
  let C := monus (S U F) (S V F)
  have hVU : Γ ⊢[PRAAx] le V U := mul_le_mul_left Q (le_succ_self N)
  have he : Γ ⊢[PRAAx] U ≐ V+Q := by dsimp only [U,V]; ipra_ring
  have hd : Γ ⊢[PRAAx] monus U V ≐ Q :=
    (congrMonus he (.eqRefl _)).eqTrans (add_monus' _ _)
  have hstep := le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul hd (.eqRefl _)))
    (harmonic_increment U V F hVU)
  have e := natEq (eq_add_of_le (S_mono F hVU))
  have cap : Γ ⊢[PRAAx] le (V*C) (Q*F) := by
    ipra_le sl hstep with 𝔞 V*e
  have clearLeft : Γ ⊢[PRAAx] V*C ≐ Q*(N*C) := by dsimp only [V]; ipra_ring
  exact Common.mul_cancel_le hQ (le_congr clearLeft (.eqRefl _) cap)

/-- The consecutive-index log increment is positive real and bounded
by the reciprocal of the smaller integer index. -/
theorem increment_properties (N Q : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] positive (increment N Q) ⋏ bounded (increment N Q) one N := by
  let U := Q*succ N
  let V := Q*N
  let F := fact U
  let C := monus (S U F) (S V F)
  have hf : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive U
  have hc := increment_cleared_bound N Q hQ
  have rep := increment_representation (Γ := Γ) N Q
  have norm : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (native (ZT.ofNat C)) ≐ C*C := by
    apply deriveNat
    simp only [native,ComplexLogarithmRemainder.normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  have raw := bounded_of_same_denominator hf rep (le_congr norm.eqSymm (.eqRefl _) (le_refl (C*C)))
  exact .andI (positive_from_representation _ _ _ (embed_canonical _) hf rep)
    (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hf hN
      (le_congr (mul_comm N C) (one_mul F).eqSymm hc) raw)

theorem scaled_log_succ (N Q a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] scaledLog (succ N) Q a ≐ qadd (scaledLog N Q a) (qmul (outerScale a) (increment N Q)) :=
  (qmul_congr (.eqRefl _) (log_succ N Q hN)).eqTrans
    (GaussianRationalCoefficientScaling.qmul_add _ _ _)

/-- The shared factorial denominator times the outer scale's denominator. -/
def commonDenominator (N Q : PTm n) : PTm n := num 128*fact (Q*succ N)

/-- The positive common-denominator numerator at the smaller index. -/
def commonBase (N Q a : PTm n) : PTm n :=
  let F := fact (Q*succ N)
  (num 128*a+num 127)*monus (S (Q*N) F) (S Q F)

/-- The increment numerator at the same common denominator. -/
def commonJump (N Q a : PTm n) : PTm n :=
  let F := fact (Q*succ N)
  (num 128*a+num 127)*monus (S (Q*succ N) F) (S (Q*N) F)

theorem common_denominator_positive (N Q : PTm n) : Γ ⊢[PRAAx] le one (commonDenominator N Q) :=
  positive_product _ _ (Common.one_le_succ (num 127)) (GammaEulerMesh.factorial_positive _)

private theorem native_product (A B : PTm n) : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
    (ComplexLogarithmRemainder.mul (native (ZT.ofNat A)) (native (ZT.ofNat B))) (native (ZT.ofNat (A*B))) := by
  apply GaussianRootAlgebra.equal_of_values
  · simp only [GaussianRootAlgebra.re_mul,native,ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  · simp only [GaussianRootAlgebra.im_mul,native,ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    ring

private theorem scale_representation (q A D a : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] represents q (native (ZT.ofNat A)) D) :
    Γ ⊢[PRAAx] represents (qmul (outerScale a) q)
      (native (ZT.ofNat ((num 128*a+num 127)*A))) (num 128*D) := by
  have h8 := Common.one_le_succ (Γ := Γ) (num 127)
  have hs := embed_from_representation _ _ _
    (RationalCubeMidpoint.fraction_represents (num 128*a+num 127) (num 128) h8)
  exact represents_congr (.eqRefl _) (native_product _ _) (.eqRefl _)
    (qmul_represents _ _ _ _ _ _ h8 hD hs h)

/-- Read the actual scaled consecutive-index increment at the same
denominator used for both scaled logarithms. -/
theorem scaled_log_jump_representation (N Q a : PTm n) :
    Γ ⊢[PRAAx] represents (qmul (outerScale a) (increment N Q))
      (native (ZT.ofNat (commonJump N Q a))) (commonDenominator N Q) :=
  scale_representation _ _ _ _ (GammaEulerMesh.factorial_positive _) (increment_representation N Q)

/-- Both literal scaled logarithms have nonnegative real numerators at
the same denominator, with the latter numerator an exact increment. -/
theorem scaled_log_common_representations (N Q a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let D := commonDenominator N Q
    let A := commonBase N Q a
    let H := commonJump N Q a
    Γ ⊢[PRAAx] represents (scaledLog N Q a) (native (ZT.ofNat A)) D ⋏
      represents (scaledLog (succ N) Q a) (native (ZT.ofNat (A+H))) D := by
  let U := Q*succ N
  let V := Q*N
  let F := fact U
  let A := commonBase N Q a
  let H := commonJump N Q a
  let D := commonDenominator N Q
  let C := monus (S V F) (S Q F)
  let w := outerScale a
  have hf := GammaEulerMesh.factorial_positive (Γ := Γ) U
  have hQV : Γ ⊢[PRAAx] le Q V :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  have e := natEq (eq_add_of_le (S_mono F hQV))
  have integer : Γ ⊢[PRAAx] ZT.eq (⟨S V F,S Q F⟩ : ZT n) (ZT.ofNat C) := by
    apply ZT.derive
    change 𝔞(S V F)-𝔞(S Q F) = ZT.toZ Γ (ZT.ofNat C)
    simp only [ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_add,map_add] at e ⊢
    linear_combination e
  have rx := embed_from_representation _ _ _ (scalar_congr (.eqRefl _) integer (.eqRefl _)
    (core_represents N Q U hN (mul_le_mul_left Q (le_succ_self N))))
  have lo : Γ ⊢[PRAAx] represents (scaledLog N Q a) (native (ZT.ofNat A)) D :=
    scale_representation _ _ _ _ hf rx
  have shift : Γ ⊢[PRAAx] represents (qmul w (increment N Q)) (native (ZT.ofNat H)) D :=
    scale_representation _ _ _ _ hf (increment_representation N Q)
  have both := qadd_represents _ _ _ _ D (common_denominator_positive N Q) lo shift
  have addNat : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.add (native (ZT.ofNat A)) (native (ZT.ofNat H))) (native (ZT.ofNat (A+H))) := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [GaussianRootAlgebra.re_add,native,ComplexLogarithmRemainder.eval_re_code,ZT.toZ_ofNat]
      ipra_simps
    · simp only [GaussianRootAlgebra.im_add,native,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      all_goals ring
  exact .andI lo (represents_congr (scaled_log_succ N Q a hN).eqSymm addNat (.eqRefl _) both)

/-- The cleared scaled log increment is at most the integral anchor
divided by the smaller summation index. -/
theorem scaled_log_increment_bound (N Q a : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (N*commonJump N Q a) (succ a*commonDenominator N Q) := by
  let F := fact (Q*succ N)
  let C := monus (S (Q*succ N) F) (S (Q*N) F)
  let A := num 128*a+num 127
  have ha : Γ ⊢[PRAAx] le A (num 128*succ a) :=
    le_of_eq_add (d := one) (by dsimp only [A]; ipra_ring)
  exact le_congr (by dsimp only [commonJump,A,C,F]; ipra_ring)
    (by dsimp only [commonDenominator,F]; ipra_ring)
    (AnalyticNumberTheory.PhiLower.le_mul_mono ha (increment_cleared_bound N Q hQ))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterLogIncrement
