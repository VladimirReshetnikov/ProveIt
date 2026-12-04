import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicLogReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexEndpointBudget
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicInterval

/-! # Computed rational bounds for the exact horizontal report charge -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReportCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB tail_lower)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open HarmonicLogReading (read_scaled_harmonic harmonic_gap_log_bounds)
open StandardArithmetic (eval_add eval_mul eval_monus eval_factF holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.MeshChange (S_denom)
open GaussianEuclideanDistanceName (fraction fraction_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact positive integer whose logarithm is used by the report. -/
def chargeArgument (q J : PTm n) : PTm n := num 1600*q*(J+num 8)*(J+num 8)

private def factor (q J P : PTm n) : PTm n := fact (P*chargeArgument q J)

/-- A common denominator for the lower and upper charge bounds. -/
def denominator (q J P : PTm n) : PTm n := P*factor q J P

def lowerNumerator (q J P : PTm n) : PTm n :=
  P*monus (S (P*chargeArgument q J) (factor q J P)) (S P (factor q J P))

def upperNumerator (q J P : PTm n) : PTm n := lowerNumerator q J P+factor q J P

ipra_subst chargeArgument [PTm.subst_num]
ipra_subst factor [subst_ap2, ConciseIPRA.PTm.subst_zero]
ipra_subst denominator
ipra_subst lowerNumerator [subst_ap2, PTm.subst_monus]
ipra_subst upperNumerator

theorem denominator_positive (q J P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le one (denominator q J P) :=
  GaussianRationalHorner.positive_product _ _ hP (GammaEulerMesh.factorial_positive _)

private theorem harmonic_double_gap (F d : PTm n)
    (h : Γ ⊢[PRAAx] dvd (d+d) F) (positive : Γ ⊢[PRAAx] le one (d+d)) :
    Γ ⊢[PRAAx] le (two*S d F+F) (two*S (d+d) F) := by
  have tail := mul_le_mul_left two (tail_lower (Γ := Γ) (M := d) (d := d) (B := d+d) F (le_refl _))
  have scale : Γ ⊢[PRAAx] (d+d)*quo F (d+d) ≐ F :=
    (eq_of_dvd' (Common.pos_of_one_le positive) h).eqSymm
  exact le_congr (by ipra_lc natEq scale) (.eqRefl _) tail

/-- At the actual precision sixteen, the lower logarithm numerator
already pays one copy of its denominator for every positive modulus. -/
theorem lower_charge_at_least_one (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (denominator q J (num 16)) (lowerNumerator q J (num 16)) := by
  let P := (num 16 : PTm n)
  let U := P*chargeArgument q J
  let F := factor q J P
  have anchor : Γ ⊢[PRAAx] le one (J+num 8) :=
    le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  have base : Γ ⊢[PRAAx] le (num 4) (num 1600*q) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (num 4) (num 1596)))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 1600) hq))
  have once : Γ ⊢[PRAAx] le (num 4) (num 1600*q*(J+num 8)) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul base anchor)
  have N : Γ ⊢[PRAAx] le (num 4) (chargeArgument q J) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul once anchor)
  have h64 : Γ ⊢[PRAAx] le (num 64) U :=
    le_congr (by unfold P; ipra_ring) (.eqRefl _) (mul_le_mul_left P N)
  have d32 : Γ ⊢[PRAAx] dvd (num 32) F :=
    AnalyticNumberTheory.Primes.dvd_fact (d' := num 31)
      (le_trans (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (num 32) (num 32))) h64)
  have d64 : Γ ⊢[PRAAx] dvd (num 64) F :=
    AnalyticNumberTheory.Primes.dvd_fact (d' := num 63) h64
  have step32 := harmonic_double_gap F P
    (dvd_congr_left (by unfold P; ipra_ring) d32)
    (le_trans (Common.one_le_succ (num 15)) (le_add_right P P))
  have step64 := harmonic_double_gap F (num 32)
    (dvd_congr_left (by ipra_ring) d64)
    (le_trans (Common.one_le_succ (num 31)) (le_add_right (num 32) (num 32)))
  have e32 : Γ ⊢[PRAAx] S (P+P) F ≐ S (num 32) F :=
    congrAp2 (sumF hB) (by unfold P; ipra_ring) (.eqRefl _)
  have e64 : Γ ⊢[PRAAx] S (num 32+num 32) F ≐ S (num 64) F :=
    congrAp2 (sumF hB) (by ipra_ring) (.eqRefl _)
  have twoSteps : Γ ⊢[PRAAx] le (two*(S P F+F)) (two*S (num 64) F) :=
    le_trans (le_congr (by ipra_ring) (congrAdd (congrMul (.eqRefl _) e32) (.eqRefl _))
      (add_le_add_right F step32)) (le_congr (.eqRefl _) (congrMul (.eqRefl _) e64) step64)
  have diff : Γ ⊢[PRAAx] le (S P F+F) (S (num 64) F) := Common.mul_cancel_le Common.one_le_two twoSteps
  let d := monus U (num 64)
  have whole : Γ ⊢[PRAAx] le (S (num 64) F) (S U F) := by
    have suffix := le_trans (le_add_right (S (num 64) F) _) (tail_lower F (M := num 64) (d := d) (B := U)
      (le_congr (eq_add_of_le h64) (.eqRefl _) (le_refl U)))
    exact le_congr (.eqRefl _) (congrAp2 (sumF hB) (eq_add_of_le h64).eqSymm (.eqRefl _)) suffix
  let rest := monus (S U F) (S P F+F)
  have total : Γ ⊢[PRAAx] S U F ≐ (F+rest)+S P F :=
    (eq_add_of_le (le_trans diff whole)).eqTrans (by ipra_ring)
  have exactGap := (congrMonus total (.eqRefl (S P F))).eqTrans (add_monus (F+rest) (S P F))
  exact mul_le_mul_left P (le_congr (.eqRefl _) exactGap.eqSymm (le_add_right F rest))

/-- The same precision-sixteen harmonic enclosure pays the dyadic
exponent of the original positive chart budget. -/
theorem binary_length_le_rounded_charge (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let P : PTm n := num 16
    Γ ⊢[PRAAx] le (P*GaussianRootSchedule.binaryLength (chargeArgument q J))
      (num 5*succ (quo (P*upperNumerator q J P) (denominator q J P))) := by
  let P : PTm n := num 16
  let X := chargeArgument q J
  let L := GaussianRootSchedule.binaryLength X
  let r := pred L
  let U := P*X
  let F := factor q J P
  let M := P*pw two r
  let G := monus (S U F) (S P F)
  let D := denominator q J P
  let A := upperNumerator q J P
  let V := succ (quo (P*A) D)
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have hJ : Γ ⊢[PRAAx] le one (J+num 8) :=
    le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  have qj : Γ ⊢[PRAAx] le one (q*(J+num 8)*(J+num 8)) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hq hJ) hJ
  have hX : Γ ⊢[PRAAx] le two X :=
    le_trans (le_of_eq_add (d := num 1598) (by ipra_ring))
      (le_congr (Common.mul_one_right _) (by unfold X chargeArgument; ipra_ring) (mul_le_mul_left (num 1600) qj))
  have hU := GaussianRationalHorner.positive_product _ _ hP (le_trans Common.one_le_two hX)
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive U
  have hL : Γ ⊢[PRAAx] le one L := by
    refine .orE (zero_or_succ L) ?_ (Common.one_le_of_pos .hyp0)
    let Δ := (L ≐ zero) :: Γ
    have read : Δ ⊢[PRAAx] pw two L ≐ one :=
      (congrAp2 powF (Prf.hyp0 : Δ ⊢[PRAAx] L ≐ zero) (.eqRefl two)).eqTrans (pw_zero two)
    have bad := le_trans hX.wk (le_congr (.eqRefl _) read (GaussianRootSchedule.binary_length_correct (Γ := Δ) X).andE₁)
    exact .botE _ (le_lt_absurd _ bad (le_refl two))
  have hr : Γ ⊢[PRAAx] lt r L := Common.pred_lt (Common.pos_of_one_le hL)
  have lower : Γ ⊢[PRAAx] le (pw two r) X := by
    refine .orE (lt_or_le (pw two r) X) (le_of_lt .hyp0) ?_
    exact .botE _ ((GaussianRootSchedule.binary_length_minimal X r hr).wk.impE .hyp0)
  have hm : Γ ⊢[PRAAx] le M U := mul_le_mul_left P lower
  have hM : Γ ⊢[PRAAx] le P M :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left P (pw_one_le Common.one_le_two r))
  have hFU : Γ ⊢[PRAAx] le U F :=
    LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_le' (Common.pos_of_one_le hU)
      (dvd_congr_left (Common.pos_of_one_le hU).eqSymm (AnalyticNumberTheory.Primes.dvd_fact (d' := pred U)
        (le_congr (Common.pos_of_one_le hU) (.eqRefl _) (le_refl U))))
      (Common.pos_of_one_le hF)
  have mono {x z : PTm n} (hx : Γ ⊢[PRAAx] le x z) : Γ ⊢[PRAAx] le (S x F) (S z F) :=
    le_trans (le_add_left _ _) (HarmonicUpper.block_lower F hx)
  have gap : Γ ⊢[PRAAx] S U F ≐ S P F+G := eq_add_of_le (mono (le_trans hM hm))
  have harm : Γ ⊢[PRAAx] le (two*S P F+r*F) (two*S U F+two*F) :=
    le_trans ((HarmonicUpper.scaled_dyadic_bounds P F r).andE₂.impE hP)
      (add_le_add₂ (mul_le_mul_left two (mono hm)) (mul_le_mul_left two (le_trans hm hFU)))
  change Γ ⊢[PRAAx] le (P*L) (num 5*V)
  have hgap : Γ ⊢[PRAAx] le (F*L) (two*G+num 3*F) := by
    have eq : Γ ⊢[PRAAx] F*L ≐ F*(succ r) := congrMul (.eqRefl _) (Common.pos_of_one_le hL)
    have step : Γ ⊢[PRAAx] le (r*F) (two*G+two*F) := by
      apply le_of_add_le_add_right (c := two*S P F)
      have right : Γ ⊢[PRAAx] two*S U F+two*F ≐ (two*G+two*F)+two*S P F :=
        (congrAdd (congrMul (.eqRefl _) gap) (.eqRefl _)).eqTrans (by ipra_ring)
      exact le_congr (add_comm _ _) right harm
    exact le_congr (eq.eqTrans (by ipra_ring)).eqSymm (by ipra_ring) (add_le_add_right F step)
  have hd := denominator_positive (Γ := Γ) q J P hP
  have huge : Γ ⊢[PRAAx] le D A := le_trans (lower_charge_at_least_one q J hq) (le_add_right _ _)
  have hV : Γ ⊢[PRAAx] le P V := le_trans
    (Division.le_quo_of_mul_le (Common.pos_of_one_le hd)
      (le_congr (mul_comm P D) (.eqRefl _) (mul_le_mul_left P huge))) (le_succ_self _)
  have round : Γ ⊢[PRAAx] le (P*A) (D*V) := le_of_lt (Division.lt_mul_succ_quo (Common.pos_of_one_le hd))
  have fit := mul_le_mul_left (P*P) hgap
  have spread : Γ ⊢[PRAAx] le ((P*P)*(two*G+num 3*F)) (two*(P*A)+(num 3*D)*P) :=
    le_congr (.eqRefl _) (by
      change Γ ⊢[PRAAx] (P*P)*(two*G+num 3*F)+two*P*F ≐ two*(P*(P*G+F))+(num 3*(P*F))*P
      ipra_ring) (le_add_right _ (two*P*F))
  have paid := add_le_add₂ (mul_le_mul_left two round) (mul_le_mul_left (num 3*D) hV)
  exact Common.mul_cancel_le hd
    (le_congr (by change Γ ⊢[PRAAx] (P*P)*(F*L) ≐ (P*F)*(P*L); ipra_ring)
      (by change Γ ⊢[PRAAx] two*(D*V)+(num 3*D)*V ≐ D*(num 5*V); ipra_ring)
      (le_trans fit (le_trans spread paid)))

theorem charge_argument_at_least (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 102400) (chargeArgument q J) := by
  have hJ : Γ ⊢[PRAAx] le (num 8) (J+num 8) := le_add_left _ _
  exact le_congr (by ipra_ring) (.eqRefl _)
    (Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_left (num 1600) hq) hJ) hJ)

private theorem precision_interval (X P : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    let U := P*X
    let F := fact U
    let G := monus (S U F) (S P F)
    Γ ⊢[PRAAx] RationalHarmonicInterval.interval X one P ≐ fraction G F := by
  intro U F G
  let L := RationalHarmonicInterval.horizon X one P
  let T := fact L
  have hP : Γ ⊢[PRAAx] le P U :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left P hX)
  have live : Γ ⊢[PRAAx] le U L := RationalHarmonicInterval.left_horizon X one P
  have eqU := natEq (S_denom (le_refl U) live)
  have eqP := natEq (S_denom hP live)
  have fg := GammaEulerMesh.factorial_positive (Γ := Γ) U
  have ft := GammaEulerMesh.factorial_positive (Γ := Γ) L
  have g : Γ ⊢[PRAAx] S U F ≐ S P F+G := eq_add_of_le
    (le_trans (le_add_left _ _) (HarmonicUpper.block_lower F hP))
  have E : Γ ⊢[PRAAx] S (P*one) T ≐ S P T :=
    congrAp2 (sumF hB) (Common.mul_one_right _) (.eqRefl _)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalHarmonicInterval.common_canonical X one P L) (RationalNormalForm.normalize_well_formed _ _ fg)
    (RationalHarmonicInterval.common_value X one P L) (fraction_represents G F fg) ft fg
  apply ZT.derive (u := RationalHarmonicInterval.numerator X one P L*ZT.ofNat F) (v := ZT.ofNat G*ZT.ofNat T)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [RationalHarmonicInterval.numerator,ZT.toZ]
  have eg := natEq g
  have e := natEq E
  dsimp only [U,F,T,G] at eqU eqP eg e ⊢
  ipra_simps
  linear_combination eqU-eqP+eg*(Groth.ι (IPRA.Q.mk Γ (fact L)))-e*(Groth.ι (IPRA.Q.mk Γ (fact (P*X))))

/-- Every positive refinement of the original sixteen-node mesh stays
below the exact rounded harmonic report charge. -/
theorem refined_harmonic_le_rounded_charge (q J M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le one M) :
    let P : PTm n := num 16
    Γ ⊢[PRAAx] RationalArgmin.rationalLE (RationalHarmonicInterval.interval (chargeArgument q J) one (M*P))
      (fraction (succ (quo (P*upperNumerator q J P) (denominator q J P))) P) := by
  intro P
  let X := chargeArgument q J
  let U := P*X
  let F := factor q J P
  let G := monus (S U F) (S P F)
  let D := denominator q J P
  let A := upperNumerator q J P
  let V := succ (quo (P*A) D)
  let I := RationalHarmonicInterval.interval X one P
  let K := RationalHarmonicInterval.interval X one (M*P)
  have px : Γ ⊢[PRAAx] le one X :=
    le_trans (Common.one_le_succ (num 102399)) (charge_argument_at_least q J hq)
  have hp : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have hf := GammaEulerMesh.factorial_positive (Γ := Γ) U
  have hd := denominator_positive (Γ := Γ) q J P hp
  have diff : Γ ⊢[PRAAx] RationalValueBounds.radius K I one P :=
    RationalHarmonicInterval.refinement X one P M px (le_refl one) hp hM
  have cap := RationalConvexEndpointBudget.order_of_upper K I one P hp (RationalValueBounds.upper_of_radius _ _ _ _ diff)
  have coarse : Γ ⊢[PRAAx] I ≐ fraction G F := precision_interval X P px
  have a : Γ ⊢[PRAAx] RationalArithmetic.add (fraction G F) (fraction one P) ≐ fraction A D := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
      (RationalArithmetic.add_guard _ _) (RationalNormalForm.normalize_well_formed _ _ hd)
      (RationalRepresentations.represents_add _ _ _ _ _ _ (fraction_represents G F hf) (fraction_represents one P hp))
      (fraction_represents A D hd) (GaussianRationalHorner.positive_product _ _ hf hp) hd
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat]
    change (Groth.ι (IPRA.Q.mk Γ G)*Groth.ι (IPRA.Q.mk Γ P)+
        Groth.ι (IPRA.Q.mk Γ one)*Groth.ι (IPRA.Q.mk Γ F))*Groth.ι (IPRA.Q.mk Γ (P*F)) =
      Groth.ι (IPRA.Q.mk Γ (P*G+F))*Groth.ι (IPRA.Q.mk Γ (F*P))
    ipra_simps
    ring
  have round : Γ ⊢[PRAAx] le (P*A) (D*V) := le_of_lt (Division.lt_mul_succ_quo (Common.pos_of_one_le hd))
  have upper : Γ ⊢[PRAAx] RationalArgmin.rationalLE (fraction A D) (fraction V P) :=
    GaussianRationalMetric.comparison_of_cleared _ _ _ _ _ _ hd hp (fraction_represents A D hd)
      (fraction_represents V P hp) (le_congr (.eqRefl _) (mul_comm D V) round)
  exact RationalArgmin.transitive
    (RationalArgmin.rationalLE_congr (.eqRefl _) ((RationalAlgebra.add_congr coarse (.eqRefl _)).eqTrans a) cap) upper

theorem read_chargeArgument (q J : PTm n) (e : Fin n → ℕ) :
    (termValue (chargeArgument q J) e : ℝ) =
      1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2 := by
  simp only [chargeArgument,eval_mul,eval_add,eval_numeral,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

/-- The two literal natural numerators enclose the original logarithmic
charge at the same denominator, with width exactly one mesh unit. -/
theorem charge_enclosure (q J P : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hP : 0 < termValue P e) :
    let d := Real.log (1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2)
    let B : ℝ := termValue (denominator q J P) e
    let lo : ℝ := termValue (lowerNumerator q J P) e
    let hi : ℝ := termValue (upperNumerator q J P) e
    0 < B ∧ lo/B ≤ d ∧ d ≤ hi/B ∧ hi/B-lo/B = 1/(termValue P e : ℝ) := by
  intro d B lo hi
  let N := chargeArgument q J
  let U := P*N
  let F := factor q J P
  let p : ℝ := termValue P e
  let f : ℝ := termValue F e
  let gap := (harmonic (termValue P e*termValue N e) : ℝ)-harmonic (termValue P e)
  have hN : 0 < termValue N e := by
    have pos : (0 : ℝ) < termValue N e := by
      change (0 : ℝ) < termValue (chargeArgument q J) e
      rw [read_chargeArgument]
      have hq' : (0 : ℝ) < termValue q e := Nat.cast_pos.mpr hq
      positivity
    exact Nat.cast_pos.mp pos
  have hp : 0 < p := Nat.cast_pos.mpr hP
  have mf : termValue F e = (termValue U e).factorial := eval_factF U zero e
  have hf : 0 < f := Nat.cast_pos.mpr (mf.symm ▸ Nat.factorial_pos _)
  have hle : termValue P e ≤ termValue U e := by
    rw [show U = P*N from rfl,eval_mul]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (termValue P e) (Nat.succ_le_of_lt hN)
  have scale (X : PTm n) (hX : termValue X e ≤ termValue U e) :
      (termValue (S X F) e : ℝ) = f*(harmonic (termValue X e) : ℝ) := by
    change (termValue (S X (fact U)) e : ℝ) = _
    rw [read_scaled_harmonic X U e hX]
    rw [← mf]
  have source := harmonic_gap_log_bounds (termValue N e) (termValue P e) hN hP
  change 0 ≤ gap ∧ gap ≤ Real.log (termValue N e) ∧
    Real.log (termValue N e)-gap ≤ 1/p at source
  have gev : (termValue (S U F) e : ℝ)-(termValue (S P F) e : ℝ) = f*gap := by
    rw [scale U le_rfl,scale P hle]
    simp only [U,eval_mul,gap]
    ring
  have order : termValue (S P F) e ≤ termValue (S U F) e := by
    have h : 0 ≤ (termValue (S U F) e : ℝ)-(termValue (S P F) e : ℝ) := by
      rw [gev]
      exact mul_nonneg hf.le source.1
    exact Nat.cast_le.mp (sub_nonneg.mp h)
  have den : B = p*f := by
    simp only [B,denominator,eval_mul,Nat.cast_mul,p,f,F]
  have low : lo = p*(f*gap) := by
    simp only [lo,lowerNumerator,eval_mul,Nat.cast_mul,eval_monus]
    change p*((termValue (S U F) e-termValue (S P F) e : ℕ) : ℝ) = _
    rw [Nat.cast_sub order,gev]
  have high : hi = lo+f := by simp only [hi,upperNumerator,lo,f,F,eval_add,Nat.cast_add]
  have lower : lo/B = gap := by rw [den,low]; field_simp [hp.ne',hf.ne']
  have upper : hi/B = gap+1/p := by rw [den,high,low]; field_simp [hp.ne',hf.ne']
  have target : Real.log (termValue N e) = d := congrArg Real.log (read_chargeArgument q J e)
  refine ⟨den.symm ▸ mul_pos hp hf, ?_, ?_, ?_⟩
  · rw [lower,← target]
    exact source.2.1
  · rw [upper,← target]
    linarith only [source.2.2]
  · rw [upper,lower]
    ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReportCharge
