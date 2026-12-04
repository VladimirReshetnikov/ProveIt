import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RatioEndpoint
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicChebyshev

/-!
# Harmonic numerators at the exact dyadic prime-log weights

The harmonic numerator with common denominator F is the difference
S(Mx,F) − S(M,F). This is the arithmetic weight used in the harmonic
Chebyshev estimates. Its decomposition under multiplication is exact if
the second contribution uses mesh Ma. LogRefinement bounds the change
from Ma to the original mesh M, once F is factorial and its horizon is
large enough. A bounded induction compares the harmonic numerator at x^D
with D copies of the numerator at x.

Monotonicity then compares the harmonic and exact dyadic prime weights
using the same numerator for log two. The final theorem chooses a single
mesh and factorial denominator for all positive indices up to a cutoff.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono harmonic_log_mul_bounds wt_at)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus num)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The numerator of the harmonic logarithm with mesh M and denominator F. -/
abbrev harmonicLogNumerator (M x F : PTm k) : PTm k := monus (S (M * x) F) (S M F)

private theorem harmonic_log_expand (M x F : PTm k) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] S (M * x) F ≐ S M F + harmonicLogNumerator M x F :=
  eq_add_of_le (S_mono F (le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hx)))

/-- The harmonic logarithm numerator is monotone in its argument. -/
theorem harmonic_log_numerator_mono {M x y F : PTm k} (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (harmonicLogNumerator M x F) (harmonicLogNumerator M y F) :=
  Order.monus_le_of_le_add
    (le_trans (S_mono F (mul_le_mul_left M h)) (Common.le_add_monus (S (M * y) F) (S M F)))

/-- Exact telescoping for one multiplication, with the mesh of the second
factor scaled by the first factor. -/
theorem harmonic_log_numerator_telescope (M a b F : PTm k)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] harmonicLogNumerator M (a * b) F ≐
      harmonicLogNumerator M a F + harmonicLogNumerator (M * a) b F := by
  have endpt := congrAp2 (sumF hB) (mul_assoc (Γ := Γ) M a b).eqSymm (.eqRefl F)
  exact Common.monus_of_eq
    (endpt.eqTrans ((harmonic_log_expand (M * a) b F hb).eqTrans
      ((congrAdd (harmonic_log_expand M a F ha) (.eqRefl _)).eqTrans (add_assoc _ _ _))))

/-- The integer weight in the Chebyshev development is this same numerator. -/
theorem harmonic_log_numerator_read_weight (M p F : PTm k) :
    Γ ⊢[PRAAx] inst2 AnalyticNumberTheory.HarmonicChebyshev.wt p (pairT M F) ≐
      harmonicLogNumerator M p F :=
  wt_at p M F

/-- LogRefinement's existing product estimate expressed as a comparison
of the actual harmonic numerators. -/
theorem harmonic_log_numerator_mul_bounds {M a b L : PTm k}
    (hM : Γ ⊢[PRAAx] le one M) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hL : Γ ⊢[PRAAx] le (M * (a * b)) L) :
    let F := fact L
    Γ ⊢[PRAAx]
      le (harmonicLogNumerator M a F + harmonicLogNumerator M b F) (harmonicLogNumerator M (a * b) F) ⋏
      le (harmonicLogNumerator M (a * b) F)
        (harmonicLogNumerator M a F + harmonicLogNumerator M b F + quo F M) := by
  let F := fact L
  let z := S M F
  have bounds := harmonic_log_mul_bounds (Common.pos_of_one_le hM)
    (Common.pos_of_one_le ha) (Common.pos_of_one_le hb) hL
  have aRead := harmonic_log_expand M a F ha
  have bRead := harmonic_log_expand M b F hb
  have productRead := harmonic_log_expand M (a * b) F (Common.one_le_mul a b ha hb)
  have tab : Γ ⊢[PRAAx] S (M * a) F + S (M * b) F ≐
      (harmonicLogNumerator M a F + harmonicLogNumerator M b F) + (z + z) :=
    (congrAdd aRead bRead).eqTrans (by dsimp only [z]; ipra_ring)
  have product : Γ ⊢[PRAAx] S (M * (a * b)) F + z ≐
      harmonicLogNumerator M (a * b) F + (z + z) :=
    (congrAdd productRead (.eqRefl z)).eqTrans (by dsimp only [z]; ipra_ring)
  have upper : Γ ⊢[PRAAx] S (M * a) F + S (M * b) F + quo F M ≐
      (harmonicLogNumerator M a F + harmonicLogNumerator M b F + quo F M) + (z + z) :=
    (congrAdd tab (.eqRefl _)).eqTrans (by ipra_ring)
  exact .andI (le_of_add_le_add_right (le_congr tab product bounds.andE₁))
    (le_of_add_le_add_right (le_congr product upper bounds.andE₂))


private theorem harmonic_log_numerator_pow_zero (M x F : PTm k) :
    Γ ⊢[PRAAx] harmonicLogNumerator M (pw x zero) F ≐ zero :=
  (congrMonus (congrAp2 (sumF hB)
    ((congrMul (.eqRefl M) (pw_zero x)).eqTrans (Common.mul_one_right M)) (.eqRefl F))
    (.eqRefl (S M F))).eqTrans (monus_self _)

private theorem harmonic_log_numerator_pow_step {M x j L : PTm k}
    (hM : Γ ⊢[PRAAx] le one M) (hx : Γ ⊢[PRAAx] le one x)
    (hL : Γ ⊢[PRAAx] le (M * pw x (succ j)) L)
    (ih : let F := fact L
      let b := harmonicLogNumerator M x F
      let g := harmonicLogNumerator M (pw x j) F
      Γ ⊢[PRAAx] le (j * b) g ⋏ le g (j * (b + quo F M))) :
    let F := fact L
    let b := harmonicLogNumerator M x F
    let g := harmonicLogNumerator M (pw x (succ j)) F
    Γ ⊢[PRAAx] le (succ j * b) g ⋏ le g (succ j * (b + quo F M)) := by
  let F := fact L
  let b := harmonicLogNumerator M x F
  let g := harmonicLogNumerator M (pw x j) F
  let next := harmonicLogNumerator M (pw x j * x) F
  have atPower := congrMul (Prf.eqRefl (Γ := Γ) M) (pw_succ x j)
  have e : Γ ⊢[PRAAx] harmonicLogNumerator M (pw x (succ j)) F ≐ next :=
    congrMonus (congrAp2 (sumF hB) atPower (.eqRefl F)) (.eqRefl (S M F))
  have step := harmonic_log_numerator_mul_bounds hM (pw_one_le hx j) hx
    (le_congr atPower (.eqRefl _) hL)
  refine .andI (le_congr (succ_mul _ _).eqSymm e.eqSymm
    (le_trans (add_le_add_right b ih.andE₁) step.andE₁)) ?_
  have upper : Γ ⊢[PRAAx] le next (g + (b + quo F M)) :=
    le_congr (.eqRefl _) (add_assoc _ _ _) step.andE₂
  exact le_congr e.eqSymm (succ_mul _ _).eqSymm
    (le_trans upper (add_le_add_right (b + quo F M) ih.andE₂))

/-- Compare the harmonic numerator at x^D with D copies of the numerator
at x. The entire computation uses one denominator, the factorial of a
horizon containing M·x^D. -/
theorem harmonic_log_numerator_pow_bounds {M x D L : PTm k}
    (hM : Γ ⊢[PRAAx] le one M) (hx : Γ ⊢[PRAAx] le one x)
    (hL : Γ ⊢[PRAAx] le (M * pw x D) L) :
    let F := fact L
    let b := harmonicLogNumerator M x F
    let g := harmonicLogNumerator M (pw x D) F
    Γ ⊢[PRAAx] le (D * b) g ⋏ le g (D * (b + quo F M)) := by
  let Ms := Syn.shift M
  let xs := Syn.shift x
  let F := Syn.shift (fact L)
  let B := harmonicLogNumerator Ms xs F
  let A (i : PTm (k + 1)) := harmonicLogNumerator Ms (pw xs i) F
  let P : Fm PTm (k + 1) :=
    le (var 0 * B) (A (var 0)) ⋏ le (A (var 0)) (var 0 * (B + quo F Ms))
  suffices hP : Γ ⊢[PRAAx] P.subst (Syn.inst D) by
    simpa only [P, A, B, Ms, xs, F, harmonicLogNumerator, pw, quo, Fm.subst_and, subst_le, subst_ap2,
      PTm.subst_monus, PTm.subst_mul, PTm.subst_add, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hP
  refine qfIndUpTo (P := P) D ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
  · simp only [P, A, B, Ms, xs, F, harmonicLogNumerator, pw, quo, Fm.subst_and, subst_le, subst_ap2,
      PTm.subst_monus, PTm.subst_mul, PTm.subst_add, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact .andI (le_congr (zero_mul _).eqSymm (harmonic_log_numerator_pow_zero M x _).eqSymm (le_refl zero))
      (le_congr (harmonic_log_numerator_pow_zero M x _).eqSymm (zero_mul _).eqSymm (le_refl zero))
  · simp only [P, A, B, Ms, xs, F, harmonicLogNumerator, pw, quo, Fm.subst_and, subst_le, subst_ap2,
      PTm.subst_monus, PTm.subst_mul, PTm.subst_add, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (Syn.shift D) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have hxShift : Δ ⊢[PRAAx] le one (Syn.shift x) := (Order.shift_one_le hx).wk.wk
    have hMShift : Δ ⊢[PRAAx] le one (Syn.shift M) := (Order.shift_one_le hM).wk.wk
    have hLShift : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift M * pw (Syn.shift x) (Syn.shift D)) (Syn.shift L) := by
      simpa only [Syn.shift, PTm.subst_mul, pw, subst_ap2] using Order.shift_le hL
    have next := le_trans
      (mul_le_mul_left (Syn.shift M) (pw_le_pw_exp hxShift Prf.hyp0)) hLShift.wk.wk
    have factShift : Syn.shift (fact L) = fact (Syn.shift L) := by
      simp only [Syn.shift, fact, subst_ap2, ConciseIPRA.PTm.subst_zero]
    simp only [P, A, B, Ms, xs, F, factShift] at ih
    simpa only [← factShift] using harmonic_log_numerator_pow_step (Γ := Δ) hMShift hxShift next ih

/-- Relate the exact dyadic floor weight blog(x^D) to the harmonic numerator
at x. Both inequalities use the same harmonic log of two and common
factorial denominator. The horizon M·2^(1+blog(x^D)) covers every invocation
of the harmonic refinement theorem. -/
theorem harmonic_dyadic_floor_bounds {M x D L : PTm k}
    (hM : Γ ⊢[PRAAx] le one M) (hx : Γ ⊢[PRAAx] le one x)
    (hL : Γ ⊢[PRAAx] le (M * pw (num 2) (succ (blog (pw x D)))) L) :
    let F := fact L
    let b := blog (pw x D)
    let e := quo F M
    let lx := harmonicLogNumerator M x F
    let l2 := harmonicLogNumerator M (num 2) F
    Γ ⊢[PRAAx] le (b * l2) (D * (lx + e)) ⋏ le (D * lx) (succ b * (l2 + e)) := by
  let b := blog (pw x D)
  have lo : Γ ⊢[PRAAx] le (pw (num 2) b) (pw x D) :=
    blog_le_of_succ (Common.pos_of_one_le (pw_one_le hx D))
  have hi : Γ ⊢[PRAAx] le (pw x D) (pw (num 2) (succ b)) := le_of_lt (lt_blog_all (pw x D))
  have hxL := le_trans (mul_le_mul_left M hi) hL
  have h2L := le_trans (mul_le_mul_left M lo) hxL
  have xPowers := harmonic_log_numerator_pow_bounds hM hx hxL
  have lowPowers := harmonic_log_numerator_pow_bounds hM le_one_two h2L
  have highPowers := harmonic_log_numerator_pow_bounds hM le_one_two hL
  exact .andI (le_trans lowPowers.andE₁ (le_trans (harmonic_log_numerator_mono lo) xPowers.andE₂))
    (le_trans xPowers.andE₁ (le_trans (harmonic_log_numerator_mono hi) highPowers.andE₂))


/-- The harmonic numerator for two is between half and all of the common
denominator, with exact integer inequalities. -/
theorem harmonic_dyadic_unit_bounds {M L : PTm k}
    (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M * num 2) L) :
    let F := fact L
    let unit := harmonicLogNumerator M (num 2) F
    Γ ⊢[PRAAx] le F (num 2 * unit) ⋏ le unit F := by
  let F := fact L
  let K := M * num 2
  have eq : Γ ⊢[PRAAx] K ≐ M + M := by dsimp only [K]; ipra_ring
  have read := congrAp2 (sumF hB) eq.eqSymm (.eqRefl F)
  have expansion := harmonic_log_expand (Γ := Γ) M (num 2) F le_one_two
  have pos := Common.pos_of_one_le (Common.one_le_mul M (num 2) hM le_one_two)
  have divides := dvd_congr_left pos.eqSymm
    (AnalyticNumberTheory.Primes.dvd_fact (le_congr pos (.eqRefl _) hL))
  have lower := AnalyticNumberTheory.Harmonic.tail_lower F
    (le_congr eq (.eqRefl _) (le_refl K))
  have lower' := le_of_add_le_add_right
    (le_congr (add_comm _ _) (read.eqTrans (expansion.eqTrans (add_comm _ _))) lower)
  have denominator := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.eq_of_dvd' pos divides
  have lhs : Γ ⊢[PRAAx] num 2 * (M * quo F K) ≐ F :=
    (by dsimp only [K]; ipra_ring : _ ⊢[PRAAx] num 2 * (M * quo F K) ≐ K * quo F K).eqTrans
      denominator.eqSymm
  exact .andI (le_congr lhs (.eqRefl _) (mul_le_mul_left (num 2) lower'))
    (Order.monus_le_of_le_add
      (le_congr read (.eqRefl _) (AnalyticNumberTheory.HarmonicUpper.double_upper M F)))

private theorem harmonic_dyadic_error_le_unit {M F c unit : PTm k}
    (hM : Γ ⊢[PRAAx] le one M)
    (hc : Γ ⊢[PRAAx] le (num 2 * c) M)
    (hu : Γ ⊢[PRAAx] le F (num 2 * unit)) :
    Γ ⊢[PRAAx] le (c * quo F M) unit := by
  have mul := le_trans (mul_le_mul_right (quo F M) hc) (Division.mul_quo_le (Common.pos_of_one_le hM))
  exact mul_le_cancel_at (Common.pos_of_one_le le_one_two)
    (le_trans (le_congr (mul_assoc _ _ _) (.eqRefl _) mul) hu)

/-- With a sufficiently fine mesh each refinement error fits in one harmonic
dyadic unit. This is an integer comparison with the exact floor weight and
the exact harmonic weight, using the same factorial denominator throughout. -/
theorem harmonic_dyadic_floor_mesh_bounds {M x D L : PTm k}
    (hM : Γ ⊢[PRAAx] le one M) (hx : Γ ⊢[PRAAx] le one x)
    (hD : Γ ⊢[PRAAx] le (num 2 * D) M)
    (hB : Γ ⊢[PRAAx] le (num 2 * succ (blog (pw x D))) M)
    (hL : Γ ⊢[PRAAx] le (M * pw (num 2) (succ (blog (pw x D)))) L) :
    let F := fact L
    let b := blog (pw x D)
    let lx := harmonicLogNumerator M x F
    let l2 := harmonicLogNumerator M (num 2) F
    Γ ⊢[PRAAx] le (b * l2) (D * lx + l2) ⋏ le (D * lx) (succ (succ b) * l2) := by
  let b := blog (pw x D)
  let F := fact L
  let lx := harmonicLogNumerator M x F
  let l2 := harmonicLogNumerator M (num 2) F
  have range : Γ ⊢[PRAAx] le (num 2) (pw (num 2) (succ b)) :=
    le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp le_one_two (Common.one_le_succ b))
  have unit := (harmonic_dyadic_unit_bounds hM (le_trans (mul_le_mul_left M range) hL)).andE₁
  have h1 := harmonic_dyadic_error_le_unit hM hD unit
  have h2 := harmonic_dyadic_error_le_unit hM hB unit
  have bnd := harmonic_dyadic_floor_bounds hM hx hL
  refine .andI (le_trans bnd.andE₁ (le_congr (mul_add D lx _).eqSymm (.eqRefl _)
    (add_le_add_left (D * lx) h1))) ?_
  exact le_trans bnd.andE₂ (le_congr (mul_add (succ b) l2 _).eqSymm (succ_mul (succ b) l2).eqSymm
    (add_le_add_left (succ b * l2) h2))


/-- Common mesh for comparing the dyadic and harmonic weights of all indices
up to X at precision D. -/
abbrev harmonicDyadicMesh (X D : PTm k) : PTm k := num 2 * (D + succ (blog (pw X D)))

/-- A single factorial horizon for the finite comparison at X. -/
abbrev harmonicDyadicHorizon (X D : PTm k) : PTm k :=
  harmonicDyadicMesh X D * pw (num 2) (succ (blog (pw X D)))

/-- The same explicit mesh and denominator work for every positive index below
the cutoff, so the estimates can be summed with the literal prime exponents. -/
theorem harmonic_dyadic_floor_at_cutoff {x X D : PTm k}
    (hx : Γ ⊢[PRAAx] le one x) (hX : Γ ⊢[PRAAx] le x X) :
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    let b := blog (pw x D)
    let lx := harmonicLogNumerator M x F
    let l2 := harmonicLogNumerator M (num 2) F
    Γ ⊢[PRAAx] le (b * l2) (D * lx + l2) ⋏ le (D * lx) (succ (succ b) * l2) := by
  let B := succ (blog (pw X D))
  let M := harmonicDyadicMesh X D
  have hb : Γ ⊢[PRAAx] le (succ (blog (pw x D))) B :=
    Order.succ_le_succ (blog_mono (pw_le_pw D hX))
  have hM : Γ ⊢[PRAAx] le one M :=
    Common.one_le_two_mul _ (le_trans (Common.one_le_succ _) (le_add_left B D))
  exact harmonic_dyadic_floor_mesh_bounds hM hx (mul_le_mul_left _ (le_add_right D B))
    (mul_le_mul_left _ (le_trans hb (le_add_left B D)))
    (mul_le_mul_left M (pw_le_pw_exp le_one_two hb))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
