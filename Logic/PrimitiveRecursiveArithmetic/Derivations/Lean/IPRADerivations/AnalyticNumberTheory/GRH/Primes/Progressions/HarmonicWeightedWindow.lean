import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicDyadic
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.WeightedWindow

/-!
# Harmonic weights for the literal GRH exponent table

The finite harmonic table uses the same prime test, prime-power cutoff and
compiled root degrees as the dyadic table. The two tables share the uniform
harmonic mesh and factorial horizon from HarmonicDyadic.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem scaled_sum_bounds {a b : String} {ac bc : List String}
    (left : E (a :: ac)) (right : E (b :: bc))
    (u : Fin ac.length → PTm k) (v : Fin bc.length → PTm k) (N S T C D : PTm k)
    (h : let l := Syn.shift S * bodyAt left (var 0) (fun i => Syn.shift (u i))
      let r := Syn.shift T * bodyAt right (var 0) (fun i => Syn.shift (v i))
      (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
        le l (r + Syn.shift C) ⋏ le r (l + Syn.shift D)) :
    let l := S * aggAt .total left N u
    let r := T * aggAt .total right N v
    Γ ⊢[PRAAx] le l (r + N * C) ⋏ le r (l + N * D) := by
  let us : Fin ac.length → PTm (k + 1) := fun i => Syn.shift (u i)
  let vs : Fin bc.length → PTm (k + 1) := fun i => Syn.shift (v i)
  let l (x : PTm (k + 1)) := Syn.shift S * aggAt .total left x us
  let r (x : PTm (k + 1)) := Syn.shift T * aggAt .total right x vs
  let P : Fm PTm (k + 1) :=
    le (l (var 0)) (r (var 0) + var 0 * Syn.shift C) ⋏
      le (r (var 0)) (l (var 0) + var 0 * Syn.shift D)
  suffices hP : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, l, r, us, vs, Fm.subst_and, subst_le, PTm.subst_mul, PTm.subst_add,
      subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hP
  refine qfIndUpTo (P := P) N ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
  · simp only [P, l, r, us, vs, Fm.subst_and, subst_le, PTm.subst_mul, PTm.subst_add,
      subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have eL := (congrMul (Prf.eqRefl (Γ := Γ) S) (agg_zero_total left u)).eqTrans (mul_zero _)
    have eR := (congrMul (Prf.eqRefl (Γ := Γ) T) (agg_zero_total right v)).eqTrans (mul_zero _)
    exact .andI
      (le_congr eL.eqSymm ((congrAdd eR (zero_mul _)).eqTrans (add_zero _)).eqSymm (le_refl zero))
      (le_congr eR.eqSymm ((congrAdd eL (zero_mul _)).eqTrans (add_zero _)).eqSymm (le_refl zero))
  · simp only [P, l, r, us, vs, Fm.subst_and, subst_le, PTm.subst_mul, PTm.subst_add,
      subst_aggAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have cur := h.weaken (List.cons_subset_cons _ (List.subset_cons_self P _))
    have eL := (congrMul (Prf.eqRefl (Γ := Δ) (Syn.shift S)) (agg_sum_succ left (var 0) us)).eqTrans
      (mul_add _ _ _)
    have eR := (congrMul (Prf.eqRefl (Γ := Δ) (Syn.shift T)) (agg_sum_succ right (var 0) vs)).eqTrans
      (mul_add _ _ _)
    have push {L L' R R' a b c : PTm (k + 1)}
        (el : Δ ⊢[PRAAx] L' ≐ L + a) (er : Δ ⊢[PRAAx] R' ≐ R + b)
        (hi : Δ ⊢[PRAAx] le L (R + var 0 * c)) (atIndex : Δ ⊢[PRAAx] le a (b + c)) :
        Δ ⊢[PRAAx] le L' (R' + succ (var 0) * c) :=
      le_congr el.eqSymm
        ((by ipra_ring : Δ ⊢[PRAAx] (R + var 0 * c) + (b + c) ≐ (R + b) + (var 0 * c + c)).eqTrans
          (congrAdd er.eqSymm (succ_mul _ _).eqSymm))
        (Common.add_le_add hi atIndex)
    exact .andI (push eL eR ih.andE₁ cur.andE₁) (push eR eL ih.andE₂ cur.andE₂)

private abbrev harmonicWeightContext := ["p", "M", "F", "d", "H", "u", "v", "x"]

private abbrev harmonicExponent (weight : E ["p", "d", "H", "u", "v", "x"]) :
    E harmonicWeightContext :=
  call (program ["p", "d", "H", "u", "v", "x"] weight)
    [v "p", v "d", v "H", v "u", v "v", v "x"]

/-- Apply a selected exponent table to the harmonic numerator at each prime index. -/
abbrev harmonicWeightedBody (weight : E ["p", "d", "H", "u", "v", "x"]) : E harmonicWeightContext :=
  harmonicExponent weight * (call (sumF hB) [v "M" * v "p", v "F"] -
    call (sumF hB) [v "M", v "F"])

/-- The original compiled total exponent times the harmonic numerator at p. -/
abbrev harmonicPrimeWeight : E harmonicWeightContext := harmonicWeightedBody outerWeightExponent

private abbrev harmonicEnv (M F : PTm k) (w : Fin 5 → PTm k) : Fin 7 → PTm k :=
  Fin.cases M (Fin.cases F w)

/-- Environment shared by both the full harmonic table and its layer tables. -/
abbrev harmonicLayerEnv (M F : PTm k) (w : Fin 5 → PTm k) : Fin 7 → PTm k :=
  harmonicEnv M F w

/-- Exact readback of the selected exponent times the harmonic numerator. -/
theorem read_harmonic_weighted_body (weight : E ["p", "d", "H", "u", "v", "x"])
    (p M F : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt (harmonicWeightedBody weight) p (harmonicEnv M F w) ≐
      bodyAt weight p w * harmonicLogNumerator M p F := by
  let env : Fin 8 → PTm k := Fin.cases p (harmonicEnv M F w)
  let g := program ["p", "d", "H", "u", "v", "x"] weight
  have args : six p (w 0) (w 1) (w 2) (w 3) (w 4) = Fin.cases p w := by
    funext i
    fin_cases i <;> rfl
  have read : Reads (Γ := Γ) (harmonicExponent weight) env (app g (six p (w 0) (w 1) (w 2) (w 3) (w 4))) :=
    readCall6 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
  have eq : app g (six p (w 0) (w 1) (w 2) (w 3) (w 4)) = bodyAt weight p w :=
    congrArg (fun a => app g a) args
  exact readMul (eq ▸ read)
    (readSub (readCall2 _ (readMul (readVar _ _) (readVar _ _)) (readVar _ _))
      (readCall2 _ (readVar _ _) (readVar _ _)))

/-- The full harmonic table uses exactly the same exponent as the literal dyadic table. -/
theorem read_harmonic_prime_weight (p M F : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt harmonicPrimeWeight p (harmonicEnv M F w) ≐
      bodyAt outerWeightExponent p w * harmonicLogNumerator M p F :=
  read_harmonic_weighted_body outerWeightExponent p M F w

/-- The harmonic table sum at the literal inputs and the chosen common mesh. -/
abbrev primeWeightHarmonic (M F : PTm k) (w : Fin 5 → PTm k) : PTm k :=
  aggAt .total harmonicPrimeWeight (w 4 + num 1) (harmonicEnv M F w)


private theorem harmonic_point_bounds (p D m y X : PTm k) (hp : Γ ⊢[PRAAx] le p X) :
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    let U := harmonicLogNumerator M (num 2) F
    let w := five m zero zero (succ zero) y
    let l := bodyAt lowerPrimeWeight p (Fin.cases D w)
    let h := bodyAt harmonicPrimeWeight p (harmonicEnv M F w)
    let E := m * blog y
    Γ ⊢[PRAAx] le (U * l) (D * h + U * E) ⋏ le (D * h) (U * l + num 2 * U * E) := by
  let M := harmonicDyadicMesh X D
  let F := fact (harmonicDyadicHorizon X D)
  let U := harmonicLogNumerator M (num 2) F
  let w := five m zero zero (succ zero) y
  let l := bodyAt lowerPrimeWeight p (Fin.cases D w)
  let h := bodyAt harmonicPrimeWeight p (harmonicEnv M F w)
  let E := m * blog y
  let e := bodyAt outerWeightExponent p w
  let b := blog (pw p D)
  let n := harmonicLogNumerator M p F
  have readL : Γ ⊢[PRAAx] l ≐ e * b := read_lower_prime_weight p D w
  have readH : Γ ⊢[PRAAx] h ≐ e * n := read_harmonic_prime_weight p M F w
  have weighted : Γ ⊢[PRAAx]
      le (e * (b * U)) (e * (D * n + U)) ⋏ le (e * (D * n)) (e * (succ (succ b) * U)) := by
    refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
    · have ez : ((ap1 primeCode p ≐ zero) :: Γ) ⊢[PRAAx] e ≐ zero :=
        outer_weight_exponent_nonprime p w Prf.hyp0
      have z (a : PTm k) : ((ap1 primeCode p ≐ zero) :: Γ) ⊢[PRAAx] e * a ≐ zero :=
        mul_eq_zero_of_left ez
      exact .andI (le_congr (z _).eqSymm (z _).eqSymm (le_refl zero))
        (le_congr (z _).eqSymm (z _).eqSymm (le_refl zero))
    · have good : ((ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ) ⊢[PRAAx]
          le (succ zero) p := le_trans le_one_two (test_facts (Common.one_le_of_pos Prf.hyp0)).andE₁
      have h0 := harmonic_dyadic_floor_at_cutoff (D := D) good hp.wk
      exact .andI (mul_le_mul_left e h0.andE₁) (mul_le_mul_left e h0.andE₂)
  have cost : Γ ⊢[PRAAx] le e E := outer_weight_exponent_le p m y
  have ml : Γ ⊢[PRAAx] U * l ≐ e * (b * U) :=
    (congrMul (.eqRefl U) readL).eqTrans (by ipra_ring)
  have mh : Γ ⊢[PRAAx] D * h ≐ e * (D * n) :=
    (congrMul (.eqRefl D) readH).eqTrans (by ipra_ring)
  have bound₁ : Γ ⊢[PRAAx] e * (D * n + U) ≐ D * h + U * e :=
    (by ipra_ring : _ ⊢[PRAAx] e * (D * n + U) ≐ D * (e * n) + U * e).eqTrans
      (congrAdd (congrMul (.eqRefl D) readH.eqSymm) (.eqRefl _))
  have bound₂ : Γ ⊢[PRAAx] e * (succ (succ b) * U) ≐ U * l + num 2 * U * e :=
    (by ipra_ring : _ ⊢[PRAAx] e * (succ (succ b) * U) ≐ U * (e * b) + num 2 * U * e).eqTrans
      (congrAdd (congrMul (.eqRefl U) readL.eqSymm) (.eqRefl _))
  exact .andI
    (le_trans (le_congr ml.eqSymm bound₁ weighted.andE₁) (add_le_add_left _ (mul_le_mul_left U cost)))
    (le_trans (le_congr mh.eqSymm bound₂ weighted.andE₂) (add_le_add_left _ (mul_le_mul_left _ cost)))

private theorem shift_weight_envs (D M F m y : PTm k) :
    let w := five m zero zero (succ zero) y
    let ws := five (Syn.shift m) zero zero (succ zero) (Syn.shift y)
    (fun i : Fin 6 => Syn.shift (Fin.cases D w i)) =
      (Fin.cases (Syn.shift D) ws : Fin 6 → PTm (k + 1)) ∧
    (fun i : Fin 7 => Syn.shift (harmonicEnv M F w i)) =
      harmonicEnv (Syn.shift M) (Syn.shift F) ws := by
  dsimp only
  constructor <;> funext i <;> fin_cases i <;> first
    | rfl
    | change Syn.shift (zero : PTm k) = zero; simp [Syn.shift]
    | change Syn.shift (succ (zero : PTm k)) = succ zero; simp [Syn.shift]

/-- Summing the exact prime-by-prime comparison gives both enclosures for
the literal tables at any cutoff y no larger than the common cutoff X. -/
theorem harmonic_dyadic_weight_sums (D m y X : PTm k) (hy : Γ ⊢[PRAAx] le y X) :
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    let U := harmonicLogNumerator M (num 2) F
    let w := five m zero zero (succ zero) y
    let l := primeWeightLower D w
    let h := primeWeightHarmonic M F w
    let E := weightRoundingCost m y
    Γ ⊢[PRAAx] le (U * l) (D * h + U * E) ⋏ le (D * h) (U * l + num 2 * U * E) := by
  let M := harmonicDyadicMesh X D
  let F := fact (harmonicDyadicHorizon X D)
  let U := harmonicLogNumerator M (num 2) F
  let w := five m zero zero (succ zero) y
  let N := y + num 1
  let C := m * blog y
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have bound : Δ ⊢[PRAAx] le (var 0) (Syn.shift X) := by
    have h0 : Δ ⊢[PRAAx] le (succ (var 0)) (Syn.shift y + num 1) := by
      have shape : Syn.shift N = Syn.shift y + num 1 := by
        simp only [N, Syn.shift, PTm.subst_add, PTm.subst_num]
      simpa only [Δ, shape, lt] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N))
    exact le_trans (le_of_add_le_add_right (le_congr (succ_eq_add_one _) (.eqRefl _) h0))
      (Order.shift_le hy).wk
  have shifted := shift_weight_envs D M F m y
  have point := harmonic_point_bounds (var 0) (Syn.shift D) (Syn.shift m) (Syn.shift y) (Syn.shift X) bound
  have scales :
      Syn.shift (harmonicDyadicMesh X D) = harmonicDyadicMesh (Syn.shift X) (Syn.shift D) ∧
      Syn.shift (fact (harmonicDyadicHorizon X D)) =
        fact (harmonicDyadicHorizon (Syn.shift X) (Syn.shift D)) := by
    constructor <;> simp only [harmonicDyadicMesh, harmonicDyadicHorizon, Syn.shift, fact, pw, blog,
      subst_ap1, subst_ap2, PTm.subst_num, PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
  have shiftU : Syn.shift U =
      harmonicLogNumerator (Syn.shift M) (num 2) (Syn.shift F) := by
    simp only [U, Syn.shift, harmonicLogNumerator, PTm.subst_monus, PTm.subst_mul,
      subst_ap2, PTm.subst_num]
  have shiftC : Syn.shift C = Syn.shift m * blog (Syn.shift y) := by
    simp only [C, Syn.shift, PTm.subst_mul, blog, subst_ap1]
  have bounds := scaled_sum_bounds (Γ := Γ) lowerPrimeWeight harmonicPrimeWeight
    (Fin.cases D w) (harmonicEnv M F w) N U D (U * C) (num 2 * U * C) (by
      erw [shifted.1, shifted.2]
      simp only [show Syn.shift (U * C) = Syn.shift U * Syn.shift C from PTm.subst_mul _ _ _,
        show Syn.shift (num 2 * U * C) = num 2 * Syn.shift U * Syn.shift C from
          by simp only [Syn.shift, PTm.subst_mul, PTm.subst_num],
        shiftU, shiftC, M, F, scales.1, scales.2]
      exact point)
  have lhs₁ : Γ ⊢[PRAAx] N * (U * C) ≐ U * weightRoundingCost m y := by
    dsimp only [N, C, weightRoundingCost]
    ipra_ring
  have lhs₂ : Γ ⊢[PRAAx] N * (num 2 * U * C) ≐ num 2 * U * weightRoundingCost m y := by
    dsimp only [N, C, weightRoundingCost]
    ipra_ring
  exact .andI (le_congr (.eqRefl _) (congrAdd (.eqRefl _) lhs₁) bounds.andE₁)
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) lhs₂) bounds.andE₂)


private theorem harmonic_unit_positive (X D : PTm k) :
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    Γ ⊢[PRAAx] le one (harmonicLogNumerator M (num 2) F) := by
  let B := succ (blog (pw X D))
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let F := fact L
  let U := harmonicLogNumerator M (num 2) F
  have hM : Γ ⊢[PRAAx] le one M :=
    Common.one_le_two_mul _ (le_trans (Common.one_le_succ _) (le_add_left B D))
  have hB : Γ ⊢[PRAAx] le (num 2) (pw (num 2) B) :=
    le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp le_one_two (Common.one_le_succ _))
  have half := (harmonic_dyadic_unit_bounds hM (mul_le_mul_left M hB)).andE₁
  have pos : Γ ⊢[PRAAx] le one F :=
    Common.one_le_of_pos (AnalyticNumberTheory.Primes.fact_pos L)
  refine .orE (zero_or_succ U) ?_ (Common.one_le_of_pos Prf.hyp0)
  have bad := le_congr (.eqRefl _) (mul_eq_zero_of_right Prf.hyp0) half.wk
  exact le_lt_absurd _ (le_trans pos.wk bad) (zero_lt_succ zero)

private abbrev harmonicLowArgs (d t : PTm k) : Fin 5 → PTm k :=
  five (degreeTm d) zero zero (succ zero) (cutoffTm t)

private abbrev harmonicHighArgs (d t : PTm k) : Fin 5 → PTm k :=
  five (degreeTm d) zero zero (succ zero) (num 2 * cutoffTm t)

/-- The signed harmonic comparisons at the common mesh for both cutoffs.
The unit in the allowance is the harmonic numerator for log two. -/
abbrev harmonicWeightGap (Q d t : PTm k) : Fm PTm k :=
  let D := windowWeightPrecision d t
  let X := num 2 * cutoffTm t
  let M := harmonicDyadicMesh X D
  let F := fact (harmonicDyadicHorizon X D)
  let U := harmonicLogNumerator M (num 2) F
  let A := primeWeightHarmonic M F (harmonicLowArgs d t)
  let B := primeWeightHarmonic M F (harmonicHighArgs d t)
  le B (A + A + Q * U) ⋏ le (A + A) (B + Q * U)

private theorem harmonic_gaps_transfer {D U a b A B e E Q : PTm k}
    (pos : Γ ⊢[PRAAx] le one U)
    (lo : Γ ⊢[PRAAx] le (U * a) (D * A + U * e) ⋏ le (D * A) (U * a + num 2 * U * e))
    (hi : Γ ⊢[PRAAx] le (U * b) (D * B + U * E) ⋏ le (D * B) (U * b + num 2 * U * E))
    (hf : Γ ⊢[PRAAx] le B (A + A + Q * U)) (hb : Γ ⊢[PRAAx] le (A + A) (B + Q * U))
    (c₁ : Γ ⊢[PRAAx] le (E + num 4 * e) (num 2 * D))
    (c₂ : Γ ⊢[PRAAx] le (num 2 * e + num 2 * E) (num 2 * D)) :
    Γ ⊢[PRAAx] le b (a + a + (Q + num 2) * D) ⋏ le (a + a) (b + (Q + num 2) * D) := by
  have l₁ := lo.andE₁
  have l₂ := lo.andE₂
  have h₁ := hi.andE₁
  have h₂ := hi.andE₂
  refine .andI (mul_le_cancel_at (Common.pos_of_one_le pos) ?_)
    (mul_le_cancel_at (Common.pos_of_one_le pos) ?_)
  · ipra_le sl h₁ + 𝔞 D * sl hf + 2 * sl l₂ + 𝔞 U * sl c₁
  · ipra_le 2 * sl l₁ + 𝔞 D * sl hb + sl h₂ + 𝔞 U * sl c₂

/-- Two units pay for the harmonic-to-dyadic transfer at the explicit
precision. The output consists of the exact lower dyadic table estimates. -/
theorem lower_weight_gap_of_harmonic_weight_gap (Q d t : PTm k)
    (h : Γ ⊢[PRAAx] harmonicWeightGap Q d t) :
    Γ ⊢[PRAAx] lowerWeightGap (Q + num 2) d t := by
  let D := windowWeightPrecision d t
  let m := degreeTm d
  let n := cutoffTm t
  let X := num 2 * n
  let e := weightRoundingCost m n
  let E := weightRoundingCost m X
  have range : Γ ⊢[PRAAx] le n X := by
    dsimp only [X]
    ipra_le 𝔞 n
  have lo := harmonic_dyadic_weight_sums D m n X range
  have hi := harmonic_dyadic_weight_sums (Γ := Γ) D m X X (le_refl X)
  have eD : D = succ (E + (e + e)) := rfl
  have c₁ : Γ ⊢[PRAAx] le (E + num 4 * e) (num 2 * D) := by
    rw [eD]
    ipra_le 𝔞 E + 2
  have c₂ : Γ ⊢[PRAAx] le (num 2 * e + num 2 * E) (num 2 * D) := by
    rw [eD]
    ipra_le 2 * 𝔞 e + 2
  exact harmonic_gaps_transfer (harmonic_unit_positive X D) lo hi h.andE₁ h.andE₂ c₁ c₂

/-- A four-unit reserve pays for both finite transfers to the exact
half-open window, above the original pair of cutoffs. -/
theorem grh_of_harmonic_weight_sieve_gap (Q : PTm 2)
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      (le (Q + num 4) (windowRadius (var 1) (var 0)) ⋏ harmonicWeightGap Q (var 1) (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH := by
  refine grh_of_lower_weight_sieve_gap (Q + num 2) (.impI ?_)
  have H := Prf.impE h.wk Prf.hyp0
  exact .andI (le_congr (by ipra_ring) (.eqRefl _) H.andE₁)
    (lower_weight_gap_of_harmonic_weight_gap Q (var 1) (var 0) H.andE₂)

/-- Exact window radius with the four units needed for the finite transfers reserved. -/
abbrev harmonicReservedRadius (d t : PTm k) : PTm k := monus (windowRadius d t) (num 4)

theorem harmonic_reserved_radius_eq (d t : PTm k) :
    Γ ⊢[PRAAx] harmonicReservedRadius d t + num 4 ≐ windowRadius d t :=
  (add_comm _ _).eqTrans (eq_add_of_le (window_radius_four_le d t)).eqSymm

/-- The two harmonic signed estimates over the explicit weighted table at
the reserved radius suffice for the literal GRH sentence. -/
theorem grh_of_reserved_harmonic_weight_sieve_gap
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      harmonicWeightGap (harmonicReservedRadius (var 1) (var 0)) (var 1) (var 0)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_harmonic_weight_sieve_gap _ (.impI (.andI
    (le_congr (harmonic_reserved_radius_eq _ _).eqSymm (.eqRefl _) (le_refl _))
    (Prf.impE h.wk Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
