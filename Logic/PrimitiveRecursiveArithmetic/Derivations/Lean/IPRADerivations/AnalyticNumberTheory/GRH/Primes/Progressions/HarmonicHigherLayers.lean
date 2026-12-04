import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicWeightedWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.SumAlgebra

/-!
# The higher prime powers in the signed harmonic comparison for GRH

The first layer reads the original linear root degree. The other selected
slots are supported at primes at most the integer square root of the cutoff.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet meet_left meet_right)
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev innerExponentContext := ["j", "p", "d", "H", "u", "v", "x"]

private abbrev innerFirstSlots : E innerExponentContext :=
  iteE (v "j") 0 innerWeightExponent

private abbrev innerHigherSlots : E innerExponentContext :=
  iteE (v "j") innerWeightExponent 0

/-- The prime test selects the first root-degree contribution. -/
abbrev firstWeightExponent : E ["p", "d", "H", "u", "v", "x"] :=
  iteE (call primeCode [v "p"])
    (call PacketPolynomial.rootDegree [v "d", v "H", v "u", v "v", v "p", 1]) 0

/-- The same literal table with the first prime-power slot set to zero. -/
abbrev higherWeightExponent : E ["p", "d", "H", "u", "v", "x"] :=
  iteE (call primeCode [v "p"]) (sumTo "j" (call logCode [v "x"]) innerHigherSlots) 0

private theorem read_first_slots (i : PTm k) (w : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt innerFirstSlots i w ≐
      Signum.sg i * num 0 + monus (succ zero) i * bodyAt innerWeightExponent i w :=
  readIte (readVar _ _) (readNum 0 _) (.eqRefl _)

private theorem read_higher_slots (i : PTm k) (w : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt innerHigherSlots i w ≐
      Signum.sg i * bodyAt innerWeightExponent i w + monus (succ zero) i * num 0 :=
  readIte (readVar _ _) (.eqRefl _) (readNum 0 _)

private theorem read_first_exponent (p : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt firstWeightExponent p w ≐
      Signum.sg (ap1 primeCode p) * app PacketPolynomial.rootDegree
        (six (w 0) (w 1) (w 2) (w 3) p (num 1)) +
      monus (succ zero) (ap1 primeCode p) * num 0 :=
  readIte (readCall1 primeCode (readVar _ _))
    (readCall6 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
      (readNum 1 _)) (readNum 0 _)

private theorem read_higher_exponent (p : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt higherWeightExponent p w ≐
      Signum.sg (ap1 primeCode p) * aggAt .total innerHigherSlots (blog (w 4)) (Fin.cases p w) +
        monus (succ zero) (ap1 primeCode p) * num 0 :=
  readIte (readCall1 primeCode (readVar _ _))
    (readAgg .total "j" innerHigherSlots (readCall1 logCode (readVar _ _))) (readNum 0 _)

private theorem partition_inner_slots (i : PTm k) (w : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt innerWeightExponent i w ≐
      bodyAt innerFirstSlots i w + bodyAt innerHigherSlots i w := by
  refine .orE (zero_or_succ i) ?_ ?_
  · exact ((congrAdd ((read_first_slots i w).eqTrans (ite_of_zero Prf.hyp0))
      ((read_higher_slots i w).eqTrans (ite_of_zero Prf.hyp0))).eqTrans (add_zero _)).eqSymm
  · exact ((congrAdd ((read_first_slots i w).eqTrans (ite_of_succ Prf.hyp0))
      ((read_higher_slots i w).eqTrans (ite_of_succ Prf.hyp0))).eqTrans (zero_add _)).eqSymm

private theorem sum_inner_slots (J : PTm k) (w : Fin 6 → PTm k)
    (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] aggAt .total innerWeightExponent J w ≐
      bodyAt innerWeightExponent zero w + aggAt .total innerHigherSlots J w := by
  have split := agg_sum_congr (Γ := Γ) innerWeightExponent (innerFirstSlots + innerHigherSlots) w w J
    ((partition_inner_slots _ _).eqTrans (readAdd (.eqRefl _) (.eqRefl _)).eqSymm)
  have first := (agg_sum_first innerFirstSlots w hJ
    ((read_first_slots _ _).eqTrans (ite_of_succ (.eqRefl _)))).eqTrans
      ((read_first_slots zero w).eqTrans (ite_of_zero (.eqRefl _)))
  exact split.eqTrans ((agg_sum_add innerFirstSlots innerHigherSlots w J).eqTrans
    (congrAdd first (.eqRefl _)))

/-- The exact selected exponent is the linear root degree plus the higher
slots. The cutoff includes the first slot for each prime under consideration. -/
theorem literal_exponent_split (p m y : PTm k)
    (hy : Γ ⊢[PRAAx] le (num 2) y) (hp : Γ ⊢[PRAAx] le p y) :
    let w := five m zero zero (succ zero) y
    Γ ⊢[PRAAx] bodyAt outerWeightExponent p w ≐
      bodyAt firstWeightExponent p w + bodyAt higherWeightExponent p w := by
  let w := five m zero zero (succ zero) y
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · have e₁ := (read_first_exponent (Γ := (ap1 primeCode p ≐ zero) :: Γ) p w).eqTrans
      (ite_of_zero Prf.hyp0)
    have e₂ := (read_higher_exponent (Γ := (ap1 primeCode p ≐ zero) :: Γ) p w).eqTrans
      (ite_of_zero Prf.hyp0)
    exact (outer_weight_exponent_nonprime p w Prf.hyp0).eqTrans
      ((congrAdd e₁ e₂).eqTrans (add_zero zero)).eqSymm
  · let Δ := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
    have first := (read_first_exponent (Γ := Δ) p w).eqTrans (ite_of_succ Prf.hyp0)
    have tail := (read_higher_exponent (Γ := Δ) p w).eqTrans (ite_of_succ Prf.hyp0)
    have ep : Δ ⊢[PRAAx] pw p (zero + num 1) ≐ p :=
      (congrAp2 powF (zero_add _) (.eqRefl p)).eqTrans (pw_one _)
    have headRead := (inner_weight_exponent_selected zero (Fin.cases p w)
      (le_congr ep.eqSymm (.eqRefl _) hp.wk)).eqTrans (six_last_congr _ _ _ _ _ _ (zero_add _))
    exact (outer_weight_exponent_at_prime p w (Common.one_le_of_pos Prf.hyp0)).eqTrans
      ((sum_inner_slots _ _ (one_le_blog_of_two_le hy.wk)).eqTrans
        (congrAdd (headRead.eqTrans first.eqSymm) tail.eqSymm))

/-- The first exponent in the analytic harmonic table is the already proved
linear-gcd reading of the actual compiled root degree. -/
theorem literal_first_exponent_gcd (p m y : PTm k)
    (hp : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] bodyAt firstWeightExponent p (five m zero zero (succ zero) y) ≐
      gcd m (monus p (succ zero)) :=
  ((read_first_exponent p _).eqTrans (ite_of_succ (Common.pos_of_one_le hp))).eqTrans
    (root_degree_one hp (test_facts hp).andE₁ hm)


/-- A rejected prime index contributes no first-layer exponent. -/
theorem literal_first_exponent_nonprime (p m y : PTm k)
    (h : Γ ⊢[PRAAx] ap1 primeCode p ≐ zero) :
    Γ ⊢[PRAAx] bodyAt firstWeightExponent p (five m zero zero (succ zero) y) ≐ zero :=
  (read_first_exponent p _).eqTrans (ite_of_zero h)

private theorem inner_higher_slots_zero (i : PTm k) (w : Fin 6 → PTm k)
    (hp : Γ ⊢[PRAAx] le one (w 0)) (h : Γ ⊢[PRAAx] lt (w 5) (w 0 * w 0)) :
    Γ ⊢[PRAAx] bodyAt innerHigherSlots i w ≐ zero := by
  refine .orE (zero_or_succ i) ((read_higher_slots i w).eqTrans (ite_of_zero Prf.hyp0)) ?_
  let Δ := (i ≐ succ (pred i)) :: Γ
  have h1 : Δ ⊢[PRAAx] le one i := Common.one_le_of_pos Prf.hyp0
  have h2 : Δ ⊢[PRAAx] le (num 2) (i + num 1) := by ipra_le sl h1
  have before : Δ ⊢[PRAAx] lt (w 5) (pw (w 0) (i + num 1)) :=
    lt_of_lt_of_le (lt_congr (.eqRefl _) (pw_two_eq (w 0)).eqSymm h.wk) (pw_le_pw_exp hp.wk h2)
  exact ((read_higher_slots i w).eqTrans (ite_of_succ Prf.hyp0)).eqTrans
    (inner_weight_exponent_unselected i w before)

private theorem agg_zero_from_slots {name : String} {ctx : List String}
    (b : E (name :: ctx)) (w : Fin ctx.length → PTm k) (N : PTm k)
    (h : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt b (var 0) (fun i => Syn.shift (w i)) ≐ zero) :
    Γ ⊢[PRAAx] aggAt .total b N w ≐ zero := by
  have total := agg_sum_eq_of_rec (Γ := Γ) b w N zero
    (by simp only [ConciseIPRA.PTm.subst_zero]; exact .eqRefl _)
    (by
      simp only [ConciseIPRA.PTm.subst_zero]
      exact ((zero_add _).eqTrans h).eqSymm)
  simpa only [ConciseIPRA.PTm.subst_zero] using total

private theorem shift_exponent_env (p m y : PTm k) :
    (fun i : Fin 6 => Syn.shift (Fin.cases p (five m zero zero (succ zero) y) i)) =
      (Fin.cases (Syn.shift p) (five (Syn.shift m) zero zero (succ zero) (Syn.shift y)) :
        Fin 6 → PTm (k + 1)) := by
  funext i
  fin_cases i <;> first
    | rfl
    | change Syn.shift (zero : PTm k) = zero; simp [Syn.shift]
    | change Syn.shift (succ (zero : PTm k)) = succ zero; simp [Syn.shift]

/-- When the square of the prime index exceeds the cutoff, every higher
slot vanishes. This also covers rejected prime indices. -/
theorem higher_exponent_zero (p m y : PTm k) (h : Γ ⊢[PRAAx] lt y (p * p)) :
    Γ ⊢[PRAAx] bodyAt higherWeightExponent p (five m zero zero (succ zero) y) ≐ zero := by
  let w := five m zero zero (succ zero) y
  refine .orE (zero_or_succ (ap1 primeCode p))
    ((read_higher_exponent p w).eqTrans (ite_of_zero Prf.hyp0)) ?_
  let Δ := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
  have cp : Δ ⊢[PRAAx] le one p :=
    le_trans le_one_two (test_facts (Common.one_le_of_pos Prf.hyp0)).andE₁
  have sh := shift_exponent_env p m y
  have allZero := agg_zero_from_slots (Γ := Δ) innerHigherSlots (Fin.cases p w) (blog y) (by
    erw [sh]
    exact inner_higher_slots_zero _ _ (Order.shift_one_le cp).wk (shift_lt_mul h.wk).wk)
  exact ((read_higher_exponent p w).eqTrans (ite_of_succ Prf.hyp0)).eqTrans allZero

/-- The closed total degree budget bounds the higher slots by m·blog(y). -/
theorem higher_exponent_le (p m y : PTm k)
    (hy : Γ ⊢[PRAAx] le (num 2) y) (hp : Γ ⊢[PRAAx] le p y) :
    Γ ⊢[PRAAx] le (bodyAt higherWeightExponent p (five m zero zero (succ zero) y)) (m * blog y) :=
  le_trans (le_congr (.eqRefl _) (literal_exponent_split p m y hy hp).eqSymm (le_add_left _ _))
    (outer_weight_exponent_le p m y)


/-- The first-layer harmonic sum over the literal prime indices. -/
abbrev harmonicFirstLayer (M F m y : PTm k) : PTm k :=
  aggAt .total (harmonicWeightedBody firstWeightExponent) (y + num 1)
    (harmonicLayerEnv M F (five m zero zero (succ zero) y))

/-- The harmonic sum over only the higher selected prime-power slots. -/
abbrev harmonicHigherLayers (M F m y : PTm k) : PTm k :=
  aggAt .total (harmonicWeightedBody higherWeightExponent) (y + num 1)
    (harmonicLayerEnv M F (five m zero zero (succ zero) y))

private theorem shift_harmonic_layer_env (M F m y : PTm k) :
    (fun i => Syn.shift (harmonicLayerEnv M F (five m zero zero (succ zero) y) i)) =
      harmonicLayerEnv (Syn.shift M) (Syn.shift F) (five (Syn.shift m) zero zero (succ zero) (Syn.shift y)) := by
  funext i
  fin_cases i <;> first
    | rfl
    | change Syn.shift (zero : PTm k) = zero; simp [Syn.shift]
    | change Syn.shift (succ (zero : PTm k)) = succ zero; simp [Syn.shift]

private theorem shift_layer_index_le (y : PTm k) :
    (lt (var 0) (Syn.shift (y + num 1)) :: Γ.map Fm.shift) ⊢[PRAAx] le (var 0) (Syn.shift y) := by
  let Δ := lt (var 0) (Syn.shift (y + num 1)) :: Γ.map Fm.shift
  have shape : Syn.shift (y + num 1) = Syn.shift y + num 1 := by
    simp only [Syn.shift, PTm.subst_add, PTm.subst_num]
  have h : Δ ⊢[PRAAx] le (succ (var 0)) (Syn.shift y + num 1) := by
    simpa only [Δ, shape, lt] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (y + num 1)))
  exact le_of_add_le_add_right (le_congr (succ_eq_add_one _) (.eqRefl _) h)

private theorem shift_two_le_cutoff {y : PTm k} (hy : Γ ⊢[PRAAx] le (num 2) y) :
    Γ.map Fm.shift ⊢[PRAAx] le (num 2) (Syn.shift y) := by
  simpa only [Syn.shift, PTm.subst_num] using Order.shift_le hy

private theorem harmonic_body_split (p M F m y : PTm k)
    (hy : Γ ⊢[PRAAx] le (num 2) y) (hp : Γ ⊢[PRAAx] le p y) :
    let w := five m zero zero (succ zero) y
    let e := harmonicLayerEnv M F w
    Γ ⊢[PRAAx] bodyAt harmonicPrimeWeight p e ≐
      bodyAt (harmonicWeightedBody firstWeightExponent + harmonicWeightedBody higherWeightExponent) p e := by
  let w := five m zero zero (succ zero) y
  let logP := harmonicLogNumerator M p F
  have rd := read_harmonic_prime_weight (Γ := Γ) p M F w
  have r₁ := read_harmonic_weighted_body (Γ := Γ) firstWeightExponent p M F w
  have r₂ := read_harmonic_weighted_body (Γ := Γ) higherWeightExponent p M F w
  exact rd.eqTrans ((congrMul (literal_exponent_split p m y hy hp) (.eqRefl logP)).eqTrans
    ((add_mul _ _ _).eqTrans (readAdd r₁ r₂).eqSymm))

/-- The literal harmonic table is exactly the sum of its first and higher
layers. -/
theorem harmonic_table_split (M F m y : PTm k) (hy : Γ ⊢[PRAAx] le (num 2) y) :
    Γ ⊢[PRAAx] primeWeightHarmonic M F (five m zero zero (succ zero) y) ≐
      harmonicFirstLayer M F m y + harmonicHigherLayers M F m y := by
  let w := harmonicLayerEnv M F (five m zero zero (succ zero) y)
  have eq := agg_sum_congr (Γ := Γ) harmonicPrimeWeight
    (harmonicWeightedBody firstWeightExponent + harmonicWeightedBody higherWeightExponent) w w (y + num 1) (by
      erw [shift_harmonic_layer_env M F m y]
      exact harmonic_body_split _ _ _ _ _ (shift_two_le_cutoff hy).wk (shift_layer_index_le y))
  exact eq.eqTrans (agg_sum_add (harmonicWeightedBody firstWeightExponent) (harmonicWeightedBody higherWeightExponent) w _)

private theorem agg_sum_cut_supported {name : String} {ctx : List String}
    (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) {C N : PTm k}
    (hCN : Γ ⊢[PRAAx] le C N)
    (hz : (le (Syn.shift C) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt body (var 0) (fun i => Syn.shift (w i)) ≐ zero) :
    Γ ⊢[PRAAx] aggAt .total body N w ≐ aggAt .total body C w := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let s := aggAt .total body (meet (var 0) (Syn.shift C)) ws
  have result := agg_sum_eq_of_rec (Γ := Γ) body w N s
    (by
      simp only [s, ws, meet, subst_aggAt, PTm.subst_monus, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact (aggAt_bound_congr .total body w (meet_left (zero_le C))).eqTrans (agg_zero_total body w))
    (by
      simp only [s, ws, meet, subst_aggAt, PTm.subst_monus, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
      refine .orE (lt_or_le (var 0) (Syn.shift C)) ?_ ?_
      · have h : (lt (var 0) (Syn.shift C) :: Δ) ⊢[PRAAx] lt (var 0) (Syn.shift C) := Prf.hyp0
        exact (aggAt_bound_congr .total body ws (meet_left h)).eqTrans
          ((agg_sum_succ body (var 0) ws).eqTrans
            (congrAdd (aggAt_bound_congr .total body ws (meet_left (le_of_lt h))).eqSymm (.eqRefl _)))
      · have h : (le (Syn.shift C) (var 0) :: Δ) ⊢[PRAAx] le (Syn.shift C) (var 0) := Prf.hyp0
        exact (aggAt_bound_congr .total body ws (meet_right (le_trans h (le_succ_self _)))).eqTrans
          ((add_zero _).eqSymm.eqTrans
            (congrAdd (aggAt_bound_congr .total body ws (meet_right h)).eqSymm hz.eqSymm)))
  exact (by simpa only [s, ws, meet, subst_aggAt, PTm.subst_monus, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using result : Γ ⊢[PRAAx]
      aggAt .total body N w ≐ aggAt .total body (meet N C) w).eqTrans
    (aggAt_bound_congr .total body w (meet_right hCN))

private theorem constant_aggregate_bound {name : String} {ctx : List String}
    (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) (N C : PTm k)
    (h : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt body (var 0) (fun i => Syn.shift (w i))) (Syn.shift C)) :
    Γ ⊢[PRAAx] le (aggAt .total body N w) (N * C) := by
  have result := agg_sum_le_of_steps body w N (var 0 * Syn.shift C) (by
    simp only [PTm.subst_mul, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    exact le_congr (.eqRefl _) (succ_mul _ _).eqSymm (add_le_add_left _ h))
  simpa only [PTm.subst_mul, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using result

private theorem harmonic_numerator_at_cutoff {p M F y : PTm k} (hp : Γ ⊢[PRAAx] le p y) :
    Γ ⊢[PRAAx] le (harmonicLogNumerator M p F) (succ (blog y) * F) :=
  le_trans (harmonic_log_numerator_mono (le_trans hp (le_of_lt (lt_blog_all y))))
    (Order.monus_le_of_le_add (AnalyticNumberTheory.HarmonicUpper.scaled_dyadic M F (succ (blog y))))

private abbrev higherHarmonicBudget (m y F : PTm k) :=
  (m * blog y) * (succ (blog y) * F)

private theorem harmonic_higher_point_bound (p M F m y : PTm k)
    (hy : Γ ⊢[PRAAx] le (num 2) y) (hp : Γ ⊢[PRAAx] le p y) :
    Γ ⊢[PRAAx] le (bodyAt (harmonicWeightedBody higherWeightExponent) p
        (harmonicLayerEnv M F (five m zero zero (succ zero) y))) (higherHarmonicBudget m y F) :=
  le_congr (read_harmonic_weighted_body higherWeightExponent p M F _).eqSymm (.eqRefl _)
    (Common.mul_le_mul (higher_exponent_le p m y hy hp) (harmonic_numerator_at_cutoff hp))

private theorem harmonic_higher_point_zero (p M F m y : PTm k)
    (hp : Γ ⊢[PRAAx] le (succ (isqrt y)) p) :
    Γ ⊢[PRAAx] bodyAt (harmonicWeightedBody higherWeightExponent) p
        (harmonicLayerEnv M F (five m zero zero (succ zero) y)) ≐ zero := by
  have square := sq_le_sq (le_congr (succ_eq_add_one _) (.eqRefl _) hp)
  have ltSq := lt_of_lt_of_le (lt_isqrt_succ_sq y) square
  exact (read_harmonic_weighted_body higherWeightExponent p M F _).eqTrans
    (mul_eq_zero_of_left (higher_exponent_zero p m y ltSq))

/-- The higher-layer harmonic contribution obeys a square-root bound
at the same cutoff and mesh as the literal table. -/
theorem harmonic_higher_layers_le (M F m y : PTm k) (hy : Γ ⊢[PRAAx] le (num 2) y) :
    Γ ⊢[PRAAx] le (harmonicHigherLayers M F m y) (succ (isqrt y) * higherHarmonicBudget m y F) := by
  let cut := succ (isqrt y)
  let w := harmonicLayerEnv M F (five m zero zero (succ zero) y)
  let b := harmonicWeightedBody higherWeightExponent
  have cs : Syn.shift cut = succ (isqrt (Syn.shift y)) := by
    simp only [cut, Syn.shift, isqrt, subst_ap1, ConciseIPRA.PTm.subst_succ]
  have hCN : Γ ⊢[PRAAx] le cut (y + num 1) :=
    le_congr (.eqRefl _) (succ_eq_add_one _) (Order.succ_le_succ (Isqrt.le_self y))
  have hc := agg_sum_cut_supported (Γ := Γ) b w hCN (by
    erw [shift_harmonic_layer_env M F m y]
    have hp : (le (Syn.shift cut) (var 0) :: lt (var 0) (Syn.shift (y + num 1)) :: Γ.map Fm.shift)
        ⊢[PRAAx] le (succ (isqrt (Syn.shift y))) (var 0) :=
      le_congr (show _ ⊢[PRAAx] Syn.shift cut ≐ succ (isqrt (Syn.shift y)) from cs ▸ Prf.eqRefl _) (.eqRefl _) Prf.hyp0
    exact harmonic_higher_point_zero _ _ _ _ _ hp)
  refine le_congr hc.eqSymm (.eqRefl _) (constant_aggregate_bound b w cut (higherHarmonicBudget m y F) ?_)
  erw [shift_harmonic_layer_env M F m y]
  have pIndex : (lt (var 0) (Syn.shift cut) :: Γ.map Fm.shift) ⊢[PRAAx] le (var 0) (Syn.shift y) := by
    have h : (lt (var 0) (Syn.shift cut) :: Γ.map Fm.shift) ⊢[PRAAx]
        le (succ (var 0)) (succ (isqrt (Syn.shift y))) := by
      simpa only [cs, lt] using (Prf.hyp0 : _ ⊢[PRAAx] lt (var 0) (Syn.shift cut))
    exact le_trans ((succ_monus_succ _ _).eqSymm.eqTrans h) (Isqrt.le_self _)
  have sd : Syn.shift (higherHarmonicBudget m y F) =
      higherHarmonicBudget (Syn.shift m) (Syn.shift y) (Syn.shift F) := by
    simp only [higherHarmonicBudget, Syn.shift, PTm.subst_mul, blog, subst_ap1, ConciseIPRA.PTm.subst_succ]
  rw [sd]
  exact harmonic_higher_point_bound _ _ _ _ _ (shift_two_le_cutoff hy).wk pIndex


private abbrev higherCutoffUnits (d t : PTm k) : PTm k :=
  let x := num 2 * cutoffTm t
  num 2 * succ (isqrt (cutoffTm t)) * (degreeTm d * blog x) * succ (blog x)

private theorem higher_layers_at_literal_cutoffs (M F d t : PTm k) :
    let n := cutoffTm t
    let x := num 2 * n
    let m := degreeTm d
    Γ ⊢[PRAAx]
      le (harmonicHigherLayers M F m x) (higherCutoffUnits d t * F) ⋏
      le (num 2 * harmonicHigherLayers M F m n) (higherCutoffUnits d t * F) := by
  let n := cutoffTm t
  let x := num 2 * n
  let m := degreeTm d
  let r := succ (isqrt n)
  have hn : Γ ⊢[PRAAx] le (num 2) n := by
    dsimp only [n]
    ipra_le 𝔞 t + 98
  have nx : Γ ⊢[PRAAx] le n x := by
    dsimp only [x]
    ipra_le 𝔞 n
  have high := harmonic_higher_layers_le M F m x (le_trans hn nx)
  have low := harmonic_higher_layers_le M F m n hn
  have blogNx := blog_mono nx
  have logCost : Γ ⊢[PRAAx] le (higherHarmonicBudget m n F) (higherHarmonicBudget m x F) :=
    Common.mul_le_mul (mul_le_mul_left m blogNx) (mul_le_mul_right F (Order.succ_le_succ blogNx))
  have r0 : Γ ⊢[PRAAx] le (isqrt x) (num 2 * isqrt n + num 1) := root_double_le n
  have cut : Γ ⊢[PRAAx] le (succ (isqrt x)) (num 2 * r) := by
    dsimp only [r]
    ipra_le sl r0
  have cost : Γ ⊢[PRAAx] num 2 * r * higherHarmonicBudget m x F ≐ higherCutoffUnits d t * F := by
    dsimp only [higherCutoffUnits, higherHarmonicBudget, r, n, x, m]
    ipra_ring
  refine .andI (le_trans high (le_congr (.eqRefl _) cost (mul_le_mul_right _ cut))) ?_
  have twoLow := mul_le_mul_left (num 2) (le_trans low (mul_le_mul_left r logCost))
  exact le_congr (.eqRefl _) ((mul_assoc _ _ _).eqSymm.eqTrans cost) twoLow

/-- The symmetric higher-layer allowance in units of the common harmonic
numerator for log two. -/
abbrev harmonicHigherGapBudget (d t : PTm k) : PTm k := num 2 * higherCutoffUnits d t

/-- At the two literal cutoffs, the larger higher-layer contribution and
twice the smaller contribution both fit the explicit harmonic allowance. -/
theorem harmonic_higher_gap_bounds (d t : PTm k) :
    let D := windowWeightPrecision d t
    let n := cutoffTm t
    let X := num 2 * n
    let m := degreeTm d
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    let U := harmonicLogNumerator M (num 2) F
    let B := harmonicHigherGapBudget d t
    Γ ⊢[PRAAx] le (harmonicHigherLayers M F m X) (B * U) ⋏
      le (num 2 * harmonicHigherLayers M F m n) (B * U) := by
  let D := windowWeightPrecision d t
  let n := cutoffTm t
  let X := num 2 * n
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
  have h := higher_layers_at_literal_cutoffs (Γ := Γ) M F d t
  have scale : Γ ⊢[PRAAx] le (higherCutoffUnits d t * F) (harmonicHigherGapBudget d t * U) :=
    le_congr (.eqRefl _) (by dsimp only [harmonicHigherGapBudget]; ipra_ring) (mul_le_mul_left _ half)
  exact .andI (le_trans h.andE₁ scale) (le_trans h.andE₂ scale)


/-- The signed first-layer comparison at the same exact mesh and cutoffs
as the full harmonic comparison. -/
abbrev harmonicFirstLayerGap (Q d t : PTm k) : Fm PTm k :=
  let D := windowWeightPrecision d t
  let n := cutoffTm t
  let X := num 2 * n
  let m := degreeTm d
  let M := harmonicDyadicMesh X D
  let F := fact (harmonicDyadicHorizon X D)
  let U := harmonicLogNumerator M (num 2) F
  let a := harmonicFirstLayer M F m n
  let b := harmonicFirstLayer M F m X
  le b (a + a + Q * U) ⋏ le (a + a) (b + Q * U)

private theorem first_and_higher_gap {a b A B U Q C : PTm k}
    (h : Γ ⊢[PRAAx] le b (a + a + Q * U) ⋏ le (a + a) (b + Q * U))
    (e : Γ ⊢[PRAAx] le B (C * U) ⋏ le (num 2 * A) (C * U)) :
    Γ ⊢[PRAAx] le (b + B) ((a + A) + (a + A) + (Q + C) * U) ⋏
      le ((a + A) + (a + A)) ((b + B) + (Q + C) * U) := by
  have hf := h.andE₁
  have hb := h.andE₂
  have e₁ := e.andE₁
  have e₂ := e.andE₂
  refine .andI ?_ ?_
  · ipra_le sl hf + sl e₁ + 2 * 𝔞 A
  · ipra_le sl hb + sl e₂ + 𝔞 B

/-- Add the proved higher-layer error to both first-layer estimates. -/
theorem harmonic_gap_of_first_layer_gap (Q d t : PTm k)
    (h : Γ ⊢[PRAAx] harmonicFirstLayerGap Q d t) :
    Γ ⊢[PRAAx] harmonicWeightGap (Q + harmonicHigherGapBudget d t) d t := by
  let D := windowWeightPrecision d t
  let n := cutoffTm t
  let X := num 2 * n
  let m := degreeTm d
  let M := harmonicDyadicMesh X D
  let F := fact (harmonicDyadicHorizon X D)
  have hn : Γ ⊢[PRAAx] le (num 2) n := by
    dsimp only [n]
    ipra_le 𝔞 t + 98
  have nx : Γ ⊢[PRAAx] le n X := by
    dsimp only [X]
    ipra_le 𝔞 n
  have readL := (harmonic_table_split M F m n hn).eqSymm
  have readH := (harmonic_table_split M F m X (le_trans hn nx)).eqSymm
  have gaps := first_and_higher_gap h (harmonic_higher_gap_bounds (Γ := Γ) d t)
  exact .andI
    (le_congr readH (congrAdd (congrAdd readL readL) (.eqRefl _)) gaps.andE₁)
    (le_congr (congrAdd readL readL) (congrAdd readH (.eqRefl _)) gaps.andE₂)

private theorem higher_allowance_polynomial {m q b : PTm k} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 4 * succ q * (m * b) * succ b + num 4)
      (q * (num 4000 * ((m + num 1) * (m + num 1) * (m + num 1) * (m + num 1)) *
        ((num 1 + b) * (num 1 + b)))) := by
  ipra_le sl hq * (4 * 𝔞 m * 𝔞 b * (𝔞 b + 1) + 4) +
    𝔞 q * ((4000 * (𝔞 m ^ 4 + 4 * 𝔞 m ^ 3 + 6 * 𝔞 m ^ 2) + 15992 * 𝔞 m + 3996) *
      (𝔞 b + 1) ^ 2 + 8 * 𝔞 m * (𝔞 b + 1) + 4 * 𝔞 b * (𝔞 b + 2))

/-- The higher-layer charge and the four dyadic-transfer units fit in the
exact literal radius at every input. -/
theorem harmonic_higher_budget_le_reserved_radius (d t : PTm k) :
    Γ ⊢[PRAAx] le (harmonicHigherGapBudget d t) (harmonicReservedRadius d t) := by
  let n := cutoffTm t
  let q := isqrt n
  let A := budgetTm d t
  have bound := higher_allowance_polynomial (m := degreeTm d) (b := blog (num 2 * n))
    (root_pos (Γ := Γ) t)
  have left : Γ ⊢[PRAAx] num 4 * succ q * (degreeTm d * blog (num 2 * n)) *
      succ (blog (num 2 * n)) + num 4 ≐ harmonicHigherGapBudget d t + num 4 := by
    dsimp only [harmonicHigherGapBudget, higherCutoffUnits, q, n]
    ipra_ring
  have price : Γ ⊢[PRAAx] le (harmonicHigherGapBudget d t + num 4) (q * A) :=
    le_congr left (price_eq d t).eqSymm bound
  have square := mul_le_mul_right (A * A) (isqrt_le (Γ := Γ) n)
  have rad : Γ ⊢[PRAAx] le (q * A) (windowRadius d t) :=
    Isqrt.le_of_sq_le (le_congr (by ipra_ring) (.eqRefl _) square)
  exact le_of_add_le_add_right
    (le_congr (.eqRefl _) (harmonic_reserved_radius_eq d t).eqSymm (le_trans price rad))

/-- The part of the exact harmonic radius available to the first layer. -/
abbrev harmonicFirstLayerAllowance (d t : PTm k) : PTm k :=
  monus (harmonicReservedRadius d t) (harmonicHigherGapBudget d t)

theorem harmonic_first_allowance_eq (d t : PTm k) :
    Γ ⊢[PRAAx] harmonicFirstLayerAllowance d t + harmonicHigherGapBudget d t ≐ harmonicReservedRadius d t :=
  (add_comm _ _).eqTrans (eq_add_of_le (harmonic_higher_budget_le_reserved_radius d t)).eqSymm

/-- Above both cutoffs, a first-layer harmonic signed estimate at the explicit
allowance gives the literal GRH sentence. The higher-layer error, the
rounding reserve, and the original half-open window are handled in iPRA. -/
theorem grh_of_first_layer_harmonic_gap
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      harmonicFirstLayerGap (harmonicFirstLayerAllowance (var 1) (var 0)) (var 1) (var 0)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH := by
  refine grh_of_reserved_harmonic_weight_sieve_gap (.impI ?_)
  let d : PTm 2 := var 1
  let t : PTm 2 := var 0
  have gap := harmonic_gap_of_first_layer_gap (harmonicFirstLayerAllowance d t) d t
    (Prf.impE h.wk Prf.hyp0)
  have e := harmonic_first_allowance_eq (Γ := (largeRange ⋏ sieveLargeRange) :: []) d t
  exact .andI (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul e (.eqRefl _))) gap.andE₁)
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul e (.eqRefl _))) gap.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
