import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.SieveWindowEndpoint

/-!
# Finite dyadic weights for the exact GRH window

For a cutoff x, let e(p) be the sum of the literal root-degree exponents for
the selected powers of p. At a common positive precision D, the two integer
sums use e(p) times the floor and ceiling of log₂(p^D), respectively. Raising
two to these sums encloses the D-th power of the original compiled product.
The proof reads the existing prime and prime-power masks in iPRA.

The direct comparison with the original half-open window yields the literal
sentence when assumed above both elementary cutoffs. The alternative signed
comparison uses the tables at both n and 2n and pays the binary floor margin
in the forward ratio. A bound on the total rounding error gives an explicit
precision and reduces the signed comparison to the lower tables with two
units reserved from the original radius. The analytic estimates for these
lower sums are premises.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- Sum two pointwise enclosures of powered factors in their dyadic exponent
coordinates. The product and the weight tables may have different parameters. -/
theorem agg_dyadic_bounds {p l u : String} {pc lc uc : List String}
    (body : E (p :: pc)) (lower : E (l :: lc)) (upper : E (u :: uc))
    (w : Fin pc.length → PTm k) (a : Fin lc.length → PTm k) (b : Fin uc.length → PTm k)
    (N D : PTm k)
    (h : let x := pw (bodyAt body (var 0) (fun i => Syn.shift (w i))) (Syn.shift D)
      (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
        le (pw (num 2) (bodyAt lower (var 0) (fun i => Syn.shift (a i)))) x ⋏
        le x (pw (num 2) (bodyAt upper (var 0) (fun i => Syn.shift (b i))))) :
    Γ ⊢[PRAAx]
      le (pw (num 2) (aggAt .total lower N a)) (pw (aggAt .product body N w) D) ⋏
      le (pw (aggAt .product body N w) D) (pw (num 2) (aggAt .total upper N b)) := by
  let ws : Fin pc.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let as : Fin lc.length → PTm (k + 1) := fun i => Syn.shift (a i)
  let bs : Fin uc.length → PTm (k + 1) := fun i => Syn.shift (b i)
  let P : Fm PTm (k + 1) :=
    le (pw (num 2) (aggAt .total lower (var 0) as))
      (pw (aggAt .product body (var 0) ws) (Syn.shift D)) ⋏
    le (pw (aggAt .product body (var 0) ws) (Syn.shift D))
      (pw (num 2) (aggAt .total upper (var 0) bs))
  suffices hP : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, ws, as, bs, Fm.subst_and, pw, subst_le, subst_ap2, subst_aggAt,
      PTm.subst_num, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hP
  refine qfIndUpTo (P := P) N ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
  · simp only [P, ws, as, bs, Fm.subst_and, pw, subst_le, subst_ap2, subst_aggAt,
      PTm.subst_num, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have e := (congrAp2 powF (.eqRefl D) (agg_zero_product (Γ := Γ) body w)).eqTrans (pw_base_one D)
    have zeroSum {name : String} {c : List String} (f : E (name :: c)) (v : Fin c.length → PTm k) :
        Γ ⊢[PRAAx] pw (num 2) (aggAt .total f zero v) ≐ succ zero :=
      (congrAp2 powF (agg_zero_total f v) (.eqRefl _)).eqTrans (pw_zero _)
    exact .andI (le_congr (zeroSum lower a).eqSymm e.eqSymm (le_refl _))
      (le_congr e.eqSymm (zeroSum upper b).eqSymm (le_refl _))
  · simp only [P, ws, as, bs, Fm.subst_and, pw, subst_le, subst_ap2, subst_aggAt,
      PTm.subst_num, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have point := h.weaken (List.cons_subset_cons _ (List.subset_cons_self P _))
    have e := (congrAp2 powF (.eqRefl (Syn.shift D))
      (agg_prod_succ (Γ := Δ) body (var 0) ws)).eqTrans (pw_mul_bases _ _ _)
    have stepSum {name : String} {c : List String} (f : E (name :: c)) (v : Fin c.length → PTm (k + 1)) :
        Δ ⊢[PRAAx] pw (num 2) (aggAt .total f (succ (var 0)) v) ≐
          pw (num 2) (aggAt .total f (var 0) v) * pw (num 2) (bodyAt f (var 0) v) :=
      (congrAp2 powF (agg_sum_succ f (var 0) v) (.eqRefl _)).eqTrans (pw_add _ _ _)
    exact .andI
      (le_congr (stepSum lower as).eqSymm e.eqSymm (Common.mul_le_mul ih.andE₁ point.andE₁))
      (le_congr e.eqSymm (stepSum upper bs).eqSymm (Common.mul_le_mul ih.andE₂ point.andE₂))

private theorem positive_pw_lt {x y D : PTm k}
    (hD : Γ ⊢[PRAAx] le (succ zero) D) (h : Γ ⊢[PRAAx] lt x y) :
    Γ ⊢[PRAAx] lt (pw x D) (pw y D) := by
  have step (a : PTm k) : Γ ⊢[PRAAx] pw a D ≐ pw a (pred D) * a :=
    (congrAp2 powF (Common.pos_of_one_le hD) (.eqRefl a)).eqTrans (pw_succ a (pred D))
  have hy : Γ ⊢[PRAAx] le (succ zero) y := le_trans (zero_lt_succ x) h
  exact lt_congr (step x).eqSymm (step y).eqSymm
    (lt_of_le_of_lt (mul_le_mul_right x (pw_le_pw (pred D) (le_of_lt h)))
      (Order.mul_lt_mul_left (pw_one_le hy (pred D)) h))

private theorem le_of_positive_pw_le {x y D : PTm k}
    (hD : Γ ⊢[PRAAx] le (succ zero) D) (h : Γ ⊢[PRAAx] le (pw x D) (pw y D)) :
    Γ ⊢[PRAAx] le x y :=
  .orE (lt_or_le y x) (le_lt_absurd _ h.wk (positive_pw_lt hD.wk Prf.hyp0)) Prf.hyp0

private theorem lt_of_pw_lt {x y D : PTm k}
    (h : Γ ⊢[PRAAx] lt (pw x D) (pw y D)) : Γ ⊢[PRAAx] lt x y :=
  .orE (lt_or_le x y) Prf.hyp0 (le_lt_absurd _ (pw_le_pw D Prf.hyp0) h.wk)

/-- Reading a product whose factors are powers of one base adds their exponents. -/
theorem agg_prod_eq_pw_sum {p e : String} {pc ec : List String}
    (body : E (p :: pc)) (exponent : E (e :: ec))
    (w : Fin pc.length → PTm k) (v : Fin ec.length → PTm k) (N a : PTm k)
    (h : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt body (var 0) (fun i => Syn.shift (w i)) ≐
        pw (Syn.shift a) (bodyAt exponent (var 0) (fun i => Syn.shift (v i)))) :
    Γ ⊢[PRAAx] aggAt .product body N w ≐ pw a (aggAt .total exponent N v) := by
  let ws : Fin pc.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let vs : Fin ec.length → PTm (k + 1) := fun i => Syn.shift (v i)
  let P : Fm PTm (k + 1) :=
    aggAt .product body (var 0) ws ≐ pw (Syn.shift a) (aggAt .total exponent (var 0) vs)
  suffices hP : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, ws, vs, Fm.subst_eq, pw, subst_ap2, subst_aggAt, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using hP
  refine qfIndUpTo (P := P) N trivial ?_ ?_
  · simp only [P, ws, vs, Fm.subst_eq, pw, subst_ap2, subst_aggAt, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    exact (agg_zero_product body w).eqTrans
      ((congrAp2 powF (agg_zero_total exponent v) (.eqRefl a)).eqTrans (pw_zero a)).eqSymm
  · simp only [P, ws, vs, Fm.subst_eq, pw, subst_ap2, subst_aggAt, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ((agg_prod_succ body (var 0) ws).eqTrans ?_)
    have factor := h.weaken (List.cons_subset_cons _ (List.subset_cons_self P _))
    exact (congrMul (Prf.hyp1 (φ := P)) factor).eqTrans
      ((congrAp2 powF (agg_sum_succ exponent (var 0) vs) (.eqRefl _)).eqTrans
        (pw_add _ _ _)).eqSymm

/-- The exponent of a prime power selected by the literal cutoff. -/
abbrev innerWeightExponent : E ["j", "p", "d", "H", "u", "v", "x"] :=
  iteE (leB (powE (v "p") (v "j" + 1)) (v "x"))
    (call PacketPolynomial.rootDegree [v "d", v "H", v "u", v "v", v "p", v "j" + 1]) 0

/-- The exponent of the prime's literal factor, zero at rejected indices. -/
abbrev outerWeightExponent : E ["p", "d", "H", "u", "v", "x"] :=
  iteE (call primeCode [v "p"]) (sumTo "j" (call logCode [v "x"]) innerWeightExponent) 0

private abbrev innerSelect (i : PTm k) (e : Fin 6 → PTm k) :=
  leBit (pw (e 0) (i + num 1)) (e 5)

private theorem readInnerWeightExponent (i : PTm k) (e : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt innerWeightExponent i e ≐
      sg (innerSelect i e) *
        app PacketPolynomial.rootDegree (six (e 1) (e 2) (e 3) (e 4) (e 0) (i + num 1)) +
        monus (succ zero) (innerSelect i e) * num 0 :=
  readIte (readLeB (readPow (readVar _ _) (readAdd (readVar _ _) (readNum _ _))) (readVar _ _))
    (readCall6 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
      (readAdd (readVar _ _) (readNum _ _))) (readNum 0 _)

/-- A selected inner index reads its literal root degree. -/
theorem inner_weight_exponent_selected (i : PTm k) (e : Fin 6 → PTm k)
    (h : Γ ⊢[PRAAx] le (pw (e 0) (i + num 1)) (e 5)) :
    Γ ⊢[PRAAx] bodyAt innerWeightExponent i e ≐
      app PacketPolynomial.rootDegree (six (e 1) (e 2) (e 3) (e 4) (e 0) (i + num 1)) :=
  (readInnerWeightExponent i e).eqTrans (ite_of_succ (leBit_of_le h))

/-- An inner index beyond the cutoff contributes zero. -/
theorem inner_weight_exponent_unselected (i : PTm k) (e : Fin 6 → PTm k)
    (h : Γ ⊢[PRAAx] lt (e 5) (pw (e 0) (i + num 1))) :
    Γ ⊢[PRAAx] bodyAt innerWeightExponent i e ≐ zero :=
  (readInnerWeightExponent i e).eqTrans (ite_of_zero (leBit_of_lt h))

private theorem inner_factor_as_power (i : PTm k) (e : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt innerBody i e ≐ pw (e 0) (bodyAt innerWeightExponent i e) := by
  have read := readInnerWeightExponent (Γ := Γ) i e
  refine .orE (zero_or_succ (innerSelect i e)) ?_ ?_
  · have e0 := read.wk.eqTrans (ite_of_zero Prf.hyp0)
    exact ((readInner i e).eqTrans (ite_of_zero Prf.hyp0)).eqTrans
      ((congrAp2 powF e0 (.eqRefl _)).eqTrans (pw_zero _)).eqSymm
  · exact ((readInner i e).eqTrans (ite_of_succ Prf.hyp0)).eqTrans
      (congrAp2 powF (read.wk.eqTrans (ite_of_succ Prf.hyp0)) (.eqRefl _)).eqSymm

private theorem readOuterWeightExponent (p : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt outerWeightExponent p w ≐
      sg (ap1 primeCode p) *
        aggAt .total innerWeightExponent (blog (w 4)) (Fin.cases p w) +
        monus (succ zero) (ap1 primeCode p) * num 0 :=
  readIte (readCall1 primeCode (readVar _ _))
    (readAgg .total "j" innerWeightExponent (readCall1 logCode (readVar _ _))) (readNum 0 _)

/-- An accepted prime index reads the sum over its selected powers. -/
theorem outer_weight_exponent_at_prime (p : PTm k) (w : Fin 5 → PTm k)
    (h : Γ ⊢[PRAAx] le one (ap1 primeCode p)) :
    Γ ⊢[PRAAx] bodyAt outerWeightExponent p w ≐
      aggAt .total innerWeightExponent (blog (w 4)) (Fin.cases p w) :=
  (readOuterWeightExponent p w).eqTrans (ite_of_succ (Common.pos_of_one_le h))

private theorem shift_fin_cases {n : Nat} (x : PTm k) (w : Fin n → PTm k) :
    (fun i => Syn.shift ((Fin.cases x w : Fin (n + 1) → PTm k) i)) =
      (Fin.cases (Syn.shift x) (fun i => Syn.shift (w i)) : Fin (n + 1) → PTm (k + 1)) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Read the literal outer prime factor as a power using the original compiled
root degree, prime test and prime-power cutoff. -/
theorem outer_factor_as_power (p : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt outerBody p w ≐ pw p (bodyAt outerWeightExponent p w) := by
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · have e := (readOuterWeightExponent (Γ := (ap1 primeCode p ≐ zero) :: Γ) p w).eqTrans
      (ite_of_zero Prf.hyp0)
    exact ((readOuter p w).eqTrans (ite_of_zero Prf.hyp0)).eqTrans
      ((congrAp2 powF e (.eqRefl _)).eqTrans (pw_zero _)).eqSymm
  · let Δ := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
    have h := agg_prod_eq_pw_sum (Γ := Δ) innerBody innerWeightExponent (Fin.cases p w) (Fin.cases p w)
      (blog (w 4)) p (by erw [shift_fin_cases p w]; exact inner_factor_as_power _ _)
    have e := (readOuterWeightExponent (Γ := Δ) p w).eqTrans (ite_of_succ Prf.hyp0)
    exact ((readOuter p w).eqTrans (ite_of_succ Prf.hyp0)).eqTrans
      (h.eqTrans (congrAp2 powF e (.eqRefl _)).eqSymm)

private abbrev weightContext := ["p", "D", "d", "H", "u", "v", "x"]

private abbrev weightExponent : E weightContext :=
  call (program ["p", "d", "H", "u", "v", "x"] outerWeightExponent)
    [v "p", v "d", v "H", v "u", v "v", v "x"]

private abbrev primePrecisionPower : E weightContext := powE (v "p") (v "D")
private abbrev primeFloorLog : E weightContext := call logCode [primePrecisionPower]
private abbrev primeCeilLog : E weightContext :=
  iteE (eqB (powE 2 primeFloorLog) primePrecisionPower) primeFloorLog (primeFloorLog + 1)

/-- The floor of the scaled prime logarithm times its selected total exponent. -/
abbrev lowerPrimeWeight : E weightContext := weightExponent * primeFloorLog
/-- The ceiling of the scaled prime logarithm times its selected total exponent. -/
abbrev upperPrimeWeight : E weightContext := weightExponent * primeCeilLog

private abbrev ceilTest (x : PTm k) :=
  leBit (pw (num 2) (blog x)) x * leBit x (pw (num 2) (blog x))

private abbrev ceilTm (x : PTm k) :=
  sg (ceilTest x) * blog x + monus (succ zero) (ceilTest x) * (blog x + num 1)

private theorem readPrimeWeights (p D : PTm k) (w : Fin 5 → PTm k) :
    let e := bodyAt outerWeightExponent p w
    let x := pw p D
    Γ ⊢[PRAAx]
      (bodyAt lowerPrimeWeight p (Fin.cases D w) ≐ e * blog x) ⋏
      (bodyAt upperPrimeWeight p (Fin.cases D w) ≐ e * ceilTm x) := by
  let env : Fin 7 → PTm k := Fin.cases p (Fin.cases D w)
  let e := bodyAt outerWeightExponent p w
  let X := pw p D
  let b := blog X
  have args : six p (w 0) (w 1) (w 2) (w 3) (w 4) = Fin.cases p w := by
    funext i
    fin_cases i <;> rfl
  have readE : Reads (Γ := Γ) weightExponent env e := by
    let g := program ["p", "d", "H", "u", "v", "x"] outerWeightExponent
    have read : Reads (Γ := Γ) weightExponent env (app g (six p (w 0) (w 1) (w 2) (w 3) (w 4))) :=
      readCall6 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
        (readVar _ _) (readVar _ _)
    have eq : app g (six p (w 0) (w 1) (w 2) (w 3) (w 4)) = e :=
      congrArg (fun a => app g a) args
    exact eq ▸ read
  have readX : Reads (Γ := Γ) primePrecisionPower env X :=
    readPow (readVar _ _) (readVar _ _)
  have readB : Reads (Γ := Γ) primeFloorLog env b := readCall1 logCode readX
  have readC : Reads (Γ := Γ) primeCeilLog env (ceilTm X) :=
    readIte (readEqB (readPow (readNum 2 _) readB) readX) readB (readAdd readB (readNum 1 _))
  exact .andI (readMul readE readB) (readMul readE readC)

/-- Read a literal lower prime-table entry as the exact exponent times the
dyadic floor weight. -/
theorem read_lower_prime_weight (p D : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt lowerPrimeWeight p (Fin.cases D w) ≐
      bodyAt outerWeightExponent p w * blog (pw p D) :=
  (readPrimeWeights p D w).andE₁

/-- A rejected index contributes zero exponent. -/
theorem outer_weight_exponent_nonprime (p : PTm k) (w : Fin 5 → PTm k)
    (h : Γ ⊢[PRAAx] ap1 primeCode p ≐ zero) :
    Γ ⊢[PRAAx] bodyAt outerWeightExponent p w ≐ zero :=
  (readOuterWeightExponent p w).eqTrans (ite_of_zero h)

private theorem prime_weight_enclosure (p D : PTm k) (w : Fin 5 → PTm k) :
    let v := Fin.cases D w
    let factor := pw (bodyAt outerBody p w) D
    Γ ⊢[PRAAx] le (pw (num 2) (bodyAt lowerPrimeWeight p v)) factor ⋏
      le factor (pw (num 2) (bodyAt upperPrimeWeight p v)) := by
  dsimp only
  let e := bodyAt outerWeightExponent p w
  let X := pw p D
  let b := blog X
  let S := pw (num 2) b
  have read := readPrimeWeights (Γ := Γ) p D w
  have f : Γ ⊢[PRAAx] pw (bodyAt outerBody p w) D ≐ pw X e :=
    ((congrAp2 powF (.eqRefl _) (outer_factor_as_power p w)).eqTrans (pw_pow p e D)).eqTrans
      ((congrAp2 powF (mul_comm e D) (.eqRefl p)).eqTrans (pw_pow p D e).eqSymm)
  have readDyadic {a j : PTm k} (r : Γ ⊢[PRAAx] a ≐ e * j) :
      Γ ⊢[PRAAx] pw (num 2) a ≐ pw (pw (num 2) j) e :=
    ((congrAp2 powF r (.eqRefl _)).eqTrans
      (congrAp2 powF (mul_comm e j) (.eqRefl _))).eqTrans (pw_pow _ j e).eqSymm
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · let Δ := (ap1 primeCode p ≐ zero) :: Γ
    have e0 : Δ ⊢[PRAAx] e ≐ zero :=
      (readOuterWeightExponent p w).eqTrans (ite_of_zero Prf.hyp0)
    have atZero (base : PTm k) : Δ ⊢[PRAAx] pw base e ≐ succ zero :=
      (congrAp2 powF e0 (.eqRefl base)).eqTrans (pw_zero base)
    have low := (readDyadic read.andE₁).wk.eqTrans (atZero _)
    have high := (readDyadic read.andE₂).wk.eqTrans (atZero _)
    have mid := f.wk.eqTrans (atZero _)
    exact .andI (le_congr low.eqSymm mid.eqSymm (le_refl _))
      (le_congr mid.eqSymm high.eqSymm (le_refl _))
  · let Δ := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
    have hp : Δ ⊢[PRAAx] le (succ zero) p :=
      le_trans le_one_two (test_facts (Common.one_le_of_pos Prf.hyp0)).andE₁
    have hlo : Δ ⊢[PRAAx] le S X :=
      blog_le_of_succ (Common.pos_of_one_le (pw_one_le hp D))
    refine .andI (le_congr (readDyadic read.andE₁).wk.eqSymm f.wk.eqSymm (pw_le_pw e hlo)) ?_
    have hu : Δ ⊢[PRAAx] le X (pw (num 2) (ceilTm X)) := by
      refine .orE (lt_or_le S X) ?_ ?_
      · have eq0 : (lt S X :: Δ) ⊢[PRAAx] ceilTest X ≐ zero :=
          mul_eq_zero_of_right (leBit_of_lt Prf.hyp0)
        have rd : (lt S X :: Δ) ⊢[PRAAx] ceilTm X ≐ succ b :=
          (ite_of_zero eq0).eqTrans (succ_eq_add_one b).eqSymm
        exact le_congr (.eqRefl _) (congrAp2 powF rd.eqSymm (.eqRefl _)) (le_of_lt (lt_blog_all X))
      · have eq1 : (le X S :: Δ) ⊢[PRAAx] ceilTest X ≐ succ zero :=
          (congrMul (leBit_of_le hlo.wk) (leBit_of_le Prf.hyp0)).eqTrans (one_mul _)
        have rd := ite_of_succ (X := b) (Y := b + num 1) eq1
        exact le_congr (.eqRefl _) (congrAp2 powF rd.eqSymm (.eqRefl _)) Prf.hyp0
    exact le_congr f.wk.eqSymm
      (readDyadic read.andE₂).wk.eqSymm (pw_le_pw e hu)

/-- The lower sum enclosing the literal product at scale D. -/
abbrev primeWeightLower (D : PTm k) (w : Fin 5 → PTm k) : PTm k :=
  aggAt .total lowerPrimeWeight (w 4 + num 1) (Fin.cases D w)
/-- The upper sum enclosing the literal product at scale D. -/
abbrev primeWeightUpper (D : PTm k) (w : Fin 5 → PTm k) : PTm k :=
  aggAt .total upperPrimeWeight (w 4 + num 1) (Fin.cases D w)

/-- The two weighted finite sums enclose the D-th power of the compiled product. -/
theorem prime_product_weight_bounds (D : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] le (pw (num 2) (primeWeightLower D w)) (pw (app primeProduct w) D) ⋏
      le (pw (app primeProduct w) D) (pw (num 2) (primeWeightUpper D w)) := by
  have h := agg_dyadic_bounds (Γ := Γ) outerBody lowerPrimeWeight upperPrimeWeight
    w (Fin.cases D w) (Fin.cases D w) (w 4 + num 1) D (by
      erw [shift_fin_cases D w]
      exact prime_weight_enclosure _ _ _)
  have read := congrAp2 powF (Prf.eqRefl D) (readPrimeProduct (Γ := Γ) w).eqSymm
  exact .andI (le_congr (.eqRefl _) read h.andE₁) (le_congr read (.eqRefl _) h.andE₂)

private abbrev highArgs (d t : PTm k) : Fin 5 → PTm k :=
  five (degreeTm d) zero zero (succ zero) (num 2 * cutoffTm t)

/-- The two additive bounds at scale D for the literal upper-cutoff table.
The strict comparison keeps the original half-open upper endpoint. -/
abbrev weightedWindow (D d t : PTm k) : Fm PTm k :=
  le (monus (windowCenter d t) (windowRadius d t) * D) (primeWeightLower D (highArgs d t)) ⋏
  lt (primeWeightUpper D (highArgs d t)) (succ (windowCenter d t + windowRadius d t) * D)

/-- The additive comparisons imply the exact window with its original endpoints. -/
theorem window_of_weighted_bounds (D d t : PTm k)
    (hD : Γ ⊢[PRAAx] le (succ zero) D) (h : Γ ⊢[PRAAx] weightedWindow D d t) :
    Γ ⊢[PRAAx] exactWindow d t := by
  let lo := monus (windowCenter d t) (windowRadius d t)
  let hi := succ (windowCenter d t + windowRadius d t)
  have bounds := prime_product_weight_bounds (Γ := Γ) D (highArgs d t)
  refine .andI (le_of_positive_pw_le hD ?_) (lt_of_pw_lt (D := D) ?_)
  · exact le_congr (pw_pow (num 2) lo D).eqSymm (.eqRefl _)
      (le_trans (pw_le_pw_exp le_one_two h.andE₁) bounds.andE₁)
  · have hhi : Γ ⊢[PRAAx] lt (pw (num 2) (primeWeightUpper D (highArgs d t))) (pw (num 2) (hi * D)) :=
      lt_of_lt_of_le (pw_two_lt_succ _) (pw_le_pw_exp le_one_two h.andE₂)
    exact lt_congr (.eqRefl _) (pw_pow (num 2) hi D).eqSymm (lt_of_le_of_lt bounds.andE₂ hhi)

/-- Finite weighted bounds above both cutoffs suffice for the closed GRH sentence. -/
theorem grh_of_weighted_sieve_window (D : PTm 2)
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      (le (succ zero) D ⋏ weightedWindow D (var 1) (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_sieve_window (.impI (let w := Prf.impE h.wk Prf.hyp0
    window_of_weighted_bounds D (var 1) (var 0) w.andE₁ w.andE₂))


private abbrev lowArgs (d t : PTm k) : Fin 5 → PTm k :=
  five (degreeTm d) zero zero (succ zero) (cutoffTm t)

private abbrev lowProduct (d t : PTm k) : PTm k := app primeProduct (lowArgs d t)

/-- Two sufficient bounds on the dyadic weighted difference, using only the
two finite tables. The forward margin pays for taking the lower product's
floor twice; the allowance is the exact window radius. -/
abbrev weightedGap (D d t : PTm k) : Fm PTm k :=
  let a := lowArgs d t
  let b := highArgs d t
  let budget := windowRadius d t * D
  le (D + primeWeightUpper D b) (primeWeightLower D a + primeWeightLower D a + budget) ⋏
  le (primeWeightUpper D a + primeWeightUpper D a) (primeWeightLower D b + budget)

/-- Clear the common positive power in a raw ratio certified by dyadic weights. -/
theorem ratio_of_weight_bounds {D X Y low high R : PTm k}
    (hD : Γ ⊢[PRAAx] le (succ zero) D) (hX : Γ ⊢[PRAAx] le (pw X D) (pw (num 2) high))
    (hY : Γ ⊢[PRAAx] le (pw (num 2) low) (pw Y D))
    (hgap : Γ ⊢[PRAAx] le high (low + R * D)) : Γ ⊢[PRAAx] le X (Y * pw (num 2) R) := by
  refine le_of_positive_pw_le hD (le_trans hX (le_trans (pw_le_pw_exp le_one_two hgap) ?_))
  have e := (pw_mul_bases (Γ := Γ) Y (pw (num 2) R) D).eqTrans
    (congrMul (.eqRefl _) (pw_pow (num 2) R D))
  exact le_congr (pw_add (num 2) low (R * D)).eqSymm e.eqSymm (mul_le_mul_right _ hY)

/-- The two finite comparisons give both raw product ratios at the window radius. -/
theorem ratios_of_weighted_gap (D d t : PTm k) (hD : Γ ⊢[PRAAx] le (succ zero) D)
    (h : Γ ⊢[PRAAx] weightedGap D d t) :
    Γ ⊢[PRAAx] le (num 2 * windowProduct d t)
        ((lowProduct d t * lowProduct d t) * pw (num 2) (windowRadius d t)) ⋏
      le (lowProduct d t * lowProduct d t) (windowProduct d t * pw (num 2) (windowRadius d t)) := by
  have lo := prime_product_weight_bounds (Γ := Γ) D (lowArgs d t)
  have hi := prime_product_weight_bounds (Γ := Γ) D (highArgs d t)
  have sq := (pw_mul_bases (Γ := Γ) (lowProduct d t) (lowProduct d t) D).eqSymm
  have hiTwice := le_congr (pw_mul_bases (Γ := Γ) (num 2) (windowProduct d t) D).eqSymm
    (pw_add _ _ _).eqSymm (mul_le_mul_left (pw (num 2) D) hi.andE₂)
  have loSq := le_congr (pw_add _ _ _).eqSymm sq (Common.mul_le_mul lo.andE₁ lo.andE₁)
  have upSq := le_congr sq (pw_add _ _ _).eqSymm (Common.mul_le_mul lo.andE₂ lo.andE₂)
  exact .andI (ratio_of_weight_bounds hD hiTwice loSq h.andE₁)
    (ratio_of_weight_bounds hD upSq hi.andE₁ h.andE₂)

/-- The signed comparisons of the two finite tables imply the exact window. -/
theorem window_of_weighted_gap (D d t : PTm k) (hD : Γ ⊢[PRAAx] le (succ zero) D)
    (h : Γ ⊢[PRAAx] weightedGap D d t) : Γ ⊢[PRAAx] exactWindow d t := by
  have ratios := ratios_of_weighted_gap D d t hD h
  have rdLo := readLogProduct (Γ := Γ) (degreeTm d) (cutoffTm t)
  have rdHi := readLogProduct (Γ := Γ) (degreeTm d) (num 2 * cutoffTm t)
  have twice := (congrAdd rdLo rdLo).eqSymm
  have upper := le_congr rdHi.eqSymm (congrAdd twice (.eqRefl _)) (bits_forward ratios.andE₁)
  have lower := le_congr twice (congrAdd rdHi.eqSymm (.eqRefl _)) (bits_backward ratios.andE₂)
  have gap := LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff.absd_le upper lower
  exact window_of_excess d t ((readExcess d t).eqTrans (le_trans (sq_le_sq gap) (isqrt_le _)))

/-- A derivation of the two signed weighted gaps above both cutoffs gives GRH. -/
theorem grh_of_weighted_sieve_gap (D : PTm 2)
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      (le (succ zero) D ⋏ weightedGap D (var 1) (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_sieve_window (.impI (let gap := Prf.impE h.wk Prf.hyp0
    window_of_weighted_gap D (var 1) (var 0) gap.andE₁ gap.andE₂))


/-- A running total lies below a term that starts nonnegative and increases by
at least each summand. -/
theorem agg_sum_le_of_steps {name : String} {ctx : List String}
    (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) (N : PTm k) (T : PTm (k + 1))
    (h : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (T + bodyAt body (var 0) (fun i => Syn.shift (w i))) (Syn.subst (Syn.repl (succ (var 0))) T)) :
    Γ ⊢[PRAAx] le (aggAt .total body N w) (Syn.subst (Syn.inst N) T) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let P : Fm PTm (k + 1) := le (aggAt .total body (var 0) ws) T
  suffices hP : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    simpa only [P, ws, subst_le, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hP
  refine qfIndUpTo (P := P) N (le_QF _ _) ?_ ?_
  · simp only [P, ws, subst_le, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact le_congr (agg_zero_total body w).eqSymm (.eqRefl _) (zero_le _)
  · simp only [P, ws, subst_le, subst_aggAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI (le_congr (agg_sum_succ body (var 0) ws).eqSymm (.eqRefl _) ?_)
    exact le_trans (add_le_add_right _ (Prf.hyp1 (φ := P)))
      (h.weaken (List.cons_subset_cons _ (List.subset_cons_self P _)))

private theorem inner_exponent_le (i p m x : PTm k)
    (hp : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    Γ ⊢[PRAAx] le (bodyAt innerWeightExponent i (Fin.cases p (five m zero zero (succ zero) x))) m :=
  le_congr (readInnerWeightExponent _ _).eqSymm (.eqRefl _)
    (ite_le (degree_inst degree_bound_closed m p (i + num 1) hp) (zero_le m))

private theorem shift_literal_args (p m x : PTm k) :
    (fun i : Fin 6 => Syn.shift (Fin.cases p (five m zero zero (succ zero) x) i)) =
      (Fin.cases (Syn.shift p) (five (Syn.shift m) zero zero (succ zero) (Syn.shift x)) :
        Fin 6 → PTm (k + 1)) := by
  funext i
  fin_cases i <;> first
    | rfl
    | change Syn.shift (zero : PTm k) = zero; simp [Syn.shift]
    | change Syn.shift (succ (zero : PTm k)) = succ zero; simp [Syn.shift]

/-- Each selected exponent is at most m, and there are at most blog(x) slots. -/
theorem outer_weight_exponent_le (p m x : PTm k) :
    Γ ⊢[PRAAx] le (bodyAt outerWeightExponent p (five m zero zero (succ zero) x)) (m * blog x) := by
  let w := five m zero zero (succ zero) x
  refine le_congr (readOuterWeightExponent p w).eqSymm (.eqRefl _) ?_
  refine .orE (zero_or_succ (ap1 primeCode p))
    (le_congr (ite_of_zero Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)) ?_
  let Δ := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
  have hp : Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode p) := Common.one_le_of_pos Prf.hyp0
  have hp' : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p)) := by
    simpa only [Syn.shift, subst_ap1] using (Order.shift_one_le hp)
  let T : PTm (k + 1) := Syn.shift m * var 0
  have h := agg_sum_le_of_steps (Γ := Δ) innerWeightExponent (Fin.cases p w) (blog x) T (by
    simp only [T, PTm.subst_mul, subst_repl_shift, Syn.subst_var, Syn.repl_zero]
    erw [shift_literal_args p m x]
    exact le_congr (.eqRefl _) (mul_succ _ _).eqSymm
      (add_le_add_left _ (inner_exponent_le _ _ _ _ hp'.wk)))
  have done : Δ ⊢[PRAAx] le (aggAt .total innerWeightExponent (blog x) (Fin.cases p w)) (m * blog x) := by
    simpa only [T, PTm.subst_mul, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h
  exact le_congr (ite_of_succ Prf.hyp0).eqSymm (.eqRefl _) done

private theorem ceil_rounding (x : PTm k) :
    Γ ⊢[PRAAx] le (blog x) (ceilTm x) ⋏ le (ceilTm x) (blog x + num 1) := by
  refine .orE (zero_or_succ (ceilTest x)) ?_ ?_
  · have e : ((ceilTest x ≐ zero) :: Γ) ⊢[PRAAx] ceilTm x ≐ blog x + num 1 :=
      ite_of_zero Prf.hyp0
    exact .andI (le_congr (.eqRefl _) e.eqSymm (le_add_right _ _))
      (le_congr e.eqSymm (.eqRefl _) (le_refl _))
  · have e : ((ceilTest x ≐ succ (pred (ceilTest x))) :: Γ) ⊢[PRAAx] ceilTm x ≐ blog x :=
      ite_of_succ Prf.hyp0
    exact .andI (le_congr (.eqRefl _) e.eqSymm (le_refl _))
      (le_congr e.eqSymm (.eqRefl _) (le_add_right _ _))

private theorem prime_weight_rounding (p D m x : PTm k) :
    let w := five m zero zero (succ zero) x
    let lower := bodyAt lowerPrimeWeight p (Fin.cases D w)
    let upper := bodyAt upperPrimeWeight p (Fin.cases D w)
    Γ ⊢[PRAAx] le lower upper ⋏ le upper (lower + m * blog x) := by
  let w := five m zero zero (succ zero) x
  let e := bodyAt outerWeightExponent p w
  let z := pw p D
  have read := readPrimeWeights (Γ := Γ) p D w
  have round := ceil_rounding (Γ := Γ) z
  refine .andI (le_congr read.andE₁.eqSymm read.andE₂.eqSymm (mul_le_mul_left e round.andE₁)) ?_
  have upper := mul_le_mul_left e round.andE₂
  have sum := (mul_add (Γ := Γ) e (blog z) (num 1)).eqTrans (congrAdd (.eqRefl _) (Common.mul_one_right e))
  exact le_congr read.andE₂.eqSymm (congrAdd read.andE₁.eqSymm (.eqRefl _))
    (le_trans (le_congr (.eqRefl _) sum upper) (add_le_add_left _ (outer_weight_exponent_le p m x)))

private theorem agg_sum_le_add {name : String} {ctx : List String}
    (f g : E (name :: ctx)) (w : Fin ctx.length → PTm k) (N C : PTm k)
    (h : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt f (var 0) (fun i => Syn.shift (w i)))
        (bodyAt g (var 0) (fun i => Syn.shift (w i)) + Syn.shift C)) :
    Γ ⊢[PRAAx] le (aggAt .total f N w) (aggAt .total g N w + C * N) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let T := aggAt .total g (var 0) ws + Syn.shift C * var 0
  have result := agg_sum_le_of_steps f w N T (by
    simp only [T, ws, PTm.subst_add, PTm.subst_mul, subst_aggAt, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine le_congr (.eqRefl _) ?_ (add_le_add_left T h)
    exact (by dsimp only [T]; ipra_ring : _ ⊢[PRAAx]
      T + (bodyAt g (var 0) ws + Syn.shift C) ≐
        (aggAt .total g (var 0) ws + bodyAt g (var 0) ws) +
          (Syn.shift C * var 0 + Syn.shift C)) |>.eqTrans
      (congrAdd (agg_sum_succ g (var 0) ws).eqSymm (mul_succ _ _).eqSymm))
  simpa only [T, ws, PTm.subst_add, PTm.subst_mul, subst_aggAt, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using result

/-- Upper bound for the sum of rounding errors at cutoff x. -/
abbrev weightRoundingCost (m x : PTm k) : PTm k := (m * blog x) * (x + num 1)

/-- The upper table costs at most one unit per selected exponent.
The displayed bound uses the closed degree budget and is independent of D. -/
theorem prime_weight_rounding_bounds (D m x : PTm k) :
    let w := five m zero zero (succ zero) x
    Γ ⊢[PRAAx] le (primeWeightLower D w) (primeWeightUpper D w) ⋏
      le (primeWeightUpper D w) (primeWeightLower D w + weightRoundingCost m x) := by
  let w := five m zero zero (succ zero) x
  let N := x + num 1
  have point := prime_weight_rounding
    (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (var 0) (Syn.shift D) (Syn.shift m) (Syn.shift x)
  refine .andI ?_ ?_
  · have low := agg_sum_le_add (Γ := Γ) lowerPrimeWeight upperPrimeWeight (Fin.cases D w) N zero (by
      erw [shift_literal_args D m x]
      have z : Syn.shift (zero : PTm k) = zero := by simp [Syn.shift]
      rw [z]
      exact le_congr (.eqRefl _) (add_zero _).eqSymm point.andE₁)
    exact le_congr (.eqRefl _) ((congrAdd (.eqRefl _) (zero_mul N)).eqTrans (add_zero _)) low
  · exact agg_sum_le_add upperPrimeWeight lowerPrimeWeight (Fin.cases D w) N (m * blog x) (by
      erw [shift_literal_args D m x]
      have hs : Syn.shift (m * blog x) = Syn.shift m * blog (Syn.shift x) := by
        simp only [Syn.shift, PTm.subst_mul, blog, subst_ap1]
      rw [hs]
      exact point.andE₂)

private abbrev atLowRoundingCost (d t : PTm k) :=
  weightRoundingCost (degreeTm d) (cutoffTm t)

private abbrev atHighRoundingCost (d t : PTm k) :=
  weightRoundingCost (degreeTm d) (num 2 * cutoffTm t)

/-- Explicit precision that absorbs the upper-cutoff error or twice the
lower-cutoff error in one unit of the window radius. -/
abbrev windowWeightPrecision (d t : PTm k) : PTm k :=
  succ (atHighRoundingCost d t + (atLowRoundingCost d t + atLowRoundingCost d t))

/-- The two additive comparisons can use only the lower finite tables at the
explicit precision, with Q reserved for the analytic estimate. -/
abbrev lowerWeightGap (Q d t : PTm k) : Fm PTm k :=
  let D := windowWeightPrecision d t
  let a := primeWeightLower D (lowArgs d t)
  let b := primeWeightLower D (highArgs d t)
  le b (a + a + Q * D) ⋏ le (a + a) (b + Q * D)

private theorem reserve_rounding {a b A B lo hi D Q R : PTm k}
    (hr : Γ ⊢[PRAAx] le (Q + num 2) R)
    (forward : Γ ⊢[PRAAx] le b (a + a + Q * D))
    (backward : Γ ⊢[PRAAx] le (a + a) (b + Q * D))
    (rlo : Γ ⊢[PRAAx] le A (a + lo)) (rhi : Γ ⊢[PRAAx] le B (b + hi))
    (hlo : Γ ⊢[PRAAx] le (lo + lo) D) (hhi : Γ ⊢[PRAAx] le hi D) :
    Γ ⊢[PRAAx] le (D + B) (a + a + R * D) ⋏ le (A + A) (b + R * D) := by
  refine .andI ?_ ?_
  · ipra_le sl forward + sl rhi + sl hhi + sl hr * 𝔞 D
  · ipra_le sl backward + 2 * sl rlo + sl hlo + sl hr * 𝔞 D + 𝔞 D

/-- A two-unit radius reserve pays both table rounding and the forward floor
margin. The original weighted-gap target is unchanged. -/
theorem weighted_gap_of_lower_weight_gap (Q d t : PTm k)
    (hr : Γ ⊢[PRAAx] le (Q + num 2) (windowRadius d t))
    (h : Γ ⊢[PRAAx] lowerWeightGap Q d t) :
    Γ ⊢[PRAAx] weightedGap (windowWeightPrecision d t) d t := by
  let D := windowWeightPrecision d t
  let lo := atLowRoundingCost d t
  let hi := atHighRoundingCost d t
  have hlo : Γ ⊢[PRAAx] le (lo + lo) D :=
    le_trans (le_add_left _ _) (le_succ_self _)
  have hhi : Γ ⊢[PRAAx] le hi D := le_trans (le_add_right _ _) (le_succ_self _)
  have rlo := (prime_weight_rounding_bounds (Γ := Γ) D (degreeTm d) (cutoffTm t)).andE₂
  have rhi := (prime_weight_rounding_bounds (Γ := Γ) D (degreeTm d) (num 2 * cutoffTm t)).andE₂
  exact reserve_rounding hr h.andE₁ h.andE₂ rlo rhi hlo hhi

/-- An analytic bound on the lower tables at the explicit precision suffices
above both elementary cutoffs, with a two-unit reserve in the literal radius. -/
theorem grh_of_lower_weight_sieve_gap (Q : PTm 2)
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      (le (Q + num 2) (windowRadius (var 1) (var 0)) ⋏ lowerWeightGap Q (var 1) (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH := by
  refine grh_of_weighted_sieve_gap (windowWeightPrecision (var 1) (var 0)) (.impI ?_)
  have gap := Prf.impE h.wk Prf.hyp0
  exact .andI (Common.one_le_succ _) (weighted_gap_of_lower_weight_gap Q (var 1) (var 0) gap.andE₁ gap.andE₂)


/-- The literal window always has at least four units of radius. -/
theorem window_radius_four_le (d t : PTm k) : Γ ⊢[PRAAx] le (num 4) (windowRadius d t) := by
  let m := degreeTm d
  let x := cutoffTm t
  let A := budgetTm d t
  have c₁ : Γ ⊢[PRAAx] le one (m + num 1) := le_add_left _ _
  have c₂ : Γ ⊢[PRAAx] le one (zero + num 2) :=
    le_trans le_one_two (le_add_left _ _)
  have c₃ : Γ ⊢[PRAAx] le one (num 1 + blog (num 2 * x)) := le_add_right _ _
  have c₀ : Γ ⊢[PRAAx] le one (num 1000) := by ipra_le 999
  have hA : Γ ⊢[PRAAx] le one A :=
    le_congr (.eqRefl _) (readAllowance m x).eqSymm
      (Common.one_le_mul _ _ (Common.one_le_mul _ _
        (Common.one_le_mul _ _ c₀ (pw_one_le c₁ _)) (pw_one_le c₂ _)) (pw_one_le c₃ _))
  have hx : Γ ⊢[PRAAx] le (num 4 * num 4) x := by
    dsimp only [x]
    ipra_le 𝔞 t + 84
  exact Isqrt.le_of_sq_le (le_trans hx
    (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left x (Common.one_le_mul A A hA hA))))

/-- The exact radius less the two units used by the arithmetic transfer. -/
abbrev reservedRadius (d t : PTm k) : PTm k := monus (windowRadius d t) (num 2)

theorem reserved_radius_eq (d t : PTm k) :
    Γ ⊢[PRAAx] reservedRadius d t + num 2 ≐ windowRadius d t :=
  (add_comm _ _).eqTrans (eq_add_of_le (le_trans (by ipra_le 2) (window_radius_four_le d t))).eqSymm

/-- The lower-table signed estimate at the explicit precision and reserved
radius is the only remaining premise, above the two elementary cutoffs. -/
theorem grh_of_reserved_weight_sieve_gap
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      lowerWeightGap (reservedRadius (var 1) (var 0)) (var 1) (var 0)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_lower_weight_sieve_gap _ (.impI (.andI
    (le_congr (reserved_radius_eq _ _).eqSymm (.eqRefl _) (le_refl _))
    (Prf.impE h.wk Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
