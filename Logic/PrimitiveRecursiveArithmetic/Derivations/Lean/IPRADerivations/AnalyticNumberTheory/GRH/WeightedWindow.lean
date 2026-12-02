import IPRADerivations.AnalyticNumberTheory.GRH.SieveWindowEndpoint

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
in the forward ratio. The analytic estimates for these sums are premises.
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

private theorem inner_factor_as_power (i : PTm k) (e : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt innerBody i e ≐ pw (e 0) (bodyAt innerWeightExponent i e) := by
  let selected := leBit (pw (e 0) (i + num 1)) (e 5)
  let expo := app PacketPolynomial.rootDegree (six (e 1) (e 2) (e 3) (e 4) (e 0) (i + num 1))
  have read : Γ ⊢[PRAAx] bodyAt innerWeightExponent i e ≐
      sg selected * expo + monus (succ zero) selected * num 0 :=
    readIte (readLeB (readPow (readVar _ _) (readAdd (readVar _ _) (readNum _ _))) (readVar _ _))
      (readCall6 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
        (readAdd (readVar _ _) (readNum _ _))) (readNum 0 _)
  refine .orE (zero_or_succ selected) ?_ ?_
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

private theorem prime_weight_enclosure (p D : PTm k) (w : Fin 5 → PTm k) :
    let v := Fin.cases D w
    let factor := pw (bodyAt outerBody p w) D
    Γ ⊢[PRAAx] le (pw (num 2) (bodyAt lowerPrimeWeight p v)) factor ⋏
      le factor (pw (num 2) (bodyAt upperPrimeWeight p v)) := by
  dsimp only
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
  let S := pw (num 2) b
  let test := leBit S X * leBit X S
  have readC : Reads (Γ := Γ) primeCeilLog env
      (sg test * b + monus (succ zero) test * (b + num 1)) :=
    readIte (readEqB (readPow (readNum 2 _) readB) readX) readB (readAdd readB (readNum 1 _))
  have f : Γ ⊢[PRAAx] pw (bodyAt outerBody p w) D ≐ pw X e :=
    ((congrAp2 powF (.eqRefl _) (outer_factor_as_power p w)).eqTrans (pw_pow p e D)).eqTrans
      ((congrAp2 powF (mul_comm e D) (.eqRefl p)).eqTrans (pw_pow p D e).eqSymm)
  have readDyadic (a : E weightContext) (j : PTm k) (r : Reads (Γ := Γ) a env j) :
      Γ ⊢[PRAAx] pw (num 2) (bodyAt (weightExponent * a) p (Fin.cases D w)) ≐ pw (pw (num 2) j) e :=
    ((congrAp2 powF (readMul readE r) (.eqRefl _)).eqTrans
      (congrAp2 powF (mul_comm e j) (.eqRefl _))).eqTrans (pw_pow _ j e).eqSymm
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · let Δ := (ap1 primeCode p ≐ zero) :: Γ
    have e0 : Δ ⊢[PRAAx] e ≐ zero :=
      (readOuterWeightExponent p w).eqTrans (ite_of_zero Prf.hyp0)
    have atZero (base : PTm k) : Δ ⊢[PRAAx] pw base e ≐ succ zero :=
      (congrAp2 powF e0 (.eqRefl base)).eqTrans (pw_zero base)
    have low := (readDyadic _ _ readB).wk.eqTrans (atZero _)
    have high := (readDyadic _ _ readC).wk.eqTrans (atZero _)
    have mid := f.wk.eqTrans (atZero _)
    exact .andI (le_congr low.eqSymm mid.eqSymm (le_refl _))
      (le_congr mid.eqSymm high.eqSymm (le_refl _))
  · let Δ := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
    have hp : Δ ⊢[PRAAx] le (succ zero) p :=
      le_trans le_one_two (test_facts (Common.one_le_of_pos Prf.hyp0)).andE₁
    have hlo : Δ ⊢[PRAAx] le S X :=
      blog_le_of_succ (Common.pos_of_one_le (pw_one_le hp D))
    refine .andI (le_congr (readDyadic _ _ readB).wk.eqSymm f.wk.eqSymm (pw_le_pw e hlo)) ?_
    have hu : Δ ⊢[PRAAx] le X (pw (num 2) (bodyAt primeCeilLog p (Fin.cases D w))) := by
      refine .orE (lt_or_le S X) ?_ ?_
      · have eq0 : (lt S X :: Δ) ⊢[PRAAx] test ≐ zero :=
          mul_eq_zero_of_right (leBit_of_lt Prf.hyp0)
        have rd : (lt S X :: Δ) ⊢[PRAAx] bodyAt primeCeilLog p (Fin.cases D w) ≐ succ b :=
          readC.wk.wk.eqTrans ((ite_of_zero eq0).eqTrans (succ_eq_add_one b).eqSymm)
        exact le_congr (.eqRefl _) (congrAp2 powF rd.eqSymm (.eqRefl _)) (le_of_lt (lt_blog_all X))
      · have eq1 : (le X S :: Δ) ⊢[PRAAx] test ≐ succ zero :=
          (congrMul (leBit_of_le hlo.wk) (leBit_of_le Prf.hyp0)).eqTrans (one_mul _)
        have rd := readC.wk.wk.eqTrans (ite_of_succ eq1)
        exact le_congr (.eqRefl _) (congrAp2 powF rd.eqSymm (.eqRefl _)) Prf.hyp0
    exact le_congr f.wk.eqSymm
      (readDyadic primeCeilLog _ (Prf.eqRefl _)).wk.eqSymm (pw_le_pw e hu)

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

private theorem ratio_of_weight_bounds {D X Y low high R : PTm k}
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
