import IPRADerivations.AnalyticNumberTheory.GRH.RootCount
import IPRADerivations.AnalyticNumberTheory.GRH.TrivialRange

/-!
# GRH in iPRA, step 48: the compiled product splits off its first layer

The compiled prime product of the sentence (`GRH/TrivialRange.readPrimeProduct`) is

    A_m(x) = Π_{p ≤ x} [p prime] Π_{j < b(x)} [p^{j+1} ≤ x] p^{rootDegree(m, 0, 0, 1, p, j+1)}.

For `m ≥ 1` and `x ≥ 2` it is the product of two factors (`prime_product_split`):

* the first layer `firstLayer' m x = Π_{p ≤ x} layerOneB'(p, m)`, a library product (`prodF`) whose
  factor is `p^{gcd(m, p − 1)}` at a prime `p` and `1` otherwise;
* the higher layers `higherLayers m x`, the packet aggregate with the outer body `outerHi`: the same
  product as `A_m(x)` with the factor at `j = 0` replaced by `1`, i.e.
  `Π_{p ≤ x} [p prime] Π_{1 ≤ j < b(x)} [p^{j+1} ≤ x] p^{rootDegree(m, 0, 0, 1, p, j+1)}`.

The steps:

1. `agg_prod_split_first`: a packet product over `j < N + 1` is its factor at `j = 0` times the
   product of a body that is `1` at `j = 0` and agrees with the original from `j = 1` on.
   `x ≥ 2` gives `b(x) ≥ 1` (`one_le_blog_of_two_le`, from `GRH/LogReading.lt_blog`).
2. At `j = 0` the factor is `p^{rootDegree(m, 0, 0, 1, p, 1)} = p^{gcd(m, p − 1)}` for `p ≤ x` passing
   the prime test (`GRH/RootCount.root_degree_one`, with `p ≥ 2` from `GRH/PrimeReading.test_facts`);
   so the factor of `p` is `layerOneB'(p, m)` times the higher factor of `p` (`outer_prime`), and both
   sides are `1` when `p` fails the test (`outer_nonprime`).
3. `agg_prod_lib_mul`: a packet product whose factors split as a library factor times a packet factor
   is the library product times the packet product (one induction, which also converts the packet
   aggregate to `prodF`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## The first layer and the higher layers -/

/-- The first-layer factor of `p` (variable 0) for the degree `m` (variable 1): `p^gcd(m, p − 1)` at a prime, else 1. -/
abbrev layerOneB' : PTm 2 :=
  succ zero + sg (ap1 primeCode (var 0)) * monus (pw (var 0) (gcd (var 1) (monus (var 0) (succ zero)))) (succ zero)
abbrev firstLayer' (m x : PTm k) : PTm k := ap2 (prodF layerOneB') (succ x) m

/-- The value of `layerOneB'` at `p` and `m`. -/
abbrev layerOneVal' (p m : PTm k) : PTm k :=
  succ zero + sg (ap1 primeCode p) * monus (pw p (gcd m (monus p (succ zero)))) (succ zero)

theorem inst_layerOneB' (p m : PTm k) : inst2 layerOneB' p m = layerOneVal' p m := by
  simp only [inst2, layerOneB', layerOneVal', sg, pw, gcd, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    subst_ap1, subst_ap2, subst_ex2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- The factor at `j` of the higher layers: the factor of `p^{j+1}` for `j ≥ 1`, and `1` at `j = 0`. -/
abbrev innerHi : E ["j", "p", "d", "H", "u", "v", "x"] := iteE (v "j") innerBody 1

/-- The higher factor of `p`: the product of `innerHi` over `j < b(x)` if `p` is prime, else `1`. -/
abbrev outerHi : E ["p", "d", "H", "u", "v", "x"] :=
  iteE (call primeCode [v "p"]) (prodTo "j" (call logCode [v "x"]) innerHi) 1

/-- `Π_{p ≤ x} [p prime] Π_{1 ≤ j < b(x)} [p^{j+1} ≤ x] p^{rootDegree(m, 0, 0, 1, p, j+1)}`, as the packet
aggregate of `outerHi` over `p < x + 1` (the factor at `j = 0` is masked to `1` by `innerHi`). -/
abbrev higherLayers (m x : PTm k) : PTm k :=
  aggAt .product outerHi (succ x) (five m zero zero (succ zero) x)

theorem readInnerHi (i : PTm k) (e : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt innerHi i e ≐ sg i * bodyAt innerBody i e + monus (succ zero) i * num 1 :=
  readIte (readVar _ _) (.eqRefl _) (readNum _ _)

theorem readOuterHi (p : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt outerHi p w ≐
      sg (ap1 primeCode p) * aggAt .product innerHi (blog (w 4)) (Fin.cases p w) +
        monus (succ zero) (ap1 primeCode p) * num 1 :=
  readIte (readCall1 primeCode (readVar _ _))
    (readAgg .product "j" innerHi (readCall1 logCode (readVar _ _))) (readNum 1 _)

/-! ## Small facts -/

theorem mul_mul_swap_mid (a b c d : PTm k) : Γ ⊢[PRAAx] a * b * (c * d) ≐ a * c * (b * d) := by
  ipra_ring

/-- Congruence of a six-argument call in its last argument. -/
theorem six_last_congr (f : PR 6) (a b c d e : PTm k) {s t : PTm k} (h : Γ ⊢[PRAAx] s ≐ t) :
    Γ ⊢[PRAAx] app f (six a b c d e s) ≐ app f (six a b c d e t) := by
  refine congrApp _ (fun i => ?_)
  rcases casesSix i with h' | h' | h' | h' | h' | h' <;> subst i
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _
  · exact h

/-- Congruence of a running aggregate in its bound. -/
theorem aggAt_bound_congr (kind : Aggregate) {name : String} (body : E (name :: ctx))
    (w : Fin ctx.length → PTm k) {J J' : PTm k} (h : Γ ⊢[PRAAx] J ≐ J') :
    Γ ⊢[PRAAx] aggAt kind body J w ≐ aggAt kind body J' w := by
  refine congrApp _ (fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h
  · exact .eqRefl _

/-- `x ≥ 2` gives `b(x) ≥ 1`. -/
theorem one_le_blog_of_two_le {x : PTm k} (hx : Γ ⊢[PRAAx] le (num 2) x) :
    Γ ⊢[PRAAx] le (succ zero) (blog x) := by
  have hX : Γ ⊢[PRAAx] x ≐ succ (pred x) := Common.pos_of_one_le (le_trans le_one_two hx)
  have e : Γ ⊢[PRAAx] blog (succ (pred x)) ≐ blog x := (congrAp1 logCode hX).eqSymm
  have hlt : Γ ⊢[PRAAx] lt x (pw (num 2) (succ (blog x))) :=
    lt_congr hX.eqSymm (congrAp2 powF (congrSucc e) (.eqRefl _)) (lt_blog (pred x))
  refine .orE (zero_or_succ (blog x)) ?_ ?_
  · -- `b(x) = 0` would give `x < 2^1 = 2`.
    have hz : ((blog x ≐ zero) :: Γ) ⊢[PRAAx] blog x ≐ zero := Prf.hyp0
    have h2 : ((blog x ≐ zero) :: Γ) ⊢[PRAAx] pw (num 2) (succ (blog x)) ≐ num 2 :=
      (congrAp2 powF (congrSucc hz) (.eqRefl _)).eqTrans (pw_one (num 2))
    exact le_lt_absurd _ hx.wk (lt_congr (.eqRefl _) h2 hlt.wk)
  · have hs : ((blog x ≐ succ (pred (blog x))) :: Γ) ⊢[PRAAx] blog x ≐ succ (pred (blog x)) := Prf.hyp0
    exact le_congr (.eqRefl _) hs.eqSymm (Order.succ_le_succ (zero_le _))

/-! ## Step 1: splitting off the factor at `j = 0` -/

/-- A packet product over `j < N + 1` is its factor at `0` times the product of a body that is `1`
at `0` and agrees with the original body at every `j + 1`. -/
theorem agg_prod_split_first {name : String} (body body2 : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (N : PTm k) (h0 : Γ ⊢[PRAAx] bodyAt body2 zero w ≐ succ zero)
    (hs : (Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt body2 (succ (var 0)) (fun i => Syn.shift (w i)) ≐
        bodyAt body (succ (var 0)) (fun i => Syn.shift (w i))) :
    Γ ⊢[PRAAx] aggAt .product body (succ N) w ≐ bodyAt body zero w * aggAt .product body2 (succ N) w := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let P : Fm PTm (k + 1) :=
    aggAt .product body (succ (var 0)) ws ≐
      Syn.shift (bodyAt body zero w) * aggAt .product body2 (succ (var 0)) ws
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_mul, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have a1 : Γ ⊢[PRAAx] aggAt .product body (succ zero) w ≐ bodyAt body zero w :=
      (agg_prod_succ body zero w).eqTrans
        ((congrMul (agg_zero_product body w) (.eqRefl _)).eqTrans (one_mul _))
    have a2 : Γ ⊢[PRAAx] aggAt .product body2 (succ zero) w ≐ succ zero :=
      (agg_prod_succ body2 zero w).eqTrans ((congrMul (agg_zero_product body2 w) h0).eqTrans (one_mul _))
    exact a1.eqTrans ((Common.mul_one_right _).eqSymm.eqTrans (congrMul (.eqRefl _) a2.eqSymm))
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift N) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_mul, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        aggAt .product body (succ (var 0)) ws ≐
          Syn.shift (bodyAt body zero w) * aggAt .product body2 (succ (var 0)) ws := Prf.hyp1
    have hb : (lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        bodyAt body2 (succ (var 0)) ws ≐ bodyAt body (succ (var 0)) ws :=
      hs.weaken (List.subset_cons_of_subset _ (List.subset_cons_self _ _))
    exact (agg_prod_succ body (succ (var 0)) ws).eqTrans ((congrMul ih hb.eqSymm).eqTrans
      ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (agg_prod_succ body2 (succ (var 0)) ws).eqSymm)))
  have h := qfIndAtMost (P := P) (le_refl N) trivial base step
  simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_mul, subst_cases_app, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-! ## Step 2: the factor of `p` -/

/-- `p` fails the prime test: the factor of `p` and its higher factor are `1`, and so is the
first-layer factor. -/
theorem outer_nonprime (p : PTm k) (w : Fin 5 → PTm k) (hz : Γ ⊢[PRAAx] ap1 primeCode p ≐ zero) :
    Γ ⊢[PRAAx] bodyAt outerBody p w ≐ layerOneVal' p (w 0) * bodyAt outerHi p w := by
  have hsg : Γ ⊢[PRAAx] sg (ap1 primeCode p) ≐ zero :=
    (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) hz)).eqTrans sg_zero
  have hL : Γ ⊢[PRAAx] layerOneVal' p (w 0) ≐ succ zero :=
    (congrAdd (.eqRefl _) ((congrMul hsg (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (add_zero _)
  have hO : Γ ⊢[PRAAx] bodyAt outerBody p w ≐ num 1 := (readOuter p w).eqTrans (ite_of_zero hz)
  have hH : Γ ⊢[PRAAx] bodyAt outerHi p w ≐ num 1 := (readOuterHi p w).eqTrans (ite_of_zero hz)
  exact hO.eqTrans ((one_mul (num 1)).eqSymm.eqTrans (congrMul hL.eqSymm hH.eqSymm))

set_option maxHeartbeats 800000 in
/-- `p ≤ x` passes the prime test: the factor of `p` is `p^{gcd(m, p − 1)}` times its higher factor. -/
theorem outer_prime (p : PTm k) (w : Fin 5 → PTm k)
    (h1 : w 1 = zero) (h2 : w 2 = zero) (h3 : w 3 = succ zero)
    (hq : Γ ⊢[PRAAx] ap1 primeCode p ≐ succ (pred (ap1 primeCode p)))
    (hm : Γ ⊢[PRAAx] le (succ zero) (w 0)) (hx : Γ ⊢[PRAAx] le (num 2) (w 4))
    (hpx : Γ ⊢[PRAAx] le p (w 4)) :
    Γ ⊢[PRAAx] bodyAt outerBody p w ≐ layerOneVal' p (w 0) * bodyAt outerHi p w := by
  have hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p) :=
    le_congr (.eqRefl _) hq.eqSymm (Order.succ_le_succ (zero_le _))
  have hp2 : Γ ⊢[PRAAx] le (num 2) p := Prf.andE₁ (test_facts hpc)
  -- The factor at `j = 0`: `[p ≤ x] p^{rootDegree(m, 0, 0, 1, p, 1)} = p^{gcd(m, p − 1)}`.
  have hrd : Γ ⊢[PRAAx] app PacketPolynomial.rootDegree (six (w 0) (w 1) (w 2) (w 3) p (succ zero)) ≐
      gcd (w 0) (monus p (succ zero)) := by
    rw [h1, h2, h3]
    exact root_degree_one hpc hp2 hm
  have hpw1 : Γ ⊢[PRAAx] pw p (zero + num 1) ≐ p :=
    (congrAp2 powF (zero_add (num 1)) (.eqRefl p)).eqTrans (pw_one p)
  have hle : Γ ⊢[PRAAx] le (pw p (zero + num 1)) (w 4) := le_congr hpw1.eqSymm (.eqRefl _) hpx
  have r1 : Γ ⊢[PRAAx] bodyAt innerBody zero (Fin.cases p w) ≐
      sg (leBit (pw p (zero + num 1)) (w 4)) *
          pw p (app PacketPolynomial.rootDegree (six (w 0) (w 1) (w 2) (w 3) p (zero + num 1))) +
        monus (succ zero) (leBit (pw p (zero + num 1)) (w 4)) * num 1 :=
    readInner zero (Fin.cases p w)
  have r2 : Γ ⊢[PRAAx] sg (leBit (pw p (zero + num 1)) (w 4)) *
          pw p (app PacketPolynomial.rootDegree (six (w 0) (w 1) (w 2) (w 3) p (zero + num 1))) +
        monus (succ zero) (leBit (pw p (zero + num 1)) (w 4)) * num 1 ≐
      pw p (app PacketPolynomial.rootDegree (six (w 0) (w 1) (w 2) (w 3) p (zero + num 1))) :=
    ite_of_succ (X := pw p (app PacketPolynomial.rootDegree (six (w 0) (w 1) (w 2) (w 3) p (zero + num 1))))
      (Y := num 1) (leBit_of_le hle)
  have r3 : Γ ⊢[PRAAx] pw p (app PacketPolynomial.rootDegree (six (w 0) (w 1) (w 2) (w 3) p (zero + num 1))) ≐
      pw p (gcd (w 0) (monus p (succ zero))) :=
    congrAp2 powF ((six_last_congr PacketPolynomial.rootDegree (w 0) (w 1) (w 2) (w 3) p
      (zero_add (num 1))).eqTrans hrd) (.eqRefl p)
  have hfirst : Γ ⊢[PRAAx] bodyAt innerBody zero (Fin.cases p w) ≐ pw p (gcd (w 0) (monus p (succ zero))) :=
    r1.eqTrans (r2.eqTrans r3)
  -- The first-layer factor at a prime: `1 + (p^g ∸ 1) = p^g`.
  have hsg : Γ ⊢[PRAAx] sg (ap1 primeCode p) ≐ succ zero :=
    (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) hq)).eqTrans (sg_succ _)
  have hp1 : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hpg : Γ ⊢[PRAAx] le (succ zero) (pw p (gcd (w 0) (monus p (succ zero)))) := pw_one_le hp1 _
  have hL : Γ ⊢[PRAAx] layerOneVal' p (w 0) ≐ pw p (gcd (w 0) (monus p (succ zero))) :=
    (congrAdd (.eqRefl _) ((congrMul hsg (.eqRefl _)).eqTrans (one_mul _))).eqTrans (eq_add_of_le hpg).eqSymm
  -- The inner product over `j < b(x) = (b(x) ∸ 1) + 1` splits off its factor at `j = 0`.
  have hB : Γ ⊢[PRAAx] blog (w 4) ≐ succ (pred (blog (w 4))) :=
    Common.pos_of_one_le (one_le_blog_of_two_le hx)
  have hO : Γ ⊢[PRAAx] bodyAt outerBody p w ≐
      aggAt .product innerBody (succ (pred (blog (w 4)))) (Fin.cases p w) :=
    (readOuter p w).eqTrans ((ite_of_succ hq).eqTrans (aggAt_bound_congr .product innerBody (Fin.cases p w) hB))
  have hH : Γ ⊢[PRAAx] bodyAt outerHi p w ≐
      aggAt .product innerHi (succ (pred (blog (w 4)))) (Fin.cases p w) :=
    (readOuterHi p w).eqTrans ((ite_of_succ hq).eqTrans (aggAt_bound_congr .product innerHi (Fin.cases p w) hB))
  have h0 : Γ ⊢[PRAAx] bodyAt innerHi zero (Fin.cases p w) ≐ succ zero :=
    (readInnerHi zero (Fin.cases p w)).eqTrans (ite_of_zero (.eqRefl _))
  have hsplit := agg_prod_split_first (Γ := Γ) innerBody innerHi (Fin.cases p w) (pred (blog (w 4))) h0
    ((readInnerHi _ _).eqTrans (ite_of_succ (.eqRefl _)))
  exact hO.eqTrans (hsplit.eqTrans (congrMul (hfirst.eqTrans hL.eqSymm) hH.eqSymm))

/-- The factor of every `p ≤ x` is its first-layer factor times its higher factor. -/
theorem outer_split (p : PTm k) (w : Fin 5 → PTm k)
    (h1 : w 1 = zero) (h2 : w 2 = zero) (h3 : w 3 = succ zero)
    (hm : Γ ⊢[PRAAx] le (succ zero) (w 0)) (hx : Γ ⊢[PRAAx] le (num 2) (w 4))
    (hpx : Γ ⊢[PRAAx] le p (w 4)) :
    Γ ⊢[PRAAx] bodyAt outerBody p w ≐ inst2 layerOneB' p (w 0) * bodyAt outerHi p w := by
  rw [inst_layerOneB']
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · exact outer_nonprime p w Prf.hyp0
  · exact outer_prime p w h1 h2 h3 Prf.hyp0 hm.wk hx.wk hpx.wk

/-! ## Step 3: the product of products -/

/-- A packet product whose factors are a library factor times a packet factor is the library
product times the packet product. -/
theorem agg_prod_lib_mul {name : String} (body body2 : E (name :: ctx)) (g : PTm 2)
    (w : Fin ctx.length → PTm k) (x J : PTm k)
    (hf : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt body (var 0) (fun l => Syn.shift (w l)) ≐
        inst2 g (var 0) (Syn.shift x) * bodyAt body2 (var 0) (fun l => Syn.shift (w l))) :
    Γ ⊢[PRAAx] aggAt .product body J w ≐ ap2 (prodF g) J x * aggAt .product body2 J w := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) :=
    aggAt .product body (var 0) ws ≐ ap2 (prodF g) (var 0) (Syn.shift x) * aggAt .product body2 (var 0) ws
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_mul, subst_cases_app, subst_ap2, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    exact (agg_zero_product body w).eqTrans ((one_mul (succ zero)).eqSymm.eqTrans
      (congrMul (prod_zero g x).eqSymm (agg_zero_product body2 w).eqSymm))
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_mul, subst_cases_app, subst_ap2,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        aggAt .product body (var 0) ws ≐
          ap2 (prodF g) (var 0) (Syn.shift x) * aggAt .product body2 (var 0) ws := Prf.hyp1
    have hb : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        bodyAt body (var 0) ws ≐ inst2 g (var 0) (Syn.shift x) * bodyAt body2 (var 0) ws :=
      hf.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))
    have sw : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        ap2 (prodF g) (var 0) (Syn.shift x) * aggAt .product body2 (var 0) ws *
            (inst2 g (var 0) (Syn.shift x) * bodyAt body2 (var 0) ws) ≐
          ap2 (prodF g) (var 0) (Syn.shift x) * inst2 g (var 0) (Syn.shift x) *
            (aggAt .product body2 (var 0) ws * bodyAt body2 (var 0) ws) :=
      mul_mul_swap_mid _ _ _ _
    exact (agg_prod_succ body (var 0) ws).eqTrans ((congrMul ih hb).eqTrans (sw.eqTrans
      (congrMul (prod_succ g (var 0) (Syn.shift x)).eqSymm (agg_prod_succ body2 (var 0) ws).eqSymm)))
  have h := qfIndAtMost (P := P) (le_refl J) trivial base step
  simp only [P, ws, aggAt, Fm.subst_eq, PTm.subst_mul, subst_cases_app, subst_ap2, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-! ## Step 4: the split -/

/-- For `m ≥ 1` and `x ≥ 2`: `A_m(x) = firstLayer'(m, x) · higherLayers(m, x)`. -/
theorem prime_product_split (m x : PTm k) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hx : Γ ⊢[PRAAx] le (num 2) x) :
    Γ ⊢[PRAAx] app primeProduct (five m zero zero (succ zero) x) ≐ firstLayer' m x * higherLayers m x := by
  let w5 : Fin 5 → PTm k := five m zero zero (succ zero) x
  have hb : Γ ⊢[PRAAx] aggAt .product outerBody (x + num 1) w5 ≐ aggAt .product outerBody (succ x) w5 :=
    aggAt_bound_congr .product outerBody w5 (succ_eq_add_one x).eqSymm
  have hf : (lt (var 0) (Syn.shift (succ x)) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt outerBody (var 0) (fun l => Syn.shift (w5 l)) ≐
        inst2 layerOneB' (var 0) (Syn.shift m) * bodyAt outerHi (var 0) (fun l => Syn.shift (w5 l)) := by
    have hlt : (lt (var 0) (Syn.shift (succ x)) :: Γ.map Fm.shift) ⊢[PRAAx]
        lt (var 0) (succ (Syn.shift x)) := Prf.hyp0
    exact outer_split (var 0) (fun l => Syn.shift (w5 l))
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (succ zero : PTm k) = succ zero; simp [Syn.shift])
      (Order.shift_one_le hm).wk (shift_two_le hx).wk (Order.le_of_lt_succ hlt)
  exact (readPrimeProduct w5).eqTrans (hb.eqTrans (agg_prod_lib_mul outerBody outerHi layerOneB' w5 m (succ x) hf))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
