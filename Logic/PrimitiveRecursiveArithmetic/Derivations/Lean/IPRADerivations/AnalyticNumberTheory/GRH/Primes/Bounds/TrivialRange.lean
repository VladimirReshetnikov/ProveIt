import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.ProductBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.SignedEndpoint

/-!
# GRH in iPRA, step 6: the trivial range `m > n`

The report's Lemma `tgt:trivial-bound`: when the cyclotomic degree `m = d₀ + 1` exceeds the
cutoff `n = t + 100`, the literal sentence holds without any analytic estimate. Every prime
power `p^k ≤ y` contributes a factor `p^{e}` to the compiled product `A_m(y)`, with exponent
`e = rootDegree(m, 0, 0, 1, p, k) ≤ m`. So `A_m(y)` is at most `(y^m)^{b(y)}` raised to `y + 1`, and
its binary logarithm is at most `(b(y)+1)·m·b(y)·(y+1)`. For `m > n` this is below the floor-root
price `h·A`, at both cutoffs `y = n` and `y = 2n`.

The exponent bound `rootDegree(m, 0, 0, 1, p, k) ≤ m` is part of obligation F2: the degree of
`gcd(X^m − 1, X^{p^k} − X)` over `F_p` is at most `m`. It is kept here as the open-formula
premise `degreeBound`. Everything else is derived:

* the compiled product, its body and the allowance, read inside iPRA (`readPrimeProduct`,
  `readOuter`, `readInner`, `readLogProduct`, `readAllowance`, `allowance_poly`);
* the factor and product bounds (`inner_factor_le`, `outer_factor_le`, `primeProduct_le`) and the
  logarithm bound `bits_le`;
* the two polynomial certificates `fwd_poly`, `bwd_poly` and the two signed bounds for `m > n`
  (`trivial_forward`, `trivial_backward`);
* `grh_of_degree_bound`: the closed judgment from `degreeBound` and the two signed bounds
  restricted to `m ≤ n`. `grh_of_classical_degree_bound` accepts classical-PRA derivations of
  all three, since they are quantifier-free.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## Six-argument calls -/

abbrev six {α : Type} (a b c d e f : α) : Fin 6 → α := Fin.cases a (five b c d e f)

theorem casesSix (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega

theorem readCall6 (g : PR 6) {a b c d t s : E ctx} {w} {x y z u r q : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) (hc : Reads (Γ := Γ) c w z)
    (hd : Reads (Γ := Γ) d w u) (ht : Reads (Γ := Γ) t w r) (hs : Reads (Γ := Γ) s w q) :
    Reads (Γ := Γ) (call g [a, b, c, d, t, s]) w (app g (six x y z u r q)) := by
  refine (PRA.comp g _ _).eqTrans (congrApp g ?_)
  intro i; rcases casesSix i with e | e | e | e | e | e <;> subst i <;>
    first | exact ha | exact hb | exact hc | exact hd | exact ht | exact hs

theorem subst_six {m : Nat} (σ : Fin k → PTm m) (f : PR 6) (a b c d e g : PTm k) :
    Syn.subst σ (app f (six a b c d e g)) =
      app f (six (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) (Syn.subst σ d)
        (Syn.subst σ e) (Syn.subst σ g)) := by
  simp only [five, subst_counter_app, subst_counter_args]

/-! ## The compiled prime product -/

/-- The factor `p^{e}` of the prime power `p^{j+1} ≤ x`, or `1`. -/
abbrev innerBody : E ["j", "p", "d", "H", "u", "v", "x"] :=
  iteE (leB (powE (v "p") (v "j" + 1)) (v "x"))
    (powE (v "p") (call PacketPolynomial.rootDegree [v "d", v "H", v "u", v "v", v "p", v "j" + 1])) 1

/-- The factor of `p`: the product over its powers if `p` is prime, else `1`. -/
abbrev outerBody : E ["p", "d", "H", "u", "v", "x"] :=
  iteE (call primeCode [v "p"]) (prodTo "j" (call logCode [v "x"]) innerBody) 1

theorem readPrimeProduct (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] app primeProduct w ≐ aggAt .product outerBody (w 4 + num 1) w :=
  readAgg .product "p" outerBody (readAdd (readVar _ _) (readNum _ _))

theorem readOuter (p : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt outerBody p w ≐
      sg (ap1 primeCode p) * aggAt .product innerBody (blog (w 4)) (Fin.cases p w) +
        monus (succ zero) (ap1 primeCode p) * num 1 :=
  readIte (readCall1 primeCode (readVar _ _))
    (readAgg .product "j" innerBody (readCall1 logCode (readVar _ _))) (readNum 1 _)

theorem readInner (i : PTm k) (e : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt innerBody i e ≐
      sg (leBit (pw (e 0) (i + num 1)) (e 5)) *
          pw (e 0) (app PacketPolynomial.rootDegree (six (e 1) (e 2) (e 3) (e 4) (e 0) (i + num 1))) +
        monus (succ zero) (leBit (pw (e 0) (i + num 1)) (e 5)) * num 1 :=
  readIte (readLeB (readPow (readVar _ _) (readAdd (readVar _ _) (readNum _ _))) (readVar _ _))
    (readPow (readVar _ _) (readCall6 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
      (readVar _ _) (readAdd (readVar _ _) (readNum _ _))))
    (readNum _ _)

/-- `b(A_m(x))` is the binary logarithm of the compiled product. -/
theorem readLogProduct (M X : PTm k) :
    Γ ⊢[PRAAx] bitsTm M X ≐ blog (app primeProduct (five M zero zero (succ zero) X)) :=
  readCall1 logCode (readCall5 primeProduct (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
    (readVar _ _))

theorem readAllowance (m n : PTm k) :
    Γ ⊢[PRAAx] allowTm m n ≐
      num 1000 * pw (m + num 1) (num 4) * pw (zero + num 2) (num 2) *
        pw (num 1 + blog (num 2 * n)) (num 2) :=
  readMul (readMul (readMul (readNum _ _) (readPow (readAdd (readVar _ _) (readNum _ _)) (readNum _ _)))
      (readPow (readAdd (readVar _ _) (readNum _ _)) (readNum _ _)))
    (readPow (readAdd (readNum _ _) (readCall1 logCode (readMul (readNum _ _) (readVar _ _))))
      (readNum _ _))

/-! ## Powers with numeral exponents and the allowance as a polynomial -/

theorem pw_two_eq (a : PTm k) : Γ ⊢[PRAAx] pw a (num 2) ≐ a * a := by
  have e0 : Γ ⊢[PRAAx] pw a (num 0) ≐ succ zero := pw_zero a
  have e1 : Γ ⊢[PRAAx] pw a (num 1) ≐ pw a (num 0) * a := pw_succ a (num 0)
  have e2 : Γ ⊢[PRAAx] pw a (num 2) ≐ pw a (num 1) * a := pw_succ a (num 1)
  ipra_lc natEq e2 + 𝔞 a * natEq e1 + 𝔞 a ^ 2 * natEq e0

theorem pw_four_eq (a : PTm k) : Γ ⊢[PRAAx] pw a (num 4) ≐ a * a * a * a := by
  have e0 : Γ ⊢[PRAAx] pw a (num 0) ≐ succ zero := pw_zero a
  have e1 : Γ ⊢[PRAAx] pw a (num 1) ≐ pw a (num 0) * a := pw_succ a (num 0)
  have e2 : Γ ⊢[PRAAx] pw a (num 2) ≐ pw a (num 1) * a := pw_succ a (num 1)
  have e3 : Γ ⊢[PRAAx] pw a (num 3) ≐ pw a (num 2) * a := pw_succ a (num 2)
  have e4 : Γ ⊢[PRAAx] pw a (num 4) ≐ pw a (num 3) * a := pw_succ a (num 3)
  ipra_lc natEq e4 + 𝔞 a * natEq e3 + 𝔞 a ^ 2 * natEq e2 + 𝔞 a ^ 3 * natEq e1 + 𝔞 a ^ 4 * natEq e0

/-- `A = 4000 (m+1)⁴ (1 + b(2n))²`. -/
abbrev allowPoly (m n : PTm k) : PTm k :=
  num 4000 * ((m + num 1) * (m + num 1) * (m + num 1) * (m + num 1)) *
    ((num 1 + blog (num 2 * n)) * (num 1 + blog (num 2 * n)))

theorem allowance_poly (m n : PTm k) : Γ ⊢[PRAAx] allowTm m n ≐ allowPoly m n := by
  have r := readAllowance (Γ := Γ) m n
  have e4 := pw_four_eq (Γ := Γ) (m + num 1)
  have e2 := pw_two_eq (Γ := Γ) (zero + num 2)
  have eR := pw_two_eq (Γ := Γ) (num 1 + blog (num 2 * n))
  ipra_lc natEq r +
    1000 * 𝔞 (pw (zero + num 2) (num 2)) * 𝔞 (pw (num 1 + blog (num 2 * n)) (num 2)) * natEq e4 +
    1000 * 𝔞 (m + num 1) ^ 4 * 𝔞 (pw (num 1 + blog (num 2 * n)) (num 2)) * natEq e2 +
    4000 * 𝔞 (m + num 1) ^ 4 * natEq eR

/-! ## Selection terms -/

theorem ite_of_succ {s q X Y : PTm k} (h : Γ ⊢[PRAAx] s ≐ succ q) :
    Γ ⊢[PRAAx] sg s * X + monus (succ zero) s * Y ≐ X :=
  weighted_select_left ((Common.congrSg h).eqTrans (sg_succ _))
    ((congrMonus (.eqRefl _) h).eqTrans ((succ_monus_succ _ _).eqTrans (zero_monus _)))

theorem ite_of_zero {s X Y : PTm k} (h : Γ ⊢[PRAAx] s ≐ zero) :
    Γ ⊢[PRAAx] sg s * X + monus (succ zero) s * Y ≐ Y :=
  weighted_select_right ((Common.congrSg h).eqTrans sg_zero) ((congrMonus (.eqRefl _) h).eqTrans (monus_zero _))

theorem ite_le {s X Y C : PTm k} (hX : Γ ⊢[PRAAx] le X C) (hY : Γ ⊢[PRAAx] le Y C) :
    Γ ⊢[PRAAx] le (sg s * X + monus (succ zero) s * Y) C := by
  refine .orE (zero_or_succ s) ?_ ?_
  · exact le_congr (ite_of_zero Prf.hyp0).eqSymm (.eqRefl _) hY.wk
  · exact le_congr (ite_of_succ Prf.hyp0).eqSymm (.eqRefl _) hX.wk

/-! ## The exponent bound (part of F2) -/

/-- `primeCode(p) ≥ 1` gives `rootDegree(m, 0, 0, 1, p, j) ≤ m`; variables `2 = m`, `1 = p`,
`0 = j`. The prime test is needed: over `Z/8` the four divisors `X − 1, X − 3, X − 5, X − 7` of
`X² − 1` are monic, of degree one and pairwise distinct, so the count would exceed `m = 2`. The
compiled product reads the exponent only at primes, so the restriction costs nothing. -/
abbrev degreeBound : Fm PTm 3 :=
  le (succ zero) (ap1 primeCode (var 1)) ⟶
    le (app PacketPolynomial.rootDegree (six (var 2) zero zero (succ zero) (var 1) (var 0))) (var 2)

theorem degree_inst (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (m p j : PTm k)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    Γ ⊢[PRAAx] le (app PacketPolynomial.rootDegree (six m zero zero (succ zero) p j)) m := by
  have h := inst (Γ := Γ) hdeg ![j, p, m]
  simp only [degreeBound, Fm.subst_imp, subst_le, subst_ap1, subst_six, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact .impE h hpc

/-! ## Factor and product bounds -/

theorem inner_factor_le (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (i : PTm k)
    (e : Fin 6 → PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) (e 5))
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode (e 0)))
    (h2 : e 2 = zero) (h3 : e 3 = zero) (h4 : e 4 = succ zero) :
    Γ ⊢[PRAAx] le (bodyAt innerBody i e) (pw (e 5) (e 1)) := by
  have hrd : Γ ⊢[PRAAx]
      le (app PacketPolynomial.rootDegree (six (e 1) (e 2) (e 3) (e 4) (e 0) (i + num 1))) (e 1) := by
    rw [h2, h3, h4]; exact degree_inst hdeg (e 1) (e 0) (i + num 1) hpc
  refine le_congr (readInner i e).eqSymm (.eqRefl _) ?_
  refine .orE (lt_or_le (e 5) (pw (e 0) (i + num 1))) ?_ ?_
  · have hlt : (lt (e 5) (pw (e 0) (i + num 1)) :: Γ) ⊢[PRAAx] lt (e 5) (pw (e 0) (i + num 1)) :=
      Prf.hyp0
    exact le_congr (ite_of_zero (leBit_of_lt hlt)).eqSymm (.eqRefl _) (pw_one_le hx.wk (e 1))
  · have hle : (le (pw (e 0) (i + num 1)) (e 5) :: Γ) ⊢[PRAAx] le (pw (e 0) (i + num 1)) (e 5) :=
      Prf.hyp0
    have hp : (le (pw (e 0) (i + num 1)) (e 5) :: Γ) ⊢[PRAAx] le (e 0) (e 5) :=
      le_trans (le_base_pw (le_add_left (succ zero) i)) hle
    exact le_congr (ite_of_succ (leBit_of_le hle)).eqSymm (.eqRefl _)
      (le_trans (pw_le_pw _ hp) (pw_le_pw_exp hx.wk hrd.wk))

/-- Bound the product over powers of `p`, with factor `1` when the prime test fails. -/
theorem prime_power_product_le (body : E ["j", "p", "d", "H", "u", "v", "x"])
    (p : PTm k) (w : Fin 5 → PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) (w 4))
    (hfactor : ∀ {Δ : List (Fm PTm (k + 1))},
      (Δ ⊢[PRAAx] le (succ zero) (Syn.shift (w 4))) →
      (Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p))) →
      (Δ ⊢[PRAAx] le (bodyAt body (var 0) (fun i => Syn.shift ((Fin.cases p w : Fin 6 → PTm k) i)))
        (pw (Syn.shift (w 4)) (Syn.shift (w 0))))) :
    Γ ⊢[PRAAx] le (sg (ap1 primeCode p) * aggAt .product body (blog (w 4)) (Fin.cases p w) +
      monus (succ zero) (ap1 primeCode p) * num 1) (pw (pw (w 4) (w 0)) (blog (w 4))) := by
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · exact le_congr (ite_of_zero Prf.hyp0).eqSymm (.eqRefl _)
      (pw_one_le (pw_one_le hx.wk (w 0)) (blog (w 4)))
  · let Δ : List (Fm PTm k) := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
    have hq : Δ ⊢[PRAAx] ap1 primeCode p ≐ succ (pred (ap1 primeCode p)) := Prf.hyp0
    have hp : Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode p) :=
      le_congr (.eqRefl _) hq.eqSymm (Order.succ_le_succ (zero_le _))
    have hps : Δ.map Fm.shift ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p)) := by
      simpa only [Syn.shift, subst_ap1] using Order.shift_one_le hp
    exact le_congr (ite_of_succ hq).eqSymm (.eqRefl _)
      (agg_prod_le (Γ := Δ) body (Fin.cases p w) (blog (w 4)) (pw (w 4) (w 0))
        (pw (Syn.shift (w 4)) (Syn.shift (w 0))) (by simp only [Syn.shift, pw, subst_ap2])
        (hfactor (Order.shift_one_le (hx.weaken (List.subset_cons_self _ _))).wk hps.wk))

theorem outer_factor_le (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (p : PTm k)
    (w : Fin 5 → PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) (w 4))
    (h1 : w 1 = zero) (h2 : w 2 = zero) (h3 : w 3 = succ zero) :
    Γ ⊢[PRAAx] le (bodyAt outerBody p w) (pw (pw (w 4) (w 0)) (blog (w 4))) := by
  refine le_congr (readOuter p w).eqSymm (.eqRefl _) (prime_power_product_le innerBody p w hx ?_)
  intro Δ hx' hp'
  exact inner_factor_le hdeg _ _ hx' hp'
    (by show Syn.shift (w 1) = zero; simp [h1, Syn.shift])
    (by show Syn.shift (w 2) = zero; simp [h2, Syn.shift])
    (by show Syn.shift (w 3) = succ zero; simp [h3, Syn.shift])

/-- `A_m(X) ≤ ((X^m)^{b(X)})^{X+1}`. -/
theorem primeProduct_le (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (M X : PTm k)
    (hx : Γ ⊢[PRAAx] le (succ zero) X) :
    Γ ⊢[PRAAx] le (app primeProduct (five M zero zero (succ zero) X))
      (pw (pw (pw X M) (blog X)) (X + num 1)) := by
  let w5 : Fin 5 → PTm k := five M zero zero (succ zero) X
  have hf : (lt (var 0) (Syn.shift (X + num 1)) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (bodyAt outerBody (var 0) (fun i => Syn.shift (w5 i)))
        (pw (pw (Syn.shift X) (Syn.shift M)) (blog (Syn.shift X))) :=
    outer_factor_le hdeg (var 0) (fun i => Syn.shift (w5 i)) (Order.shift_one_le hx).wk
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (succ zero : PTm k) = succ zero; simp [Syn.shift])
  have h := agg_prod_le (Γ := Γ) outerBody w5 (X + num 1) (pw (pw X M) (blog X))
    (pw (pw (Syn.shift X) (Syn.shift M)) (blog (Syn.shift X)))
    (by simp only [Syn.shift, pw, blog, subst_ap2, subst_ap1]) hf
  exact le_congr (readPrimeProduct w5).eqSymm (.eqRefl _) h

/-- For `X ≥ 1`: `X ≤ 2^{b(X)+1}`. -/
theorem le_pw_blog {X : PTm k} (hx : Γ ⊢[PRAAx] le (succ zero) X) :
    Γ ⊢[PRAAx] le X (pw (num 2) (succ (blog X))) := by
  have hX : Γ ⊢[PRAAx] X ≐ succ (pred X) := Common.pos_of_one_le hx
  have e : Γ ⊢[PRAAx] blog (succ (pred X)) ≐ blog X := (congrAp1 logCode hX).eqSymm
  exact le_of_lt (lt_congr hX.eqSymm (congrAp2 powF (congrSucc e) (.eqRefl _)) (lt_blog (pred X)))

/-- Raising `X` successively to `M`, `b(X)`, and `R` gives a bound with dyadic exponent
`(b(X) + 1) * M * b(X) * R`. -/
theorem nested_pw_le_dyadic {X : PTm k} (hx : Γ ⊢[PRAAx] le (succ zero) X) (M R : PTm k) :
    Γ ⊢[PRAAx] le (pw (pw (pw X M) (blog X)) R)
      (pw (num 2) (succ (blog X) * M * blog X * R)) := by
  have raise {a e : PTm k} (d : PTm k) (h : Γ ⊢[PRAAx] le a (pw (num 2) e)) :
      Γ ⊢[PRAAx] le (pw a d) (pw (num 2) (e * d)) :=
    le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw d h)
  exact raise R (raise (blog X) (raise M (le_pw_blog hx)))

/-- The bound `(b(X)+1)·M·b(X)·(X+1)` for `b(A_M(X))`. -/
abbrev bitsBound (M X : PTm k) : PTm k := ((succ (blog X) * M) * blog X) * (X + num 1)

theorem bits_le (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (M X : PTm k)
    (hx : Γ ⊢[PRAAx] le (succ zero) X) : Γ ⊢[PRAAx] le (bitsTm M X) (bitsBound M X) := by
  have hA := primeProduct_le hdeg M X hx
  exact le_congr (readLogProduct M X).eqSymm (.eqRefl _) (blog_le_of_le_pw
    (le_trans hA (nested_pw_le_dyadic hx M (X + num 1))))

/-! ## The two polynomial certificates -/

/-- The allowance before the binary-log factor and the square-root multiplier. -/
abbrev allowanceBase (m : PTm k) : PTm k :=
  num 4000 * ((m + num 1) * (m + num 1) * (m + num 1) * (m + num 1))

/-- The backward bound follows from an allowance for twice the cutoff times the degree. -/
theorem bwd_poly_of_allowance {m n b₁ b₂ h : PTm k}
    (ha : Γ ⊢[PRAAx] le (num 2 * m * succ n) (h * allowanceBase m))
    (hb : Γ ⊢[PRAAx] le b₁ b₂) :
    Γ ⊢[PRAAx] le (((succ b₁ * m) * b₁) * (n + num 1) + ((succ b₁ * m) * b₁) * (n + num 1))
      (h * (allowanceBase m * ((num 1 + b₂) * (num 1 + b₂)))) := by
  ipra_le (𝔞 b₂ + 1)^2 * sl ha +
    2 * 𝔞 m * (𝔞 n + 1) * ((𝔞 b₁ + 1) + 2 * (𝔞 b₁ + 1) * sl hb + sl hb^2)

theorem fwd_poly_of_allowance {m n b h : PTm k}
    (ha : Γ ⊢[PRAAx] le (num 2 * m * succ n) (h * allowanceBase m)) :
    Γ ⊢[PRAAx] le (((succ b * m) * b) * (num 2 * n + num 1))
      (h * (allowanceBase m * ((num 1 + b) * (num 1 + b)))) := by
  refine le_trans ?_ (bwd_poly_of_allowance ha (le_refl b))
  ipra_le (𝔞 b + 1) * 𝔞 m * 𝔞 b

private theorem small_allowance {m n h : PTm k} (hlt : Γ ⊢[PRAAx] lt n m)
    (hh : Γ ⊢[PRAAx] le (succ zero) h) : Γ ⊢[PRAAx] le (num 2 * m * succ n) (h * allowanceBase m) := by
  ipra_le 2 * 𝔞 m * sl hlt + 4 * 𝔞 m + 2 +
    (𝔞 m + 1)^2 * (4000 * (𝔞 m + 1)^2 * sl hh + 4000 * 𝔞 m^2 + 8000 * 𝔞 m + 3998)

/-- `(b+1)·m·b·(2n+1) ≤ h·4000(m+1)⁴(1+b)²` when `n < m` and `h ≥ 1`. -/
theorem fwd_poly {m n b h : PTm k} (hlt : Γ ⊢[PRAAx] lt n m) (hh : Γ ⊢[PRAAx] le (succ zero) h) :
    Γ ⊢[PRAAx] le (((succ b * m) * b) * (num 2 * n + num 1))
      (h * (num 4000 * ((m + num 1) * (m + num 1) * (m + num 1) * (m + num 1)) *
        ((num 1 + b) * (num 1 + b)))) :=
  fwd_poly_of_allowance (small_allowance hlt hh)

/-- `2·(b₁+1)·m·b₁·(n+1) ≤ h·4000(m+1)⁴(1+b₂)²` when `n < m`, `b₁ ≤ b₂` and `h ≥ 1`. -/
theorem bwd_poly {m n b₁ b₂ h : PTm k} (hlt : Γ ⊢[PRAAx] lt n m) (hb : Γ ⊢[PRAAx] le b₁ b₂)
    (hh : Γ ⊢[PRAAx] le (succ zero) h) :
    Γ ⊢[PRAAx] le (((succ b₁ * m) * b₁) * (n + num 1) + ((succ b₁ * m) * b₁) * (n + num 1))
      (h * (num 4000 * ((m + num 1) * (m + num 1) * (m + num 1) * (m + num 1)) *
        ((num 1 + b₂) * (num 1 + b₂)))) :=
  bwd_poly_of_allowance (small_allowance hlt hh) hb

/-! ## The signed bounds for `m > n` -/

theorem cutoff_pos (t : PTm k) : Γ ⊢[PRAAx] le (succ zero) (cutoffTm t) := by
  ipra_le 𝔞 t + 99

theorem root_pos (t : PTm k) : Γ ⊢[PRAAx] le (succ zero) (isqrt (cutoffTm t)) :=
  Isqrt.le_of_sq_le (by ipra_le 𝔞 t + 99)

theorem price_eq (d t : PTm k) :
    Γ ⊢[PRAAx] isqrt (cutoffTm t) * budgetTm d t ≐
      isqrt (cutoffTm t) * allowPoly (degreeTm d) (cutoffTm t) :=
  congrMul (.eqRefl _) (allowance_poly _ _)

/-- The polynomial allowance gives the two signed bounds at the endpoint. -/
theorem signed_bounds_of_allowance (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (d t : PTm k)
    (ha : Γ ⊢[PRAAx] le (num 2 * degreeTm d * succ (cutoffTm t)) (isqrt (cutoffTm t) * allowanceBase (degreeTm d))) :
    Γ ⊢[PRAAx]
      le (hiTm d t) ((loTm d t + loTm d t) + isqrt (cutoffTm t) * budgetTm d t) ⋏
      le (loTm d t + loTm d t) (hiTm d t + isqrt (cutoffTm t) * budgetTm d t) := by
  have hx : Γ ⊢[PRAAx] le (cutoffTm t) (num 2 * cutoffTm t) := by ipra_le 𝔞 (cutoffTm t)
  have hhi := bits_le hdeg (degreeTm d) (num 2 * cutoffTm t) (le_trans (cutoff_pos t) hx)
  have hlo := bits_le (Γ := Γ) hdeg (degreeTm d) (cutoffTm t) (cutoff_pos t)
  have hp := (price_eq (Γ := Γ) d t).eqSymm
  exact .andI
    (le_trans hhi (le_trans (le_congr (.eqRefl _) hp (fwd_poly_of_allowance ha)) (le_add_left _ _)))
    (le_trans (Common.add_le_add hlo hlo)
      (le_trans (le_congr (.eqRefl _) hp (bwd_poly_of_allowance ha (blog_mono hx))) (le_add_left _ _)))

theorem trivial_forward (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (d t : PTm k)
    (hlt : Γ ⊢[PRAAx] lt (cutoffTm t) (degreeTm d)) :
    Γ ⊢[PRAAx] le (hiTm d t) ((loTm d t + loTm d t) + isqrt (cutoffTm t) * budgetTm d t) :=
  Prf.andE₁ (signed_bounds_of_allowance hdeg d t (small_allowance hlt (root_pos t)))

theorem trivial_backward (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (d t : PTm k)
    (hlt : Γ ⊢[PRAAx] lt (cutoffTm t) (degreeTm d)) :
    Γ ⊢[PRAAx] le (loTm d t + loTm d t) (hiTm d t + isqrt (cutoffTm t) * budgetTm d t) :=
  Prf.andE₂ (signed_bounds_of_allowance hdeg d t (small_allowance hlt (root_pos t)))

/-! ## The closed judgment from the degree bound and the range `m ≤ n` -/

/-- `m ≤ n`: the only range where the analytic estimate is needed. -/
abbrev smallRange : Fm PTm 2 := le (degreeTm (Syn.var 1)) (cutoffTm (Syn.var 0))

theorem grh_of_degree_bound (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] smallRange ⟶ forwardBound)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] smallRange ⟶ backwardBound) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH := by
  have h : ([] : List (Fm PTm 2)) ⊢[PRAAx] forwardBound ⋏ backwardBound :=
    .orE (lt_or_le (cutoffTm (Syn.var 0)) (degreeTm (Syn.var 1)))
      (signed_bounds_of_allowance hdeg _ _ (small_allowance Prf.hyp0 (root_pos _)))
      (.andI (.impE forward.wk Prf.hyp0) (.impE backward.wk Prf.hyp0))
  exact grh_of_signed_bounds h.andE₁ h.andE₂

/-- The same from classical-PRA derivations: all three premises are quantifier-free. -/
theorem grh_of_classical_degree_bound
    (hdeg : ([] : List (Fm PTm 3)) ⊢[CPRAAx] degreeBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] smallRange ⟶ forwardBound)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] smallRange ⟶ backwardBound) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_degree_bound (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ hdeg)
    (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ forward) (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
