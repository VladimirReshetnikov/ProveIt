import IPRADerivations.AnalyticNumberTheory.GRH.BoundedTests

/-!
# GRH in iPRA, step 14: the packet's product and divisibility tests

Step (a) of the plan for `factorWordBound` (`GRH-CLAIMS.md`, F2), continued. The packet compares a
product of monic words coefficient by coefficient and tests divisibility by enumerating quotients:

    productEquals(p, e, a, h, b, w) = allTo_{j ≤ e+h} [ (Σ_{i ≤ j} a_i · b_{j−i}) mod p = w_j ]
    divides(p, e, a, d, w)         = [e ≤ d] · anyTo_{b < p^{d−e}} productEquals(p, e, a, d−e, b, w)

where `a_i = monicAt(p, e, a, i)` and so on. This module reads both inside iPRA:

* `pe_elim`, `pe_intro`: `productEquals = 1` exactly when, for every `j ≤ e + h`, the convolution
  `conv j` reduced modulo `p` is coefficient `j` of the word `w` of degree `e + h`;
* `div_intro`: a quotient word `b < p^{d−e}` with `productEquals = 1` gives `divides = 1`;
* `readConv`: the terms of the convolution are products of two `monicAt` coefficients;
* `eq_of_eqBit`, `eqBit_of_eq`: the packet's equality bit is `1` exactly at equal arguments.

The converse of `div_intro` needs a witness for the `anyTo` test, by bounded search, and is the next
step.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The equality bit -/

theorem eqBit_of_eq {x y : PTm k} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] leBit x y * leBit y x ≐ succ zero :=
  (congrMul (leBit_of_le (le_congr (.eqRefl _) h (le_refl x)))
    (leBit_of_le (le_congr (.eqRefl _) h.eqSymm (le_refl y)))).eqTrans (one_mul _)

theorem eq_of_eqBit {x y : PTm k} (h : Γ ⊢[PRAAx] le (succ zero) (leBit x y * leBit y x)) :
    Γ ⊢[PRAAx] x ≐ y := by
  have hxy : Γ ⊢[PRAAx] le x y := by
    refine .orE (lt_or_le y x) ?_ Prf.hyp0
    have hz : (lt y x :: Γ) ⊢[PRAAx] leBit x y * leBit y x ≐ zero :=
      (congrMul (leBit_of_lt Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
    exact lt_irrefl zero _ (le_congr (.eqRefl _) hz h.wk)
  have hyx : Γ ⊢[PRAAx] le y x := by
    refine .orE (lt_or_le x y) ?_ Prf.hyp0
    have hz : (lt x y :: Γ) ⊢[PRAAx] leBit x y * leBit y x ≐ zero :=
      (congrMul (.eqRefl _) (leBit_of_lt Prf.hyp0)).eqTrans (mul_zero _)
    exact lt_irrefl zero _ (le_congr (.eqRefl _) hz h.wk)
  exact le_antisymm hxy hyx

theorem one_le_of_eq_one {x : PTm k} (h : Γ ⊢[PRAAx] x ≐ succ zero) : Γ ⊢[PRAAx] le (succ zero) x :=
  le_congr (.eqRefl _) h.eqSymm (le_refl _)

/-! ## `productEquals` -/

/-- A term of the convolution: `monicAt(p, e, a, i) · monicAt(p, h, b, j − i)`. -/
abbrev convBody : E ["i", "j", "p", "e", "a", "h", "b", "w"] :=
  call PacketPolynomial.monicAt [v "p", v "e", v "a", v "i"] *
  call PacketPolynomial.monicAt [v "p", v "h", v "b", v "j" - v "i"]

/-- The test at `j`: the convolution modulo `p` against coefficient `j` of `w`. -/
abbrev peBody : E ["j", "p", "e", "a", "h", "b", "w"] :=
  eqB (modE (sumTo "i" (v "j" + 1) convBody) (v "p"))
    (call PacketPolynomial.monicAt [v "p", v "e" + v "h", v "w", v "j"])

/-- The convolution `Σ_{i ≤ j} a_i b_{j−i}` for the arguments `e6 = (p, e, a, h, b, w)`. -/
abbrev convTm (j : PTm k) (e6 : Fin 6 → PTm k) : PTm k :=
  aggAt .total convBody (j + num 1) (Fin.cases j e6)

theorem readConv (i j : PTm k) (e6 : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt convBody i (Fin.cases j e6) ≐
      app PacketPolynomial.monicAt (four (e6 0) (e6 1) (e6 2) i) *
        app PacketPolynomial.monicAt (four (e6 0) (e6 3) (e6 4) (monus j i)) :=
  readMul (readCall4 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _))
    (readCall4 _ (readVar _ _) (readVar _ _) (readVar _ _) (readSub (readVar _ _) (readVar _ _)))

theorem readPeBody (j : PTm k) (e6 : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] bodyAt peBody j e6 ≐
      leBit (pmod (convTm j e6) (e6 0))
          (app PacketPolynomial.monicAt (four (e6 0) (e6 1 + e6 3) (e6 5) j)) *
        leBit (app PacketPolynomial.monicAt (four (e6 0) (e6 1 + e6 3) (e6 5) j))
          (pmod (convTm j e6) (e6 0)) :=
  readEqB (readModE (readAgg .total "i" convBody (readAdd (readVar _ _) (readNum _ _))) (readVar _ _))
    (readCall4 _ (readVar _ _) (readAdd (readVar _ _) (readVar _ _)) (readVar _ _) (readVar _ _))

theorem readProductEquals (e6 : Fin 6 → PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.productEquals e6 ≐
      aggAt .everyBit peBody (e6 1 + e6 3 + num 1) e6 :=
  readAgg .everyBit "j" peBody (readAdd (readAdd (readVar _ _) (readVar _ _)) (readNum _ _))

/-- `productEquals = 1` gives every coefficient equation of the product. -/
theorem pe_elim (e6 : Fin 6 → PTm k) {j : PTm k}
    (hpe : Γ ⊢[PRAAx] app PacketPolynomial.productEquals e6 ≐ succ zero)
    (hj : Γ ⊢[PRAAx] lt j (e6 1 + e6 3 + num 1)) :
    Γ ⊢[PRAAx] pmod (convTm j e6) (e6 0) ≐
      app PacketPolynomial.monicAt (four (e6 0) (e6 1 + e6 3) (e6 5) j) :=
  eq_of_eqBit (le_congr (.eqRefl _) (readPeBody j e6)
    (all_elim peBody e6 ((readProductEquals e6).eqSymm.eqTrans hpe) hj))

/-- Every coefficient equation of the product gives `productEquals = 1`. The equations are
premises at the counter `var 0` below `e + h + 1`, in the shifted context. -/
theorem pe_intro (e6 : Fin 6 → PTm k)
    (hf : (lt (var 0) (Syn.shift (e6 1 + e6 3 + num 1)) :: Γ.map Fm.shift) ⊢[PRAAx]
      pmod (convTm (var 0) (fun l => Syn.shift (e6 l))) (Syn.shift (e6 0)) ≐
        app PacketPolynomial.monicAt
          (four (Syn.shift (e6 0)) (Syn.shift (e6 1) + Syn.shift (e6 3)) (Syn.shift (e6 5)) (var 0))) :
    Γ ⊢[PRAAx] app PacketPolynomial.productEquals e6 ≐ succ zero :=
  (readProductEquals e6).eqTrans (all_intro peBody e6 _
    (le_congr (.eqRefl _) (readPeBody (var 0) (fun l => Syn.shift (e6 l))).eqSymm
      (one_le_of_eq_one (eqBit_of_eq hf))))

/-! ## `divides` -/

/-- The test for one quotient word `b`. -/
abbrev divBody : E ["b", "p", "e", "a", "d", "w"] :=
  call PacketPolynomial.productEquals [v "p", v "e", v "a", v "d" - v "e", v "b", v "w"]

theorem readDivBody (b : PTm k) (e5 : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt divBody b e5 ≐
      app PacketPolynomial.productEquals
        (six (e5 0) (e5 1) (e5 2) (monus (e5 3) (e5 1)) b (e5 4)) :=
  readCall6 _ (readVar _ _) (readVar _ _) (readVar _ _) (readSub (readVar _ _) (readVar _ _))
    (readVar _ _) (readVar _ _)

theorem readDivides (e5 : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides e5 ≐
      leBit (e5 1) (e5 3) * aggAt .someBit divBody (pw (e5 0) (monus (e5 3) (e5 1))) e5 :=
  readMul (readLeB (readVar _ _) (readVar _ _))
    (readAgg .someBit "b" divBody (readPow (readVar _ _) (readSub (readVar _ _) (readVar _ _))))

/-- A quotient word `b < p^{d−e}` with `(e, a)·(d − e, b) = (d, w)` gives `divides = 1`. -/
theorem div_intro (e5 : Fin 5 → PTm k) {b : PTm k}
    (hed : Γ ⊢[PRAAx] le (e5 1) (e5 3)) (hb : Γ ⊢[PRAAx] lt b (pw (e5 0) (monus (e5 3) (e5 1))))
    (hpe : Γ ⊢[PRAAx] app PacketPolynomial.productEquals
      (six (e5 0) (e5 1) (e5 2) (monus (e5 3) (e5 1)) b (e5 4)) ≐ succ zero) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides e5 ≐ succ zero :=
  (readDivides e5).eqTrans ((congrMul (leBit_of_le hed)
    (any_intro divBody e5 hb (one_le_of_eq_one ((readDivBody b e5).eqTrans hpe)))).eqTrans (one_mul _))

/-- A divisor of larger degree is never accepted: `d < e` gives `divides = 0`. -/
theorem div_of_lt (e5 : Fin 5 → PTm k) (h : Γ ⊢[PRAAx] lt (e5 3) (e5 1)) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides e5 ≐ zero :=
  (readDivides e5).eqTrans ((congrMul (leBit_of_lt h) (.eqRefl _)).eqTrans (zero_mul _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
