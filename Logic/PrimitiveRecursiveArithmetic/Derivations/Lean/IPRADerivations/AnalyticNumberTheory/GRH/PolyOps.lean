import IPRADerivations.AnalyticNumberTheory.GRH.ModArith

/-!
# GRH in iPRA, step 22: the ring operations on coefficient words

Polynomials modulo `p` are base-`p` words; an operation produces the word of length `N` whose
coefficients are given coefficientwise (`GRH/WordDigits`):

    add(p, N, a, b)_j   = (a_j + b_j) mod p
    smul(p, N, c, a)_j  = (c · a_j) mod p
    xpow(p, N, s, a)_j  = ([s ≤ j] · a_{j−s}) mod p          (multiplication by X^s)
    mul(p, N, a, b)_j   = conv(p, a, b, j) mod p               (GRH/Convolution)

for `j < N`. For each, this module proves `· < p^N` and the coefficient formula (`add_coef`,
`smul_coef`, `xpow_coef`, `mul_coef`), with remainders written as the library's `rem`. The
product's digit calls the library sum `sumF convB` with the packed parameter built inside the
packet language (`pairE`).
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

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## Pairs in the packet language -/

/-- `⟨x, y⟩ = (x + y)² + x` in the packet language. -/
def pairE (x y : E ctx) : E ctx := (x + y) * (x + y) + x

theorem readPair {x y : E ctx} {w} {X Y : PTm k} (hx : Reads (Γ := Γ) x w X) (hy : Reads (Γ := Γ) y w Y) :
    Reads (Γ := Γ) (pairE x y) w (pairT X Y) :=
  readAdd (readMul (readAdd hx hy) (readAdd hx hy)) hx

/-! ## The four operations -/

abbrev opCtx : List String := ["p", "N", "a", "b"]

/-- The base `p` is variable `0` of every operation. -/
abbrev ip0 : Fin opCtx.length := ⟨0, by decide⟩

abbrev addDigit : E ("j" :: opCtx) :=
  modE (digitE (v "a") (v "p") (v "j") + digitE (v "b") (v "p") (v "j")) (v "p")
abbrev smulDigit : E ("j" :: opCtx) :=
  modE (v "a" * digitE (v "b") (v "p") (v "j")) (v "p")
abbrev xpowDigit : E ("j" :: opCtx) :=
  modE (leB (v "a") (v "j") * digitE (v "b") (v "p") (v "j" - v "a")) (v "p")
abbrev mulDigit : E ("j" :: opCtx) :=
  modE (call (sumF convB) [v "j" + 1, pairE (pairE (v "p") (v "a")) (pairE (v "b") (v "j"))]) (v "p")

def addProg : PR 4 := program opCtx (sumTo "j" (v "N") (wordBody addDigit ip0))
def smulProg : PR 4 := program opCtx (sumTo "j" (v "N") (wordBody smulDigit ip0))
def xpowProg : PR 4 := program opCtx (sumTo "j" (v "N") (wordBody xpowDigit ip0))
def mulProg : PR 4 := program opCtx (sumTo "j" (v "N") (wordBody mulDigit ip0))

/-- `a + b`, coefficients below `N`. -/
abbrev padd (p N a b : PTm k) : PTm k := app addProg (four p N a b)
/-- `c · a`. -/
abbrev psmul (p N c a : PTm k) : PTm k := app smulProg (four p N c a)
/-- `X^s · a`. -/
abbrev pxpow (p N s a : PTm k) : PTm k := app xpowProg (four p N s a)
/-- `a · b`. -/
abbrev pmul (p N a b : PTm k) : PTm k := app mulProg (four p N a b)

/-! ## Reading the digits -/

theorem readAddDigit (j : PTm k) (e : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] bodyAt addDigit j e ≐
      pmod (pmod (ap2 quotientR (e 2) (pw (e 0) j)) (e 0) + pmod (ap2 quotientR (e 3) (pw (e 0) j)) (e 0)) (e 0) :=
  readModE (readAdd (readDigit (readVar _ _) (readVar _ _) (readVar _ _))
    (readDigit (readVar _ _) (readVar _ _) (readVar _ _))) (readVar _ _)

theorem readSmulDigit (j : PTm k) (e : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] bodyAt smulDigit j e ≐
      pmod (e 2 * pmod (ap2 quotientR (e 3) (pw (e 0) j)) (e 0)) (e 0) :=
  readModE (readMul (readVar _ _) (readDigit (readVar _ _) (readVar _ _) (readVar _ _))) (readVar _ _)

theorem readXpowDigit (j : PTm k) (e : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] bodyAt xpowDigit j e ≐
      pmod (leBit (e 2) j * pmod (ap2 quotientR (e 3) (pw (e 0) (monus j (e 2)))) (e 0)) (e 0) :=
  readModE (readMul (readLeB (readVar _ _) (readVar _ _))
    (readDigit (readVar _ _) (readVar _ _) (readSub (readVar _ _) (readVar _ _)))) (readVar _ _)

theorem readMulDigit (j : PTm k) (e : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] bodyAt mulDigit j e ≐
      pmod (ap2 (sumF convB) (j + num 1) (pack4 (e 0) (e 2) (e 3) j)) (e 0) :=
  readModE (readCall2 _ (readAdd (readVar _ _) (readNum _ _))
    (readPair (readPair (readVar _ _) (readVar _ _)) (readPair (readVar _ _) (readVar _ _)))) (readVar _ _)

/-! ## Bounds and coefficients -/

section
variable (p N a b : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p)
include hp

theorem padd_lt : Γ ⊢[PRAAx] lt (padd p N a b) (pw p N) :=
  lt_congr (readAgg .total "j" _ (readVar _ _)).eqSymm (.eqRefl _)
    (word_lt addDigit ip0 (four p N a b) N hp
      (lt_congr (readAddDigit (var 0) _).eqSymm (.eqRefl _) (pmod_lt _ _ (Order.shift_one_le hp).wk)))

theorem psmul_lt : Γ ⊢[PRAAx] lt (psmul p N a b) (pw p N) :=
  lt_congr (readAgg .total "j" _ (readVar _ _)).eqSymm (.eqRefl _)
    (word_lt smulDigit ip0 (four p N a b) N hp
      (lt_congr (readSmulDigit (var 0) _).eqSymm (.eqRefl _) (pmod_lt _ _ (Order.shift_one_le hp).wk)))

theorem pxpow_lt : Γ ⊢[PRAAx] lt (pxpow p N a b) (pw p N) :=
  lt_congr (readAgg .total "j" _ (readVar _ _)).eqSymm (.eqRefl _)
    (word_lt xpowDigit ip0 (four p N a b) N hp
      (lt_congr (readXpowDigit (var 0) _).eqSymm (.eqRefl _) (pmod_lt _ _ (Order.shift_one_le hp).wk)))

theorem pmul_lt : Γ ⊢[PRAAx] lt (pmul p N a b) (pw p N) :=
  lt_congr (readAgg .total "j" _ (readVar _ _)).eqSymm (.eqRefl _)
    (word_lt mulDigit ip0 (four p N a b) N hp
      (lt_congr (readMulDigit (var 0) _).eqSymm (.eqRefl _) (pmod_lt _ _ (Order.shift_one_le hp).wk)))

variable {j : PTm k} (hj : Γ ⊢[PRAAx] lt j N)
include hj

theorem padd_coef : Γ ⊢[PRAAx] coef p (padd p N a b) j ≐ rem (coef p a j + coef p b j) p :=
  (coef_congr (.eqRefl _) (readAgg .total "j" _ (readVar _ _)) (.eqRefl _)).eqTrans
    ((word_coef addDigit ip0 (four p N a b) hp
      (lt_congr (readAddDigit (var 0) _).eqSymm (.eqRefl _) (pmod_lt _ _ (Order.shift_one_le hp).wk)) hj).eqTrans
      ((readAddDigit j _).eqTrans ((pmod_eq_rem _ _ hp).eqTrans
        (congrAp2 remF (congrAdd (digit_lib p a j hp) (digit_lib p b j hp)) (.eqRefl _)))))

theorem psmul_coef : Γ ⊢[PRAAx] coef p (psmul p N a b) j ≐ rem (a * coef p b j) p :=
  (coef_congr (.eqRefl _) (readAgg .total "j" _ (readVar _ _)) (.eqRefl _)).eqTrans
    ((word_coef smulDigit ip0 (four p N a b) hp
      (lt_congr (readSmulDigit (var 0) _).eqSymm (.eqRefl _) (pmod_lt _ _ (Order.shift_one_le hp).wk)) hj).eqTrans
      ((readSmulDigit j _).eqTrans ((pmod_eq_rem _ _ hp).eqTrans
        (congrAp2 remF (congrMul (.eqRefl _) (digit_lib p b j hp)) (.eqRefl _)))))

theorem pxpow_coef : Γ ⊢[PRAAx] coef p (pxpow p N a b) j ≐ rem (leBit a j * coef p b (monus j a)) p :=
  (coef_congr (.eqRefl _) (readAgg .total "j" _ (readVar _ _)) (.eqRefl _)).eqTrans
    ((word_coef xpowDigit ip0 (four p N a b) hp
      (lt_congr (readXpowDigit (var 0) _).eqSymm (.eqRefl _) (pmod_lt _ _ (Order.shift_one_le hp).wk)) hj).eqTrans
      ((readXpowDigit j _).eqTrans ((pmod_eq_rem _ _ hp).eqTrans
        (congrAp2 remF (congrMul (.eqRefl _) (digit_lib p b _ hp)) (.eqRefl _)))))

theorem pmul_coef : Γ ⊢[PRAAx] coef p (pmul p N a b) j ≐ rem (conv p a b j) p :=
  (coef_congr (.eqRefl _) (readAgg .total "j" _ (readVar _ _)) (.eqRefl _)).eqTrans
    ((word_coef mulDigit ip0 (four p N a b) hp
      (lt_congr (readMulDigit (var 0) _).eqSymm (.eqRefl _) (pmod_lt _ _ (Order.shift_one_le hp).wk)) hj).eqTrans
      ((readMulDigit j _).eqTrans ((pmod_eq_rem _ _ hp).eqTrans
        (congrAp2 remF (congrAp2 (sumF convB) (succ_eq_add_one j).eqSymm (.eqRefl _)) (.eqRefl _)))))

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
