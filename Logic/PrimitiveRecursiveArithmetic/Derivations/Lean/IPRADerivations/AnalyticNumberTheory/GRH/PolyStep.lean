import IPRADerivations.AnalyticNumberTheory.GRH.SumAlgebra

/-!
# GRH in iPRA, step 18: one step of long division modulo `p`

Step (b) of the plan for `factorWordBound`. Long division of a word `R` (coefficients below `N`)
by a monic word `(d, D)` subtracts `c · X^s · D` with `s = t − d` and `c` the coefficient of `R` at
`t`. Here it is a coefficientwise digit word (`GRH/WordDigits`):

    step(p, N, d, D, R, s, c)_j = (R_j + (p − c) · [s ≤ j] · D_{j−s}) mod p     (j < N)

where `D_i = monicAt(p, d, D, i)` includes the leading `1`. This module proves:

* `step_coef`, `step_lt`: the coefficients above, and `step < p^N`;
* `step_top`: at `t = s + d < N` with `c = R_t`, the new coefficient `t` is `0`;
* `step_above`: above `t` the coefficients are those of `R`.

So each step clears the top coefficient and touches nothing above it; iterating from `t = N − 1`
down to `t = d` leaves a remainder of degree below `d`. The congruence `R ≡ R' (mod D)` and the
quotient come in the next module.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The packet remainder is below the modulus and is the library's -/

theorem pmod_eq_rem (x p : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] pmod x p ≐ rem x p := by
  have hpp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  exact (pmod_congr (.eqRefl x) hpp).eqTrans
    ((mod_eq x (pred p)).eqTrans (congrAp2 remF (.eqRefl _) hpp.eqSymm))

theorem rem_lt (x p : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) : Γ ⊢[PRAAx] lt (rem x p) p :=
  Prf.andE₂ (div_mod_at (x := x) (Common.pos_of_one_le hp))

theorem pmod_lt (x p : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) : Γ ⊢[PRAAx] lt (pmod x p) p :=
  lt_congr (pmod_eq_rem x p hp).eqSymm (.eqRefl _) (rem_lt x p hp)

/-! ## Words with reduced digits -/

/-- Reduce a digit expression modulo the base of the word. -/
abbrev wordRemDigit {name : String} {ctx : List String} (dg : E (name :: ctx)) (ip : Fin ctx.length) :
    E (name :: ctx) :=
  modE dg (E.var ip.succ)

theorem word_rem_digit_lt {name : String} {ctx : List String} (dg : E (name :: ctx)) (ip : Fin ctx.length)
    (w : Fin ctx.length → PTm k) (N : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) (w ip)) :
    (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (bodyAt (wordRemDigit dg ip) (var 0) (fun l => Syn.shift (w l))) (Syn.shift (w ip)) :=
  lt_congr (readModE (.eqRefl _) (readVar _ _)).eqSymm (.eqRefl _) (pmod_lt _ _ (Order.shift_one_le hp).wk)

theorem word_rem_lt {name : String} {ctx : List String} {dg : E (name :: ctx)} (ip : Fin ctx.length)
    (w : Fin ctx.length → PTm k) (N : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) (w ip)) {W : PTm k}
    (hW : Γ ⊢[PRAAx] W ≐ wordAt (wordRemDigit dg ip) ip N w) : Γ ⊢[PRAAx] lt W (pw (w ip) N) :=
  lt_congr hW.eqSymm (.eqRefl _) (word_lt _ ip w N hp (word_rem_digit_lt dg ip w N hp))

theorem word_rem_coef {name : String} {ctx : List String} {dg : E (name :: ctx)} (ip : Fin ctx.length)
    (w : Fin ctx.length → PTm k) {N j W : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) (w ip))
    (hW : Γ ⊢[PRAAx] W ≐ wordAt (wordRemDigit dg ip) ip N w) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef (w ip) W j ≐ bodyAt (wordRemDigit dg ip) j w :=
  (coef_congr (.eqRefl _) hW (.eqRefl _)).eqTrans (word_coef _ ip w hp (word_rem_digit_lt dg ip w N hp) hj)

/-! ## The step as a packet program -/

/-- The outer variables of the step: `p, N, d, D, R, s, c`. -/
abbrev stepCtx : List String := ["p", "N", "d", "D", "R", "s", "c"]

/-- The base `p` is variable `0` of the step program. -/
abbrev ipS : Fin stepCtx.length := ⟨0, by decide⟩

/-- The new coefficient `j`: `(R_j + (p − c) · [s ≤ j] · D_{j−s}) mod p`. -/
abbrev stepDigit : E ("j" :: stepCtx) :=
  wordRemDigit (digitE (v "R") (v "p") (v "j") +
      (v "p" - v "c") * leB (v "s") (v "j") *
        call PacketPolynomial.monicAt [v "p", v "d", v "D", v "j" - v "s"]) ipS

/-- `step(p, N, d, D, R, s, c)`. -/
def stepProg : PR 7 :=
  program stepCtx (sumTo "j" (v "N") (wordBody stepDigit ipS))

/-- Argument vectors of seven terms. -/
abbrev seven {α : Type} (a b c d e f g : α) : Fin 7 → α := Fin.cases a (six b c d e f g)

/-- The step applied to `p, N, d, D, R, s, c`. -/
abbrev stepTm (p N d D R s c : PTm k) : PTm k := app stepProg (seven p N d D R s c)

/-- The new coefficient as a term, with the library's remainder for the inner digit. -/
abbrev stepVal (p d D R s c j : PTm k) : PTm k :=
  pmod (pmod (ap2 quotientR R (pw p j)) p +
      monus p c * leBit s j * app PacketPolynomial.monicAt (four p d D (monus j s))) p

theorem readStepDigit (j : PTm k) (e7 : Fin 7 → PTm k) :
    Γ ⊢[PRAAx] bodyAt stepDigit j e7 ≐ stepVal (e7 0) (e7 2) (e7 3) (e7 4) (e7 5) (e7 6) j :=
  readModE
    (readAdd (readDigit (readVar _ _) (readVar _ _) (readVar _ _))
      (readMul (readMul (readSub (readVar _ _) (readVar _ _)) (readLeB (readVar _ _) (readVar _ _)))
        (readCall4 _ (readVar _ _) (readVar _ _) (readVar _ _) (readSub (readVar _ _) (readVar _ _)))))
    (readVar _ _)

theorem readStep (p N d D R s c : PTm k) :
    Γ ⊢[PRAAx] stepTm p N d D R s c ≐
      wordAt stepDigit ipS N (seven p N d D R s c) :=
  readAgg .total "j" _ (readVar _ _)

/-- The digit body is below `p`, at every counter, in the shifted context. -/
theorem step_digit_lt (p N d D R s c : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (bodyAt stepDigit (var 0) (fun l => Syn.shift (seven p N d D R s c l))) (Syn.shift p) :=
  word_rem_digit_lt _ ipS (seven p N d D R s c) N hp

theorem step_lt (p N d D R s c : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] lt (stepTm p N d D R s c) (pw p N) :=
  word_rem_lt ipS (seven p N d D R s c) N hp (readStep p N d D R s c)

/-- Coefficient `j < N` of the step. -/
theorem step_coef (p N d D R s c : PTm k) {j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef p (stepTm p N d D R s c) j ≐ stepVal p d D R s c j :=
  (word_rem_coef ipS (seven p N d D R s c) hp (readStep p N d D R s c) hj).eqTrans (readStepDigit j _)

/-! ## The step clears the top coefficient and keeps the higher ones -/

/-- `stepVal` with the library's digit: `(R_j + (p − c)·[s ≤ j]·D_{j−s}) rem p`. -/
theorem stepVal_lib (p d D R s c j : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] stepVal p d D R s c j ≐
      rem (coef p R j + monus p c * leBit s j * app PacketPolynomial.monicAt (four p d D (monus j s))) p :=
  (pmod_eq_rem _ _ hp).eqTrans (congrAp2 remF (congrAdd (digit_lib p R j hp) (.eqRefl _)) (.eqRefl _))

/-- At `t = s + d`, with `c` the coefficient of `R` at `t`, the new coefficient is `0`. -/
theorem step_top (p d D R s : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] stepVal p d D R s (coef p R (s + d)) (s + d) ≐ zero := by
  have hc : Γ ⊢[PRAAx] lt (coef p R (s + d)) p := coef_lt p R (s + d) hp
  have hb : Γ ⊢[PRAAx] leBit s (s + d) ≐ succ zero := leBit_of_le (le_add_right s d)
  have hd : Γ ⊢[PRAAx] monus (s + d) s ≐ d := (congrMonus (add_comm _ _) (.eqRefl _)).eqTrans (add_monus _ _)
  have hD : Γ ⊢[PRAAx] app PacketPolynomial.monicAt (four p d D (monus (s + d) s)) ≐ succ zero :=
    (congrApp PacketPolynomial.monicAt (fun i => by
      rcases casesFour i with h | h | h | h <;> subst i
      · exact .eqRefl _
      · exact .eqRefl _
      · exact .eqRefl _
      · exact hd)).eqTrans (monic_top p d D)
  -- `c + (p − c)·1·1 = p`, and `p rem p = 0`.
  have hsum : Γ ⊢[PRAAx]
      coef p R (s + d) + monus p (coef p R (s + d)) * leBit s (s + d) *
        app PacketPolynomial.monicAt (four p d D (monus (s + d) s)) ≐ p := by
    have em := eq_add_of_le (le_of_lt hc)
    refine (congrAdd (.eqRefl _) (congrMul (congrMul (.eqRefl _) hb) hD)).eqTrans ?_
    ipra_lc natEq em.eqSymm
  have hpp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  have hself : Γ ⊢[PRAAx] rem p p ≐ zero := by
    have e : Γ ⊢[PRAAx] p ≐ p * succ zero + zero := by ipra_ring
    exact Prf.andE₂ (div_mod_unique_at hpp e (Order.zero_lt_of_eq_succ hpp))
  exact (stepVal_lib p d D R s _ _ hp).eqTrans ((congrAp2 remF hsum (.eqRefl _)).eqTrans hself)

/-- Above `t = s + d` the coefficients are those of `R`. -/
theorem step_above (p d D R s c : PTm k) {j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hj : Γ ⊢[PRAAx] lt (s + d) j) :
    Γ ⊢[PRAAx] stepVal p d D R s c j ≐ coef p R j := by
  -- `j − s > d`, so the shifted coefficient of `D` is `0`.
  have hsj : Γ ⊢[PRAAx] le s j := le_trans (le_add_right s d) (le_of_lt hj)
  have hjs : Γ ⊢[PRAAx] lt d (monus j s) := by
    have e := eq_add_of_le hsj
    refine le_of_eq_add (d := monus j (succ (s + d))) ?_
    have e2 := eq_add_of_le hj
    ipra_lc natEq e2 - natEq e
  have hD := monic_high (p := p) (w := D) hjs
  have h0 : Γ ⊢[PRAAx]
      coef p R j + monus p c * leBit s j * app PacketPolynomial.monicAt (four p d D (monus j s)) ≐
        coef p R j :=
    (congrAdd (.eqRefl _) ((congrMul (.eqRefl _) hD).eqTrans (mul_zero _))).eqTrans (add_zero _)
  have hpp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  exact (stepVal_lib p d D R s c j hp).eqTrans ((congrAp2 remF h0 (.eqRefl _)).eqTrans
    (Prf.andE₂ (Division.div_mod_of_lt hpp (coef_lt p R j hp))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
