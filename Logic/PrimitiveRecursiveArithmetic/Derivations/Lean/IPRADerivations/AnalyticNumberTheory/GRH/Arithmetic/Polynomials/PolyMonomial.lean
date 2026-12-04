import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyLaws

/-!
# GRH in iPRA, step 25: degrees and monomials

Two coefficient facts used by the division congruence:

* `coef_high_zero`: a word below `p^N` has coefficient `0` at every index `i ≥ N`;
* `mono_coef_at`, `mono_coef_below`, `mono_coef_above`: the monomial word `c · p^s` with `c < p` has
  coefficient `c` at `s` and `0` elsewhere.

The coefficient bounds use the library's division and the digit equations for appending a
place to a word (`Foundations/RuntimeWordAppend`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append append_bound digit_new digit_before)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- A word below `p^N` has no coefficient at or above `N`. -/
theorem coef_high_zero {p N w i : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hw : Γ ⊢[PRAAx] lt w (pw p N)) (hi : Γ ⊢[PRAAx] le N i) :
    Γ ⊢[PRAAx] coef p w i ≐ zero := by
  have hlt : Γ ⊢[PRAAx] lt w (pw p i) := lt_of_lt_of_le hw (pw_le_pw_exp hp hi)
  have hP : Γ ⊢[PRAAx] pw p i ≐ succ (pred (pw p i)) := Common.pos_of_one_le (pw_one_le hp i)
  exact (congrAp2 remF (Prf.andE₁ (Division.div_mod_of_lt hP hlt)) (.eqRefl _)).eqTrans (rem_zero p)

/-- Every coefficient of the zero word is `0`. -/
theorem coef_zero_word {p : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (j : PTm k) :
    Γ ⊢[PRAAx] coef p zero j ≐ zero :=
  coef_high_zero hp (lt_congr (.eqRefl _) (pw_zero _).eqSymm (le_refl _)) (zero_le j)

/-! ## Monomials -/

/-- The coefficient at `s` of `c · p^s` is `c`, for `c < p`. -/
theorem mono_coef_at {p c s : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hc : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] coef p (c * pw p s) s ≐ c :=
  (coef_congr (.eqRefl _) (zero_add _).eqSymm (.eqRefl _)).eqTrans
    (digit_new p s zero c hp (pw_one_le hp s) hc)

/-- Below `s` the coefficients of `c · p^s` vanish. -/
theorem mono_coef_below {p c s i : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] coef p (c * pw p s) i ≐ zero :=
  (coef_congr (.eqRefl _) (zero_add _).eqSymm (.eqRefl _)).eqTrans
    ((digit_before p s zero c i hp hi).eqTrans (coef_zero_word hp i))

/-- Above `s` the coefficients of `c · p^s` vanish, for `c < p`. -/
theorem mono_coef_above {p c s i : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hc : Γ ⊢[PRAAx] lt c p)
    (hi : Γ ⊢[PRAAx] lt s i) :
    Γ ⊢[PRAAx] coef p (c * pw p s) i ≐ zero :=
  coef_high_zero hp (lt_congr (zero_add _) (.eqRefl _)
    (append_bound p s zero c (pw_one_le hp s) hc)) hi

/-! ## The full word of a monic polynomial -/

/-- The full word `D + 1·p^d` of the monic polynomial `(d, D)`, leading coefficient included. -/
abbrev fullWord (p d D : PTm k) : PTm k := append p d D (succ zero)

/-- The coefficients of the full word are the packet's `monicAt`, below the degree. -/
theorem full_coef_below {p d D i : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] coef p (fullWord p d D) i ≐ app PacketPolynomial.monicAt (four p d D i) :=
  (digit_before p d D (succ zero) i hp hi).eqTrans (monic_coef hp hi).eqSymm

/-- At the degree the full word has coefficient `1`, for `p ≥ 2` and `D < p^d`. -/
theorem full_coef_top {p d D : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p d)) :
    Γ ⊢[PRAAx] coef p (fullWord p d D) d ≐ app PacketPolynomial.monicAt (four p d D d) :=
  (digit_new p d D (succ zero) (le_trans le_one_two hp2) hD hp2).eqTrans (monic_top p d D).eqSymm

/-- Above the degree the full word has coefficient `0`, like `monicAt`. -/
theorem full_coef_above {p d D i : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p d))
    (hi : Γ ⊢[PRAAx] lt d i) :
    Γ ⊢[PRAAx] coef p (fullWord p d D) i ≐ app PacketPolynomial.monicAt (four p d D i) :=
  (coef_high_zero (le_trans le_one_two hp2) (append_bound p d D (succ zero) hD hp2) hi).eqTrans
    (monic_high hi).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
