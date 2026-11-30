import IPRADerivations.AnalyticNumberTheory.GRH.ResidueWord

/-!
# GRH in iPRA, step 12: coefficients of the packet's monic words

First step of the plan for `factorWordBound` (`GRH-CLAIMS.md`, F2). The packet encodes a monic
polynomial of degree `d` over `F_p` by a base-`p` word `w` holding its `d` lower coefficients; the
leading `1` is implicit. `PacketPolynomial.monicAt(p, d, w, j)` reads coefficient `j`:

* `monic_top`: at `j = d` it is `1`;
* `monic_low`: below `d` it is the packet's digit `pmod(quotientR(w, p^j), p)`, which is
  the library's `coef p w j = (w quo p^j) rem p` (`digit_lib`, through `GRH/DivisionReading`);
* `monic_high`: above `d` it is `0`.

These are the coefficient statements that `productEquals`, `divides` and `irred` are built from.
Later steps (polynomial division modulo `p`, the prime property of irreducibles, and the count)
work with `coef` and the library's division only.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Reading `monicAt` -/

/-- The value of `monicAt(p, d, w, j)` as the packet computes it. -/
abbrev monicVal (p d w j : PTm k) : PTm k :=
  sg (leBit j d * leBit d j) * num 1 +
    monus (succ zero) (leBit j d * leBit d j) *
      (sg (leBit (j + num 1) d) * pmod (ap2 quotientR w (pw p j)) p +
        monus (succ zero) (leBit (j + num 1) d) * num 0)

theorem readMonic (p d w j : PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.monicAt (four p d w j) ≐ monicVal p d w j :=
  readIte (readEqB (readVar _ _) (readVar _ _)) (readNum 1 _)
    (readIte (readLeB (readAdd (readVar _ _) (readNum _ _)) (readVar _ _))
      (readDigit (readVar _ _) (readVar _ _) (readVar _ _)) (readNum 0 _))

/-- The leading coefficient is `1`. -/
theorem monic_top (p d w : PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.monicAt (four p d w d) ≐ succ zero := by
  have hb : Γ ⊢[PRAAx] leBit d d * leBit d d ≐ succ zero :=
    (congrMul (leBit_of_le (le_refl d)) (leBit_of_le (le_refl d))).eqTrans (one_mul _)
  exact (readMonic p d w d).eqTrans (ite_of_succ hb)

/-- Below the degree, the coefficient is the packet's digit. -/
theorem monic_low {p d w j : PTm k} (h : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] app PacketPolynomial.monicAt (four p d w j) ≐ pmod (ap2 quotientR w (pw p j)) p := by
  have hz : Γ ⊢[PRAAx] leBit j d * leBit d j ≐ zero :=
    (congrMul (.eqRefl _) (leBit_of_lt h)).eqTrans (mul_zero _)
  have h1 : Γ ⊢[PRAAx] leBit (j + num 1) d ≐ succ zero :=
    leBit_of_le (le_congr (succ_eq_add_one j) (.eqRefl _) h)
  exact (readMonic p d w j).eqTrans ((ite_of_zero hz).eqTrans (ite_of_succ h1))

/-- Above the degree, the coefficient is `0`. -/
theorem monic_high {p d w j : PTm k} (h : Γ ⊢[PRAAx] lt d j) :
    Γ ⊢[PRAAx] app PacketPolynomial.monicAt (four p d w j) ≐ zero := by
  have hz : Γ ⊢[PRAAx] leBit j d * leBit d j ≐ zero :=
    (congrMul (leBit_of_lt h) (.eqRefl _)).eqTrans (zero_mul _)
  have hd : Γ ⊢[PRAAx] lt d (j + num 1) :=
    le_trans h (le_congr (.eqRefl _) (succ_eq_add_one j) (le_succ_self j))
  exact (readMonic p d w j).eqTrans ((ite_of_zero hz).eqTrans (ite_of_zero (leBit_of_lt hd)))

/-! ## The digit is the library's -/

/-- Coefficient `j` of the word `w` in base `p`: `(w quo p^j) rem p`. -/
abbrev coef (p w j : PTm k) : PTm k := rem (quo w (pw p j)) p

/-- The packet's digit is `coef` at every base `p ≥ 1`. -/
theorem digit_lib (p w j : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] pmod (ap2 quotientR w (pw p j)) p ≐ coef p w j := by
  have hP : Γ ⊢[PRAAx] pw p j ≐ succ (pred (pw p j)) := Common.pos_of_one_le (pw_one_le hp j)
  have hpp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  have q1 : Γ ⊢[PRAAx] ap2 quotientR w (pw p j) ≐ quo w (pw p j) :=
    (congrAp2 quotientR (.eqRefl _) hP).eqTrans
      ((quotient_eq w (pred (pw p j))).eqTrans (congrAp2 quoF (.eqRefl _) hP.eqSymm))
  refine (pmod_congr q1 (.eqRefl p)).eqTrans ?_
  exact (pmod_congr (.eqRefl _) hpp).eqTrans
    ((mod_eq (quo w (pw p j)) (pred p)).eqTrans (congrAp2 remF (.eqRefl _) hpp.eqSymm))

/-- Below the degree, `monicAt` is `coef`. -/
theorem monic_coef {p d w j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (h : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] app PacketPolynomial.monicAt (four p d w j) ≐ coef p w j :=
  (monic_low h).eqTrans (digit_lib p w j hp)

/-- Every coefficient is a residue: `coef p w j < p`. -/
theorem coef_lt (p w j : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] lt (coef p w j) p := by
  have hpp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  exact Prf.andE₂ (div_mod_at (x := quo w (pw p j)) hpp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
