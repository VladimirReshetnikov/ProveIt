import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RatioEndpoint

/-!
# GRH in iPRA, step 8: the exponent bound reduced to the finite-field factor count

The trivial range (`GRH/Primes/Bounds/TrivialRange`) uses the open-formula premise `degreeBound`:
`rootDegree(m, 0, 0, 1, p, j) ≤ m`. The compiled symbol `PacketPolynomial.rootDegree` branches:

* at `p < 2` it is `0`;
* at `j = 0` it is the degree `m`;
* otherwise it is `factorSum(p, j, m, w)` with `w = residueWord(m, 0, 0, 1, p)`, the sum of the
  degrees of the distinct monic irreducible factors of `X^m − 1` over `F_p` whose degree divides `j`.

This module reads that branching inside iPRA (`readRootDegree`) and settles the first two
branches, so `degreeBound` follows from the single remaining finite-field statement
`factorBound` (`degree_of_factor`): for `p` passing the prime test, `p ≥ 2` and `j ≥ 1`,
`factorSum(p, j, m, w) ≤ m`. That is
the counting half of obligation F2: distinct monic irreducible divisors of a monic polynomial of
degree `m` have total degree at most `m`. `grh_of_factor_and_ratio_bounds` restates the endpoint
with this premise.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## Four-argument calls -/

abbrev four {α : Type} (a b c d : α) : Fin 4 → α := Fin.cases a (three b c d)

theorem casesFour (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem readCall4 (g : PR 4) {a b c d : E ctx} {w} {x y z u : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) (hc : Reads (Γ := Γ) c w z)
    (hd : Reads (Γ := Γ) d w u) :
    Reads (Γ := Γ) (call g [a, b, c, d]) w (app g (four x y z u)) := by
  refine (PRA.comp g _ _).eqTrans (congrApp g ?_)
  intro i; rcases casesFour i with e | e | e | e <;> subst i <;>
    first | exact ha | exact hb | exact hc | exact hd

/-! ## Reading `rootDegree` -/

/-- `residueWord(m, 0, 0, 1, p)`: the base-`p` word of the lower coefficients of `X^m − 1`. -/
abbrev residueTm (m p : PTm k) : PTm k :=
  app PacketPolynomial.residueWord (five m zero zero (succ zero) p)

/-- `factorSum(p, j, m, residueWord(m, 0, 0, 1, p))`. -/
abbrev factorTm (m p j : PTm k) : PTm k :=
  app PacketPolynomial.factorSum (four p j m (residueTm m p))

/-- The test bit `[j = 0]` as the packet computes it. -/
abbrev zeroBit (j : PTm k) : PTm k := leBit j (num 0) * leBit (num 0) j

theorem readRootDegree (m p j : PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.rootDegree (six m zero zero (succ zero) p j) ≐
      sg (leBit (num 2) p) *
          (sg (zeroBit j) * m + monus (succ zero) (zeroBit j) * factorTm m p j) +
        monus (succ zero) (leBit (num 2) p) * num 0 :=
  readIte (readLeB (readNum 2 _) (readVar _ _))
    (readIte (readEqB (readVar _ _) (readNum 0 _)) (readVar _ _)
      (readCall4 _ (readVar _ _) (readVar _ _) (readVar _ _)
        (readCall5 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _))))
    (readNum 0 _)

/-! ## The remaining finite-field statement -/

/-- The prime test at `p = var 1`. -/
abbrev primeTest : Fm PTm 3 := le (succ zero) (ap1 primeCode (var 1))

/-- For prime `p` (the packet's test) with `p ≥ 2` and `j ≥ 1`:
`factorSum(p, j, m, residueWord(m, 0, 0, 1, p)) ≤ m`. Variables: `2 = m`, `1 = p`, `0 = j`. -/
abbrev factorBound : Fm PTm 3 :=
  primeTest ⟶ (le (num 2) (var 1) ⟶ (le (succ zero) (var 0) ⟶
    le (factorTm (var 2) (var 1) (var 0)) (var 2)))

/-- The three branches of `rootDegree`, in any context that has the factor count and the test. -/
theorem degree_core {Δ : List (Fm PTm 3)} (hf : Δ ⊢[PRAAx] factorBound) (hpc : Δ ⊢[PRAAx] primeTest) :
    Δ ⊢[PRAAx]
      le (app PacketPolynomial.rootDegree (six (var 2) zero zero (succ zero) (var 1) (var 0))) (var 2) := by
  refine le_congr (readRootDegree (var 2) (var 1) (var 0)).eqSymm (.eqRefl _) ?_
  refine .orE (lt_or_le (var 1) (num 2)) ?_ ?_
  · -- `p < 2`: the value is `0`.
    have hp : (lt (var 1) (num 2 : PTm 3) :: Δ) ⊢[PRAAx] lt (var 1) (num 2) := Prf.hyp0
    exact le_congr (ite_of_zero (leBit_of_lt hp)).eqSymm (.eqRefl _) (zero_le _)
  · have hp : (le (num 2 : PTm 3) (var 1) :: Δ) ⊢[PRAAx] le (num 2) (var 1) := Prf.hyp0
    refine le_congr (ite_of_succ (leBit_of_le hp)).eqSymm (.eqRefl _) ?_
    refine .orE (zero_or_succ (var 0)) ?_ ?_
    · -- `j = 0`: the value is `m`.
      have hj : ((var 0 ≐ zero : Fm PTm 3) :: le (num 2) (var 1) :: Δ) ⊢[PRAAx] var 0 ≐ zero :=
        Prf.hyp0
      have hb : ((var 0 ≐ zero : Fm PTm 3) :: le (num 2) (var 1) :: Δ) ⊢[PRAAx]
          zeroBit (var 0) ≐ succ zero :=
        (congrMul (leBit_of_le (le_congr hj.eqSymm (.eqRefl _) (le_refl _)))
          (leBit_of_le (zero_le _))).eqTrans (one_mul _)
      exact le_congr (ite_of_succ hb).eqSymm (.eqRefl _) (le_refl _)
    · -- `j ≥ 1`: the value is the factor count.
      have hj : ((var 0 ≐ succ (pred (var 0)) : Fm PTm 3) :: le (num 2) (var 1) :: Δ) ⊢[PRAAx]
          var 0 ≐ succ (pred (var 0)) := Prf.hyp0
      have hj1 : ((var 0 ≐ succ (pred (var 0)) : Fm PTm 3) :: le (num 2) (var 1) :: Δ) ⊢[PRAAx]
          le (succ zero) (var 0) :=
        le_congr (.eqRefl _) hj.eqSymm (Order.succ_le_succ (zero_le _))
      have hb : ((var 0 ≐ succ (pred (var 0)) : Fm PTm 3) :: le (num 2) (var 1) :: Δ) ⊢[PRAAx]
          zeroBit (var 0) ≐ zero :=
        (congrMul (leBit_of_lt hj1) (.eqRefl _)).eqTrans (zero_mul _)
      exact le_congr (ite_of_zero hb).eqSymm (.eqRefl _)
        (.impE (.impE (.impE hf.wk.wk hpc.wk.wk) hp.wk) hj1)

/-- The exponent bound from the factor count. -/
theorem degree_of_factor (hf : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorBound) :
    ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound :=
  .impI (degree_core hf.wk Prf.hyp0)

/-- The closed judgment from the factor count and the two ratio bounds for `m ≤ n`. -/
theorem grh_of_factor_and_ratio_bounds (hf : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] smallRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] smallRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_degree_and_ratio_bounds (degree_of_factor hf) forward backward

/-- The same from classical-PRA derivations of the three quantifier-free premises. -/
theorem grh_of_classical_factor_and_ratio_bounds
    (hf : ([] : List (Fm PTm 3)) ⊢[CPRAAx] factorBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] smallRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] smallRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_factor_and_ratio_bounds
    (qf_conservative ⟨le_QF _ _, le_QF _ _, le_QF _ _, le_QF _ _⟩ hf)
    (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ forward) (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
