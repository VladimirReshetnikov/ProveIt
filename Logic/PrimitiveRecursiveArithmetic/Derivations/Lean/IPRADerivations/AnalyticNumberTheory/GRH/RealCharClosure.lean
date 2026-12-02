import IPRADerivations.AnalyticNumberTheory.GRH.QuadraticCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.ModArith

/-!
# GRH in iPRA, step 60: lifting and multiplying real characters

A *real character modulo `q`* (parameter `t`) is a pair of bodies `χp χm : PTm 2` (variable `0` = residue,
variable `1` = parameter) satisfying the five shared hypotheses of step 56 (`GRH/GroupAlgebraEval`):
multiplicativity of the two parts (`hmP`, `hmM`, residue `rem (x y) q`, `x` the outer binder), the bound
`χp + χm ≤ 1` below `q` (`hb`) and `χp(1 mod q) = 1`, `χm(1 mod q) = 0` (`h1P`, `h1M`). The twisted family of
`dsk:group-twist` consists of products of real characters lifted to a common modulus; this module proves both
closure operations at the level of the five hypotheses, with the outputs in exactly the same shapes.

**Lift** along `q = q₁ · M` (`q₁, M ≥ 1`): `liftB χ` reads `χ(c mod q₁, t)` at the parameter `⟨q₁, t⟩`
(`pairT q₁ t`). `lift_mulP`, `lift_mulM`, `lift_bound`, `lift_oneP`, `lift_oneM`: a real character modulo `q₁`
(parameter `t`) lifts to a real character modulo `q` (parameter `⟨q₁, t⟩`). The input hypotheses are used at
`x mod q₁`, `y mod q₁` (below `q₁`, `Multiplicative.rem_lt'`), with
`(x y mod q) mod q₁ = (x y) mod q₁ = ((x mod q₁)(y mod q₁)) mod q₁` (`Division.rem_rem_of_mul`,
`ModArith.rem_mul_rems`).

**Product** of `(χp, χm)` (parameter `t`) and `(ψp, ψm)` (parameter `s`), both modulo `q`, at the parameter
`⟨t, s⟩`: `mulPB = χp ψp + χm ψm`, `mulMB = χp ψm + χm ψp`, each factor read at its own component.
`mul_mulP`, `mul_mulM`, `mul_bound`, `mul_oneP`, `mul_oneM`. Multiplicativity is the ring identity
`(AB)(CD) = (AC)(BD)` of signed pairs (`rcc_ringP`, `rcc_ringM`, by `ipra_lc` over the four instantiated
input equations); the bound is `mulP + mulM = (χp + χm)(ψp + ψm) ≤ 1 · 1`.

**Corollary** (`twist_mulP`, …, `twist_oneM`, bundled as `twist_char`): for an odd prime `d` and `Q ≥ 1`, the
quadratic character modulo `d` lifted along `d · Q` times the principal character modulo `Q` lifted along
`d · Q = Q · d` is a real character modulo `d · Q`, with parameter `⟨⟨d, d⟩, ⟨Q, Q⟩⟩` (`quadTwistPar`).

**Instantiating the shared hypotheses.** The product needs the input hypotheses only at the bound variables
(`Prf.allOpen`). The lift needs them at the terms `x mod q₁`, `y mod q₁`: `rcc_allE2` eliminates a double
universal at two terms of the doubly shifted context (substitution `rccσ x y`: `1 ↦ x`, `0 ↦ y`, other variables
fixed), `rcc_allE1` a single one (`Syn.repl`).
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Instantiating universal hypotheses at terms -/

/-- The substitution opening a double universal at `x` (outer binder, variable `1`) and `y` (inner binder,
variable `0`) in the doubly shifted context: `0 ↦ y`, `1 ↦ x`, `j + 2 ↦ j + 2`. -/
def rccσ (x y : PTm (k + 2)) : Fin (k + 2) → PTm (k + 2) :=
  Fin.cases (motive := fun _ => PTm (k + 2)) y
    (Fin.cases (motive := fun _ => PTm (k + 2)) x (fun j : Fin k => (var j.succ.succ : PTm (k + 2))))

theorem rccσ_zero (x y : PTm (k + 2)) : rccσ x y 0 = y := by
  first
  | rfl
  | simp [rccσ]

theorem rccσ_one (x y : PTm (k + 2)) : rccσ x y 1 = x := by
  first
  | rfl
  | simp [rccσ]

/-- `rccσ` fixes doubly shifted terms. -/
theorem rccσ_shift2 (x y : PTm (k + 2)) (q : PTm k) :
    Syn.subst (rccσ x y) (Syn.shift (Syn.shift q)) = Syn.shift (Syn.shift q) := by
  first
  | (simp only [rccσ, Syn.shift, Syn.subst_subst, Syn.subst_var, Fin.cases_succ]; done)
  | (rw [Syn.subst_shift, Syn.subst_shift]; simp only [rccσ, Syn.shift, Syn.subst_subst, Syn.subst_var,
      Fin.cases_succ]; done)
  | (simp [rccσ, Syn.shift, Syn.subst_subst]; done)

/-- `∀x ∀y φ` gives `φ[1 := x, 0 := y]` in the doubly shifted context, for terms `x`, `y` that may mention the
two new variables. -/
theorem rcc_allE2 {φ : Fm PTm (k + 2)} (h : Γ ⊢[PRAAx] Fm.all (Fm.all φ)) (x y : PTm (k + 2)) :
    (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] φ.subst (rccσ x y) := by
  have b : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx]
      (((φ.subst (Syn.up (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1)))))).subst
        (Syn.up (Syn.up (fun i : Fin (k + 1) => (var i.succ : PTm (k + 2)))))).subst
          (Syn.up (Syn.inst x))).subst (Syn.inst y) :=
    Prf.allE y (Prf.allE x h.shift.shift)
  have e : (((φ.subst (Syn.up (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1)))))).subst
        (Syn.up (Syn.up (fun i : Fin (k + 1) => (var i.succ : PTm (k + 2)))))).subst
          (Syn.up (Syn.inst x))).subst (Syn.inst y) = φ.subst (rccσ x y) := by
    simp only [Fm.subst_subst]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [rccσ]
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [rccσ]
      · simp [rccσ]
  rw [e] at b
  exact b

/-- `∀x φ` gives `φ[0 := x]` in the shifted context, for a term `x` that may mention the new variable
(as `PowerDivisorGrowth.allE_shift`). -/
theorem rcc_allE1 {φ : Fm PTm (k + 1)} (h : Γ ⊢[PRAAx] Fm.all φ) (x : PTm (k + 1)) :
    Γ.map Fm.shift ⊢[PRAAx] φ.subst (Syn.repl x) := by
  have b : Γ.map Fm.shift ⊢[PRAAx]
      (φ.subst (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1))))).subst (Syn.inst x) :=
    Prf.allE x h.shift
  have e : (φ.subst (Syn.up (fun i : Fin k => (var i.succ : PTm (k + 1))))).subst (Syn.inst x) =
      φ.subst (Syn.repl x) := by
    rw [Fm.subst_subst]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [e] at b
  exact b

/-- A shared multiplicativity hypothesis (`w = a b + a' b'` at `x y mod q`), opened at two terms `x`, `y` of the
doubly shifted context. -/
theorem rcc_mul_hyp_at (w a b a' b' : PTm 2) {q t : PTm k}
    (hW : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 w (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 a (var 1) (Syn.shift (Syn.shift t)) * inst2 b (var 0) (Syn.shift (Syn.shift t)) +
          inst2 a' (var 1) (Syn.shift (Syn.shift t)) * inst2 b' (var 0) (Syn.shift (Syn.shift t)))))))
    (x y : PTm (k + 2)) :
    (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] lt x (Syn.shift (Syn.shift q)) ⟶
      (lt y (Syn.shift (Syn.shift q)) ⟶
        (inst2 w (rem (x * y) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 a x (Syn.shift (Syn.shift t)) * inst2 b y (Syn.shift (Syn.shift t)) +
          inst2 a' x (Syn.shift (Syn.shift t)) * inst2 b' y (Syn.shift (Syn.shift t)))) := by
  have h := rcc_allE2 hW x y
  first
  | (simpa only [Fm.subst_imp, subst_lt, Fm.subst_eq, subst_inst2, rem, subst_ap2, PTm.subst_mul,
      PTm.subst_add, Syn.subst_var, rccσ_zero, rccσ_one, rccσ_shift2] using h)
  | (simpa [rccσ_zero, rccσ_one, rccσ_shift2] using h)
  | (simpa [rccσ_zero, rccσ_one, rccσ_shift2, rem] using h)

/-- A shared bound hypothesis (`a + b ≤ 1` below `q`), opened at a term `x` of the shifted context. -/
theorem rcc_bound_hyp_at (a b : PTm 2) {q t : PTm k}
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 a (var 0) (Syn.shift t) + inst2 b (var 0) (Syn.shift t)) (succ zero)))
    (x : PTm (k + 1)) :
    Γ.map Fm.shift ⊢[PRAAx] lt x (Syn.shift q) ⟶
      le (inst2 a x (Syn.shift t) + inst2 b x (Syn.shift t)) (succ zero) := by
  have h := rcc_allE1 hb x
  first
  | (simpa only [Fm.subst_imp, subst_lt, subst_le, subst_inst2, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using h)
  | (simpa using h)

/-! ## Moduli -/

theorem rcc_shift_mul (a b : PTm k) : Syn.shift (a * b) = Syn.shift a * Syn.shift b := by
  first
  | (simp only [Syn.shift, PTm.subst_mul]; done)
  | (simp [Syn.shift]; done)

/-- A factorization `q = q₁ M` survives a shift. -/
theorem rcc_shift_fac {q q₁ M : PTm k} (h : Γ ⊢[PRAAx] q ≐ q₁ * M) :
    Γ.map Fm.shift ⊢[PRAAx] Syn.shift q ≐ Syn.shift q₁ * Syn.shift M := by
  have s : Γ.map Fm.shift ⊢[PRAAx] Syn.shift q ≐ Syn.shift (q₁ * M) := Order.shift_eq h
  rw [rcc_shift_mul] at s
  exact s

/-- `q = q₁ M` with `q₁, M ≥ 1` gives `q ≥ 1`. -/
theorem rcc_one_le_mod {q q₁ M : PTm k} (hq₁ : Γ ⊢[PRAAx] le (succ zero) q₁)
    (hM : Γ ⊢[PRAAx] le (succ zero) M) (hfac : Γ ⊢[PRAAx] q ≐ q₁ * M) : Γ ⊢[PRAAx] le (succ zero) q :=
  le_congr (one_mul (succ zero)) hfac.eqSymm (Common.mul_le_mul hq₁ hM)

/-- `(z mod q) mod q₁ = z mod q₁` for `q = q₁ M`, `q₁, M ≥ 1`. -/
theorem rcc_rem_rem {q q₁ M : PTm k} (hq₁ : Γ ⊢[PRAAx] le (succ zero) q₁)
    (hM : Γ ⊢[PRAAx] le (succ zero) M) (hfac : Γ ⊢[PRAAx] q ≐ q₁ * M) (z : PTm k) :
    Γ ⊢[PRAAx] rem (rem z q) q₁ ≐ rem z q₁ :=
  Division.rem_rem_of_mul (x := z) (Common.pos_of_one_le hq₁)
    (Common.pos_of_one_le (rcc_one_le_mod hq₁ hM hfac)) hfac

/-! ## The bodies -/

/-- `f(c, fst z)`. -/
def rccFstB (f : PTm 2) : PTm 2 := Syn.subst ![var 0, fstT (var 1)] f

/-- `f(c, snd z)`. -/
def rccSndB (f : PTm 2) : PTm 2 := Syn.subst ![var 0, sndT (var 1)] f

theorem inst2_rccFstB (f : PTm 2) (c z : PTm k) : inst2 (rccFstB f) c z = inst2 f c (fstT z) := by
  simp only [inst2, rccFstB, Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp

theorem inst2_rccSndB (f : PTm 2) (c z : PTm k) : inst2 (rccSndB f) c z = inst2 f c (sndT z) := by
  simp only [inst2, rccSndB, Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp

/-- The lift of a body along `q₁ ∣ q`: `χ(c mod q₁, t)` at the parameter `z = ⟨q₁, t⟩`. -/
def liftB (χ : PTm 2) : PTm 2 := Syn.subst ![rem (var 0) (fstT (var 1)), sndT (var 1)] χ

/-- The positive part of a product of two real characters: `χp(c, fst z) ψp(c, snd z) + χm(c, fst z) ψm(c, snd z)`. -/
def mulPB (χp χm ψp ψm : PTm 2) : PTm 2 := rccFstB χp * rccSndB ψp + rccFstB χm * rccSndB ψm

/-- The negative part of a product of two real characters: `χp(c, fst z) ψm(c, snd z) + χm(c, fst z) ψp(c, snd z)`. -/
def mulMB (χp χm ψp ψm : PTm 2) : PTm 2 := rccFstB χp * rccSndB ψm + rccFstB χm * rccSndB ψp

theorem inst2_liftB (χ : PTm 2) (c z : PTm k) :
    inst2 (liftB χ) c z = inst2 χ (rem c (fstT z)) (sndT z) := by
  first
  | (simp only [inst2, liftB, Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp)
  | (simp only [inst2, liftB, Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp [rem])
  | (simp only [inst2, liftB, rem, Syn.subst_subst]; congr 1; funext j; fin_cases j <;>
      simp [subst_ap2, subst_fstT, subst_sndT])

theorem inst2_mulPB (χp χm ψp ψm : PTm 2) (c z : PTm k) :
    inst2 (mulPB χp χm ψp ψm) c z =
      inst2 χp c (fstT z) * inst2 ψp c (sndT z) + inst2 χm c (fstT z) * inst2 ψm c (sndT z) := by
  have e : inst2 (mulPB χp χm ψp ψm) c z =
      inst2 (rccFstB χp) c z * inst2 (rccSndB ψp) c z + inst2 (rccFstB χm) c z * inst2 (rccSndB ψm) c z := by
    first
    | (simp only [mulPB, inst2, PTm.subst_add, PTm.subst_mul]; done)
    | (simp [mulPB, inst2]; done)
  rw [e]
  simp only [inst2_rccFstB, inst2_rccSndB]

theorem inst2_mulMB (χp χm ψp ψm : PTm 2) (c z : PTm k) :
    inst2 (mulMB χp χm ψp ψm) c z =
      inst2 χp c (fstT z) * inst2 ψm c (sndT z) + inst2 χm c (fstT z) * inst2 ψp c (sndT z) := by
  have e : inst2 (mulMB χp χm ψp ψm) c z =
      inst2 (rccFstB χp) c z * inst2 (rccSndB ψm) c z + inst2 (rccFstB χm) c z * inst2 (rccSndB ψp) c z := by
    first
    | (simp only [mulMB, inst2, PTm.subst_add, PTm.subst_mul]; done)
    | (simp [mulMB, inst2]; done)
  rw [e]
  simp only [inst2_rccFstB, inst2_rccSndB]

/-! ## Readings at an explicit pair -/

/-- `liftB χ` at `⟨q₁, t⟩` reads `χ(c mod q₁, t)`. -/
theorem rcc_lift_read (χ : PTm 2) (c q₁ t : PTm k) :
    Γ ⊢[PRAAx] inst2 (liftB χ) c (pairT q₁ t) ≐ inst2 χ (rem c q₁) t := by
  rw [inst2_liftB]
  exact congrInst2 χ (congrAp2 remF (.eqRefl c) (LeanProofs.IPRA.fst_pair q₁ t))
    (LeanProofs.IPRA.snd_pair q₁ t)

theorem rcc_readP (χp χm ψp ψm : PTm 2) (c t s : PTm k) :
    Γ ⊢[PRAAx] inst2 (mulPB χp χm ψp ψm) c (pairT t s) ≐
      inst2 χp c t * inst2 ψp c s + inst2 χm c t * inst2 ψm c s := by
  rw [inst2_mulPB]
  exact congrAdd
    (congrMul (congrInst2 χp (.eqRefl c) (LeanProofs.IPRA.fst_pair t s))
      (congrInst2 ψp (.eqRefl c) (LeanProofs.IPRA.snd_pair t s)))
    (congrMul (congrInst2 χm (.eqRefl c) (LeanProofs.IPRA.fst_pair t s))
      (congrInst2 ψm (.eqRefl c) (LeanProofs.IPRA.snd_pair t s)))

theorem rcc_readM (χp χm ψp ψm : PTm 2) (c t s : PTm k) :
    Γ ⊢[PRAAx] inst2 (mulMB χp χm ψp ψm) c (pairT t s) ≐
      inst2 χp c t * inst2 ψm c s + inst2 χm c t * inst2 ψp c s := by
  rw [inst2_mulMB]
  exact congrAdd
    (congrMul (congrInst2 χp (.eqRefl c) (LeanProofs.IPRA.fst_pair t s))
      (congrInst2 ψm (.eqRefl c) (LeanProofs.IPRA.snd_pair t s)))
    (congrMul (congrInst2 χm (.eqRefl c) (LeanProofs.IPRA.fst_pair t s))
      (congrInst2 ψp (.eqRefl c) (LeanProofs.IPRA.snd_pair t s)))

/-! ## Products: the ring identities -/

/-- With `U = ab + cd`, `V = ad + cb`, `W = AB + CD`, `Z = AD + CB`:
`UW + VZ = (aA + cC)(bB + dD) + (aC + cA)(bD + dB)`. -/
theorem rcc_ringP {a b c d A B C D U V W Z : PTm k}
    (hU : Γ ⊢[PRAAx] U ≐ a * b + c * d) (hV : Γ ⊢[PRAAx] V ≐ a * d + c * b)
    (hW : Γ ⊢[PRAAx] W ≐ A * B + C * D) (hZ : Γ ⊢[PRAAx] Z ≐ A * D + C * B) :
    Γ ⊢[PRAAx] U * W + V * Z ≐ (a * A + c * C) * (b * B + d * D) + (a * C + c * A) * (b * D + d * B) := by
  ipra_lc 𝔞 W * natEq hU + 𝔞 (a * b + c * d) * natEq hW + 𝔞 Z * natEq hV + 𝔞 (a * d + c * b) * natEq hZ

/-- With the same `U, V, W, Z`: `UZ + VW = (aA + cC)(bD + dB) + (aC + cA)(bB + dD)`. -/
theorem rcc_ringM {a b c d A B C D U V W Z : PTm k}
    (hU : Γ ⊢[PRAAx] U ≐ a * b + c * d) (hV : Γ ⊢[PRAAx] V ≐ a * d + c * b)
    (hW : Γ ⊢[PRAAx] W ≐ A * B + C * D) (hZ : Γ ⊢[PRAAx] Z ≐ A * D + C * B) :
    Γ ⊢[PRAAx] U * Z + V * W ≐ (a * A + c * C) * (b * D + d * B) + (a * C + c * A) * (b * B + d * D) := by
  ipra_lc 𝔞 Z * natEq hU + 𝔞 (a * b + c * d) * natEq hZ + 𝔞 W * natEq hV + 𝔞 (a * d + c * b) * natEq hW

/-! ## Products: the five hypotheses at terms -/

theorem rcc_mul_atP (χp χm ψp ψm : PTm 2) {x y q t s : PTm k}
    (hU : Γ ⊢[PRAAx] inst2 χp (rem (x * y) q) t ≐ inst2 χp x t * inst2 χp y t + inst2 χm x t * inst2 χm y t)
    (hV : Γ ⊢[PRAAx] inst2 χm (rem (x * y) q) t ≐ inst2 χp x t * inst2 χm y t + inst2 χm x t * inst2 χp y t)
    (hW : Γ ⊢[PRAAx] inst2 ψp (rem (x * y) q) s ≐ inst2 ψp x s * inst2 ψp y s + inst2 ψm x s * inst2 ψm y s)
    (hZ : Γ ⊢[PRAAx] inst2 ψm (rem (x * y) q) s ≐ inst2 ψp x s * inst2 ψm y s + inst2 ψm x s * inst2 ψp y s) :
    Γ ⊢[PRAAx] inst2 (mulPB χp χm ψp ψm) (rem (x * y) q) (pairT t s) ≐
      inst2 (mulPB χp χm ψp ψm) x (pairT t s) * inst2 (mulPB χp χm ψp ψm) y (pairT t s) +
      inst2 (mulMB χp χm ψp ψm) x (pairT t s) * inst2 (mulMB χp χm ψp ψm) y (pairT t s) := by
  have l : Γ ⊢[PRAAx] inst2 (mulPB χp χm ψp ψm) (rem (x * y) q) (pairT t s) ≐
      inst2 χp (rem (x * y) q) t * inst2 ψp (rem (x * y) q) s +
        inst2 χm (rem (x * y) q) t * inst2 ψm (rem (x * y) q) s :=
    rcc_readP χp χm ψp ψm (rem (x * y) q) t s
  have r : Γ ⊢[PRAAx] inst2 χp (rem (x * y) q) t * inst2 ψp (rem (x * y) q) s +
        inst2 χm (rem (x * y) q) t * inst2 ψm (rem (x * y) q) s ≐
      (inst2 χp x t * inst2 ψp x s + inst2 χm x t * inst2 ψm x s) *
          (inst2 χp y t * inst2 ψp y s + inst2 χm y t * inst2 ψm y s) +
        (inst2 χp x t * inst2 ψm x s + inst2 χm x t * inst2 ψp x s) *
          (inst2 χp y t * inst2 ψm y s + inst2 χm y t * inst2 ψp y s) :=
    rcc_ringP hU hV hW hZ
  have m : Γ ⊢[PRAAx] inst2 (mulPB χp χm ψp ψm) x (pairT t s) * inst2 (mulPB χp χm ψp ψm) y (pairT t s) +
        inst2 (mulMB χp χm ψp ψm) x (pairT t s) * inst2 (mulMB χp χm ψp ψm) y (pairT t s) ≐
      (inst2 χp x t * inst2 ψp x s + inst2 χm x t * inst2 ψm x s) *
          (inst2 χp y t * inst2 ψp y s + inst2 χm y t * inst2 ψm y s) +
        (inst2 χp x t * inst2 ψm x s + inst2 χm x t * inst2 ψp x s) *
          (inst2 χp y t * inst2 ψm y s + inst2 χm y t * inst2 ψp y s) :=
    congrAdd (congrMul (rcc_readP χp χm ψp ψm x t s) (rcc_readP χp χm ψp ψm y t s))
      (congrMul (rcc_readM χp χm ψp ψm x t s) (rcc_readM χp χm ψp ψm y t s))
  exact l.eqTrans (r.eqTrans m.eqSymm)

theorem rcc_mul_atM (χp χm ψp ψm : PTm 2) {x y q t s : PTm k}
    (hU : Γ ⊢[PRAAx] inst2 χp (rem (x * y) q) t ≐ inst2 χp x t * inst2 χp y t + inst2 χm x t * inst2 χm y t)
    (hV : Γ ⊢[PRAAx] inst2 χm (rem (x * y) q) t ≐ inst2 χp x t * inst2 χm y t + inst2 χm x t * inst2 χp y t)
    (hW : Γ ⊢[PRAAx] inst2 ψp (rem (x * y) q) s ≐ inst2 ψp x s * inst2 ψp y s + inst2 ψm x s * inst2 ψm y s)
    (hZ : Γ ⊢[PRAAx] inst2 ψm (rem (x * y) q) s ≐ inst2 ψp x s * inst2 ψm y s + inst2 ψm x s * inst2 ψp y s) :
    Γ ⊢[PRAAx] inst2 (mulMB χp χm ψp ψm) (rem (x * y) q) (pairT t s) ≐
      inst2 (mulPB χp χm ψp ψm) x (pairT t s) * inst2 (mulMB χp χm ψp ψm) y (pairT t s) +
      inst2 (mulMB χp χm ψp ψm) x (pairT t s) * inst2 (mulPB χp χm ψp ψm) y (pairT t s) := by
  have l : Γ ⊢[PRAAx] inst2 (mulMB χp χm ψp ψm) (rem (x * y) q) (pairT t s) ≐
      inst2 χp (rem (x * y) q) t * inst2 ψm (rem (x * y) q) s +
        inst2 χm (rem (x * y) q) t * inst2 ψp (rem (x * y) q) s :=
    rcc_readM χp χm ψp ψm (rem (x * y) q) t s
  have r : Γ ⊢[PRAAx] inst2 χp (rem (x * y) q) t * inst2 ψm (rem (x * y) q) s +
        inst2 χm (rem (x * y) q) t * inst2 ψp (rem (x * y) q) s ≐
      (inst2 χp x t * inst2 ψp x s + inst2 χm x t * inst2 ψm x s) *
          (inst2 χp y t * inst2 ψm y s + inst2 χm y t * inst2 ψp y s) +
        (inst2 χp x t * inst2 ψm x s + inst2 χm x t * inst2 ψp x s) *
          (inst2 χp y t * inst2 ψp y s + inst2 χm y t * inst2 ψm y s) :=
    rcc_ringM hU hV hW hZ
  have m : Γ ⊢[PRAAx] inst2 (mulPB χp χm ψp ψm) x (pairT t s) * inst2 (mulMB χp χm ψp ψm) y (pairT t s) +
        inst2 (mulMB χp χm ψp ψm) x (pairT t s) * inst2 (mulPB χp χm ψp ψm) y (pairT t s) ≐
      (inst2 χp x t * inst2 ψp x s + inst2 χm x t * inst2 ψm x s) *
          (inst2 χp y t * inst2 ψm y s + inst2 χm y t * inst2 ψp y s) +
        (inst2 χp x t * inst2 ψm x s + inst2 χm x t * inst2 ψp x s) *
          (inst2 χp y t * inst2 ψp y s + inst2 χm y t * inst2 ψm y s) :=
    congrAdd (congrMul (rcc_readP χp χm ψp ψm x t s) (rcc_readM χp χm ψp ψm y t s))
      (congrMul (rcc_readM χp χm ψp ψm x t s) (rcc_readP χp χm ψp ψm y t s))
  exact l.eqTrans (r.eqTrans m.eqSymm)

/-- `mulP(c) + mulM(c) = (χp(c) + χm(c)) (ψp(c) + ψm(c)) ≤ 1`. -/
theorem rcc_mul_bound_at (χp χm ψp ψm : PTm 2) {c t s : PTm k}
    (hχ : Γ ⊢[PRAAx] le (inst2 χp c t + inst2 χm c t) (succ zero))
    (hψ : Γ ⊢[PRAAx] le (inst2 ψp c s + inst2 ψm c s) (succ zero)) :
    Γ ⊢[PRAAx] le (inst2 (mulPB χp χm ψp ψm) c (pairT t s) + inst2 (mulMB χp χm ψp ψm) c (pairT t s))
      (succ zero) := by
  have m : Γ ⊢[PRAAx] le ((inst2 χp c t + inst2 χm c t) * (inst2 ψp c s + inst2 ψm c s))
      (succ zero * succ zero) :=
    Common.mul_le_mul hχ hψ
  have e : Γ ⊢[PRAAx] (inst2 χp c t + inst2 χm c t) * (inst2 ψp c s + inst2 ψm c s) ≐
      (inst2 χp c t * inst2 ψp c s + inst2 χm c t * inst2 ψm c s) +
        (inst2 χp c t * inst2 ψm c s + inst2 χm c t * inst2 ψp c s) := by
    ipra_lc
  have r : Γ ⊢[PRAAx] inst2 (mulPB χp χm ψp ψm) c (pairT t s) + inst2 (mulMB χp χm ψp ψm) c (pairT t s) ≐
      (inst2 χp c t * inst2 ψp c s + inst2 χm c t * inst2 ψm c s) +
        (inst2 χp c t * inst2 ψm c s + inst2 χm c t * inst2 ψp c s) :=
    congrAdd (rcc_readP χp χm ψp ψm c t s) (rcc_readM χp χm ψp ψm c t s)
  exact le_congr (e.eqTrans r.eqSymm) (one_mul (succ zero)) m

/-! ## Products: the five hypotheses -/

/-- Multiplicativity of the positive part of a product of two real characters modulo `q`. -/
theorem mul_mulP (χp χm ψp ψm : PTm 2) {q t s : PTm k}
    (hχP : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 χp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
        inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) +
        inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)))))))
    (hχM : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 χm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
        inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) +
        inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)))))))
    (hψP : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 ψp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift s)) ≐
        inst2 ψp (var 1) (Syn.shift (Syn.shift s)) * inst2 ψp (var 0) (Syn.shift (Syn.shift s)) +
        inst2 ψm (var 1) (Syn.shift (Syn.shift s)) * inst2 ψm (var 0) (Syn.shift (Syn.shift s)))))))
    (hψM : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 ψm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift s)) ≐
        inst2 ψp (var 1) (Syn.shift (Syn.shift s)) * inst2 ψm (var 0) (Syn.shift (Syn.shift s)) +
        inst2 ψm (var 1) (Syn.shift (Syn.shift s)) * inst2 ψp (var 0) (Syn.shift (Syn.shift s))))))) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 (mulPB χp χm ψp ψm) (rem (var 1 * var 0) (Syn.shift (Syn.shift q)))
          (Syn.shift (Syn.shift (pairT t s))) ≐
        inst2 (mulPB χp χm ψp ψm) (var 1) (Syn.shift (Syn.shift (pairT t s))) *
          inst2 (mulPB χp χm ψp ψm) (var 0) (Syn.shift (Syn.shift (pairT t s))) +
        inst2 (mulMB χp χm ψp ψm) (var 1) (Syn.shift (Syn.shift (pairT t s))) *
          inst2 (mulMB χp χm ψp ψm) (var 0) (Syn.shift (Syn.shift (pairT t s))))))) := by
  refine .allI (.allI (.impI (.impI ?_)))
  simp only [LeanProofs.IPRA.shift_pairT]
  let Δ : List (Fm PTm (k + 2)) := lt (var 0) (Syn.shift (Syn.shift q)) ::
    lt (var 1) (Syn.shift (Syn.shift q)) :: (Γ.map Fm.shift).map Fm.shift
  have a1 : Δ ⊢[PRAAx] inst2 χp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
      inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) +
      inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) :=
    Prf.impE (Prf.impE hχP.allOpen.allOpen.wk.wk Prf.hyp1) Prf.hyp0
  have a2 : Δ ⊢[PRAAx] inst2 χm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
      inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) +
      inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) :=
    Prf.impE (Prf.impE hχM.allOpen.allOpen.wk.wk Prf.hyp1) Prf.hyp0
  have a3 : Δ ⊢[PRAAx] inst2 ψp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift s)) ≐
      inst2 ψp (var 1) (Syn.shift (Syn.shift s)) * inst2 ψp (var 0) (Syn.shift (Syn.shift s)) +
      inst2 ψm (var 1) (Syn.shift (Syn.shift s)) * inst2 ψm (var 0) (Syn.shift (Syn.shift s)) :=
    Prf.impE (Prf.impE hψP.allOpen.allOpen.wk.wk Prf.hyp1) Prf.hyp0
  have a4 : Δ ⊢[PRAAx] inst2 ψm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift s)) ≐
      inst2 ψp (var 1) (Syn.shift (Syn.shift s)) * inst2 ψm (var 0) (Syn.shift (Syn.shift s)) +
      inst2 ψm (var 1) (Syn.shift (Syn.shift s)) * inst2 ψp (var 0) (Syn.shift (Syn.shift s)) :=
    Prf.impE (Prf.impE hψM.allOpen.allOpen.wk.wk Prf.hyp1) Prf.hyp0
  exact rcc_mul_atP χp χm ψp ψm a1 a2 a3 a4

/-- Multiplicativity of the negative part of a product of two real characters modulo `q`. -/
theorem mul_mulM (χp χm ψp ψm : PTm 2) {q t s : PTm k}
    (hχP : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 χp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
        inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) +
        inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)))))))
    (hχM : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 χm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
        inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) +
        inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)))))))
    (hψP : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 ψp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift s)) ≐
        inst2 ψp (var 1) (Syn.shift (Syn.shift s)) * inst2 ψp (var 0) (Syn.shift (Syn.shift s)) +
        inst2 ψm (var 1) (Syn.shift (Syn.shift s)) * inst2 ψm (var 0) (Syn.shift (Syn.shift s)))))))
    (hψM : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 ψm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift s)) ≐
        inst2 ψp (var 1) (Syn.shift (Syn.shift s)) * inst2 ψm (var 0) (Syn.shift (Syn.shift s)) +
        inst2 ψm (var 1) (Syn.shift (Syn.shift s)) * inst2 ψp (var 0) (Syn.shift (Syn.shift s))))))) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 (mulMB χp χm ψp ψm) (rem (var 1 * var 0) (Syn.shift (Syn.shift q)))
          (Syn.shift (Syn.shift (pairT t s))) ≐
        inst2 (mulPB χp χm ψp ψm) (var 1) (Syn.shift (Syn.shift (pairT t s))) *
          inst2 (mulMB χp χm ψp ψm) (var 0) (Syn.shift (Syn.shift (pairT t s))) +
        inst2 (mulMB χp χm ψp ψm) (var 1) (Syn.shift (Syn.shift (pairT t s))) *
          inst2 (mulPB χp χm ψp ψm) (var 0) (Syn.shift (Syn.shift (pairT t s))))))) := by
  refine .allI (.allI (.impI (.impI ?_)))
  simp only [LeanProofs.IPRA.shift_pairT]
  let Δ : List (Fm PTm (k + 2)) := lt (var 0) (Syn.shift (Syn.shift q)) ::
    lt (var 1) (Syn.shift (Syn.shift q)) :: (Γ.map Fm.shift).map Fm.shift
  have a1 : Δ ⊢[PRAAx] inst2 χp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
      inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) +
      inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) :=
    Prf.impE (Prf.impE hχP.allOpen.allOpen.wk.wk Prf.hyp1) Prf.hyp0
  have a2 : Δ ⊢[PRAAx] inst2 χm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
      inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) +
      inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) :=
    Prf.impE (Prf.impE hχM.allOpen.allOpen.wk.wk Prf.hyp1) Prf.hyp0
  have a3 : Δ ⊢[PRAAx] inst2 ψp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift s)) ≐
      inst2 ψp (var 1) (Syn.shift (Syn.shift s)) * inst2 ψp (var 0) (Syn.shift (Syn.shift s)) +
      inst2 ψm (var 1) (Syn.shift (Syn.shift s)) * inst2 ψm (var 0) (Syn.shift (Syn.shift s)) :=
    Prf.impE (Prf.impE hψP.allOpen.allOpen.wk.wk Prf.hyp1) Prf.hyp0
  have a4 : Δ ⊢[PRAAx] inst2 ψm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift s)) ≐
      inst2 ψp (var 1) (Syn.shift (Syn.shift s)) * inst2 ψm (var 0) (Syn.shift (Syn.shift s)) +
      inst2 ψm (var 1) (Syn.shift (Syn.shift s)) * inst2 ψp (var 0) (Syn.shift (Syn.shift s)) :=
    Prf.impE (Prf.impE hψM.allOpen.allOpen.wk.wk Prf.hyp1) Prf.hyp0
  exact rcc_mul_atM χp χm ψp ψm a1 a2 a3 a4

/-- A product of two real characters is bounded: `mulP(c) + mulM(c) ≤ 1` below `q`. -/
theorem mul_bound (χp χm ψp ψm : PTm 2) {q t s : PTm k}
    (hχb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (hψb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 ψp (var 0) (Syn.shift s) + inst2 ψm (var 0) (Syn.shift s)) (succ zero))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 (mulPB χp χm ψp ψm) (var 0) (Syn.shift (pairT t s)) +
        inst2 (mulMB χp χm ψp ψm) (var 0) (Syn.shift (pairT t s))) (succ zero)) := by
  refine .allI (.impI ?_)
  simp only [LeanProofs.IPRA.shift_pairT]
  have hχ : (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero) :=
    Prf.impE hχb.allOpen.wk Prf.hyp0
  have hψ : (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (inst2 ψp (var 0) (Syn.shift s) + inst2 ψm (var 0) (Syn.shift s)) (succ zero) :=
    Prf.impE hψb.allOpen.wk Prf.hyp0
  exact rcc_mul_bound_at χp χm ψp ψm hχ hψ

/-- The positive part of a product at `1 mod q`: `1 · 1 + 0 · 0 = 1`. -/
theorem mul_oneP (χp χm ψp ψm : PTm 2) {q t s : PTm k}
    (hχ1 : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t ≐ succ zero)
    (hχ0 : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q) t ≐ zero)
    (hψ1 : Γ ⊢[PRAAx] inst2 ψp (rem (succ zero) q) s ≐ succ zero)
    (hψ0 : Γ ⊢[PRAAx] inst2 ψm (rem (succ zero) q) s ≐ zero) :
    Γ ⊢[PRAAx] inst2 (mulPB χp χm ψp ψm) (rem (succ zero) q) (pairT t s) ≐ succ zero := by
  have p1 : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t * inst2 ψp (rem (succ zero) q) s ≐ succ zero :=
    (congrMul hχ1 hψ1).eqTrans (one_mul (succ zero))
  have p0 : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q) t * inst2 ψm (rem (succ zero) q) s ≐ zero :=
    mul_eq_zero_of_left hχ0
  have e : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t * inst2 ψp (rem (succ zero) q) s +
      inst2 χm (rem (succ zero) q) t * inst2 ψm (rem (succ zero) q) s ≐ succ zero :=
    (congrAdd p1 p0).eqTrans (add_zero (succ zero))
  exact (rcc_readP χp χm ψp ψm (rem (succ zero) q) t s).eqTrans e

/-- The negative part of a product at `1 mod q`: `1 · 0 + 0 · 1 = 0`. -/
theorem mul_oneM (χp χm ψp ψm : PTm 2) {q t s : PTm k}
    (hχ0 : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q) t ≐ zero)
    (hψ0 : Γ ⊢[PRAAx] inst2 ψm (rem (succ zero) q) s ≐ zero) :
    Γ ⊢[PRAAx] inst2 (mulMB χp χm ψp ψm) (rem (succ zero) q) (pairT t s) ≐ zero := by
  have p1 : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t * inst2 ψm (rem (succ zero) q) s ≐ zero :=
    mul_eq_zero_of_right hψ0
  have p0 : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q) t * inst2 ψp (rem (succ zero) q) s ≐ zero :=
    mul_eq_zero_of_left hχ0
  have e : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t * inst2 ψm (rem (succ zero) q) s +
      inst2 χm (rem (succ zero) q) t * inst2 ψp (rem (succ zero) q) s ≐ zero :=
    (congrAdd p1 p0).eqTrans (add_zero zero)
  exact (rcc_readM χp χm ψp ψm (rem (succ zero) q) t s).eqTrans e

/-! ## Lifts: multiplicativity at terms -/

/-- The lifted multiplicativity equation at `x`, `y`, from the input equation at `x mod q₁`, `y mod q₁`. -/
theorem rcc_lift_mul_at (w a b a' b' : PTm 2) {q q₁ M x y t : PTm k}
    (hq₁ : Γ ⊢[PRAAx] le (succ zero) q₁) (hM : Γ ⊢[PRAAx] le (succ zero) M)
    (hfac : Γ ⊢[PRAAx] q ≐ q₁ * M)
    (hW : Γ ⊢[PRAAx] lt (rem x q₁) q₁ ⟶ (lt (rem y q₁) q₁ ⟶
      (inst2 w (rem (rem x q₁ * rem y q₁) q₁) t ≐
        inst2 a (rem x q₁) t * inst2 b (rem y q₁) t + inst2 a' (rem x q₁) t * inst2 b' (rem y q₁) t))) :
    Γ ⊢[PRAAx] inst2 (liftB w) (rem (x * y) q) (pairT q₁ t) ≐
      inst2 (liftB a) x (pairT q₁ t) * inst2 (liftB b) y (pairT q₁ t) +
      inst2 (liftB a') x (pairT q₁ t) * inst2 (liftB b') y (pairT q₁ t) := by
  have hq₁p : Γ ⊢[PRAAx] q₁ ≐ succ (pred q₁) := Common.pos_of_one_le hq₁
  have rr : Γ ⊢[PRAAx] rem (rem (x * y) q) q₁ ≐ rem (rem x q₁ * rem y q₁) q₁ :=
    (rcc_rem_rem hq₁ hM hfac (x * y)).eqTrans (rem_mul_rems x y hq₁p)
  have hx : Γ ⊢[PRAAx] lt (rem x q₁) q₁ := AnalyticNumberTheory.Multiplicative.rem_lt' hq₁p x
  have hy : Γ ⊢[PRAAx] lt (rem y q₁) q₁ := AnalyticNumberTheory.Multiplicative.rem_lt' hq₁p y
  have e : Γ ⊢[PRAAx] inst2 w (rem (rem x q₁ * rem y q₁) q₁) t ≐
      inst2 a (rem x q₁) t * inst2 b (rem y q₁) t + inst2 a' (rem x q₁) t * inst2 b' (rem y q₁) t :=
    Prf.impE (Prf.impE hW hx) hy
  have l0 : Γ ⊢[PRAAx] inst2 (liftB w) (rem (x * y) q) (pairT q₁ t) ≐ inst2 w (rem (rem (x * y) q) q₁) t :=
    rcc_lift_read w (rem (x * y) q) q₁ t
  have l1 : Γ ⊢[PRAAx] inst2 w (rem (rem (x * y) q) q₁) t ≐ inst2 w (rem (rem x q₁ * rem y q₁) q₁) t :=
    congrInst2 w rr (.eqRefl t)
  have r : Γ ⊢[PRAAx] inst2 (liftB a) x (pairT q₁ t) * inst2 (liftB b) y (pairT q₁ t) +
        inst2 (liftB a') x (pairT q₁ t) * inst2 (liftB b') y (pairT q₁ t) ≐
      inst2 a (rem x q₁) t * inst2 b (rem y q₁) t + inst2 a' (rem x q₁) t * inst2 b' (rem y q₁) t :=
    congrAdd (congrMul (rcc_lift_read a x q₁ t) (rcc_lift_read b y q₁ t))
      (congrMul (rcc_lift_read a' x q₁ t) (rcc_lift_read b' y q₁ t))
  exact l0.eqTrans (l1.eqTrans (e.eqTrans r.eqSymm))

/-! ## Lifts: the five hypotheses -/

/-- Multiplicativity of the positive part of a real character modulo `q₁`, lifted along `q = q₁ M`. -/
theorem lift_mulP (χp χm : PTm 2) {q q₁ M t : PTm k}
    (hq₁ : Γ ⊢[PRAAx] le (succ zero) q₁) (hM : Γ ⊢[PRAAx] le (succ zero) M)
    (hfac : Γ ⊢[PRAAx] q ≐ q₁ * M)
    (hmP : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q₁)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q₁)) ⟶
      (inst2 χp (rem (var 1 * var 0) (Syn.shift (Syn.shift q₁))) (Syn.shift (Syn.shift t)) ≐
        inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) +
        inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t))))))) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 (liftB χp) (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift (pairT q₁ t))) ≐
        inst2 (liftB χp) (var 1) (Syn.shift (Syn.shift (pairT q₁ t))) *
          inst2 (liftB χp) (var 0) (Syn.shift (Syn.shift (pairT q₁ t))) +
        inst2 (liftB χm) (var 1) (Syn.shift (Syn.shift (pairT q₁ t))) *
          inst2 (liftB χm) (var 0) (Syn.shift (Syn.shift (pairT q₁ t))))))) := by
  have hq₁' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift (Syn.shift q₁)) :=
    Order.shift_one_le (Order.shift_one_le hq₁)
  have hM' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift (Syn.shift M)) :=
    Order.shift_one_le (Order.shift_one_le hM)
  have hfac' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx]
      Syn.shift (Syn.shift q) ≐ Syn.shift (Syn.shift q₁) * Syn.shift (Syn.shift M) :=
    rcc_shift_fac (rcc_shift_fac hfac)
  have hW := rcc_mul_hyp_at χp χp χp χm χm hmP (rem (var 1) (Syn.shift (Syn.shift q₁)))
    (rem (var 0) (Syn.shift (Syn.shift q₁)))
  refine .allI (.allI (.impI (.impI ?_)))
  simp only [LeanProofs.IPRA.shift_pairT]
  exact rcc_lift_mul_at χp χp χp χm χm hq₁'.wk.wk hM'.wk.wk hfac'.wk.wk hW.wk.wk

/-- Multiplicativity of the negative part of a real character modulo `q₁`, lifted along `q = q₁ M`. -/
theorem lift_mulM (χp χm : PTm 2) {q q₁ M t : PTm k}
    (hq₁ : Γ ⊢[PRAAx] le (succ zero) q₁) (hM : Γ ⊢[PRAAx] le (succ zero) M)
    (hfac : Γ ⊢[PRAAx] q ≐ q₁ * M)
    (hmM : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q₁)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q₁)) ⟶
      (inst2 χm (rem (var 1 * var 0) (Syn.shift (Syn.shift q₁))) (Syn.shift (Syn.shift t)) ≐
        inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) +
        inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t))))))) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 (liftB χm) (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift (pairT q₁ t))) ≐
        inst2 (liftB χp) (var 1) (Syn.shift (Syn.shift (pairT q₁ t))) *
          inst2 (liftB χm) (var 0) (Syn.shift (Syn.shift (pairT q₁ t))) +
        inst2 (liftB χm) (var 1) (Syn.shift (Syn.shift (pairT q₁ t))) *
          inst2 (liftB χp) (var 0) (Syn.shift (Syn.shift (pairT q₁ t))))))) := by
  have hq₁' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift (Syn.shift q₁)) :=
    Order.shift_one_le (Order.shift_one_le hq₁)
  have hM' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift (Syn.shift M)) :=
    Order.shift_one_le (Order.shift_one_le hM)
  have hfac' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx]
      Syn.shift (Syn.shift q) ≐ Syn.shift (Syn.shift q₁) * Syn.shift (Syn.shift M) :=
    rcc_shift_fac (rcc_shift_fac hfac)
  have hW := rcc_mul_hyp_at χm χp χm χm χp hmM (rem (var 1) (Syn.shift (Syn.shift q₁)))
    (rem (var 0) (Syn.shift (Syn.shift q₁)))
  refine .allI (.allI (.impI (.impI ?_)))
  simp only [LeanProofs.IPRA.shift_pairT]
  exact rcc_lift_mul_at χm χp χm χm χp hq₁'.wk.wk hM'.wk.wk hfac'.wk.wk hW.wk.wk

/-- A lifted real character is bounded: `χp(c mod q₁) + χm(c mod q₁) ≤ 1` for every `c` (in particular
below `q`). Only `q₁ ≥ 1` is needed. -/
theorem lift_bound (χp χm : PTm 2) {q q₁ t : PTm k} (hq₁ : Γ ⊢[PRAAx] le (succ zero) q₁)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q₁) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 (liftB χp) (var 0) (Syn.shift (pairT q₁ t)) + inst2 (liftB χm) (var 0) (Syn.shift (pairT q₁ t)))
        (succ zero)) := by
  have hq₁' : Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift q₁) := Order.shift_one_le hq₁
  have hB : Γ.map Fm.shift ⊢[PRAAx] lt (rem (var 0) (Syn.shift q₁)) (Syn.shift q₁) ⟶
      le (inst2 χp (rem (var 0) (Syn.shift q₁)) (Syn.shift t) +
        inst2 χm (rem (var 0) (Syn.shift q₁)) (Syn.shift t)) (succ zero) :=
    rcc_bound_hyp_at χp χm hb (rem (var 0) (Syn.shift q₁))
  refine .allI (.impI ?_)
  simp only [LeanProofs.IPRA.shift_pairT]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
  have hp : Δ ⊢[PRAAx] Syn.shift q₁ ≐ succ (pred (Syn.shift q₁)) := Common.pos_of_one_le hq₁'.wk
  have hx : Δ ⊢[PRAAx] lt (rem (var 0) (Syn.shift q₁)) (Syn.shift q₁) :=
    AnalyticNumberTheory.Multiplicative.rem_lt' hp (var 0)
  have h : Δ ⊢[PRAAx] le (inst2 χp (rem (var 0) (Syn.shift q₁)) (Syn.shift t) +
      inst2 χm (rem (var 0) (Syn.shift q₁)) (Syn.shift t)) (succ zero) :=
    Prf.impE hB.wk hx
  have e : Δ ⊢[PRAAx] inst2 (liftB χp) (var 0) (pairT (Syn.shift q₁) (Syn.shift t)) +
        inst2 (liftB χm) (var 0) (pairT (Syn.shift q₁) (Syn.shift t)) ≐
      inst2 χp (rem (var 0) (Syn.shift q₁)) (Syn.shift t) + inst2 χm (rem (var 0) (Syn.shift q₁)) (Syn.shift t) :=
    congrAdd (rcc_lift_read χp (var 0) (Syn.shift q₁) (Syn.shift t))
      (rcc_lift_read χm (var 0) (Syn.shift q₁) (Syn.shift t))
  exact le_congr e.eqSymm (.eqRefl _) h

/-- `χp(1 mod q)` of the lift is `χp(1 mod q₁) = 1`. -/
theorem lift_oneP (χp : PTm 2) {q q₁ M t : PTm k}
    (hq₁ : Γ ⊢[PRAAx] le (succ zero) q₁) (hM : Γ ⊢[PRAAx] le (succ zero) M)
    (hfac : Γ ⊢[PRAAx] q ≐ q₁ * M)
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q₁) t ≐ succ zero) :
    Γ ⊢[PRAAx] inst2 (liftB χp) (rem (succ zero) q) (pairT q₁ t) ≐ succ zero := by
  have l0 : Γ ⊢[PRAAx] inst2 (liftB χp) (rem (succ zero) q) (pairT q₁ t) ≐
      inst2 χp (rem (rem (succ zero) q) q₁) t :=
    rcc_lift_read χp (rem (succ zero) q) q₁ t
  have l1 : Γ ⊢[PRAAx] inst2 χp (rem (rem (succ zero) q) q₁) t ≐ inst2 χp (rem (succ zero) q₁) t :=
    congrInst2 χp (rcc_rem_rem hq₁ hM hfac (succ zero)) (.eqRefl t)
  exact l0.eqTrans (l1.eqTrans h1P)

/-- `χm(1 mod q)` of the lift is `χm(1 mod q₁) = 0`. -/
theorem lift_oneM (χm : PTm 2) {q q₁ M t : PTm k}
    (hq₁ : Γ ⊢[PRAAx] le (succ zero) q₁) (hM : Γ ⊢[PRAAx] le (succ zero) M)
    (hfac : Γ ⊢[PRAAx] q ≐ q₁ * M)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q₁) t ≐ zero) :
    Γ ⊢[PRAAx] inst2 (liftB χm) (rem (succ zero) q) (pairT q₁ t) ≐ zero := by
  have l0 : Γ ⊢[PRAAx] inst2 (liftB χm) (rem (succ zero) q) (pairT q₁ t) ≐
      inst2 χm (rem (rem (succ zero) q) q₁) t :=
    rcc_lift_read χm (rem (succ zero) q) q₁ t
  have l1 : Γ ⊢[PRAAx] inst2 χm (rem (rem (succ zero) q) q₁) t ≐ inst2 χm (rem (succ zero) q₁) t :=
    congrInst2 χm (rcc_rem_rem hq₁ hM hfac (succ zero)) (.eqRefl t)
  exact l0.eqTrans (l1.eqTrans h1M)

/-! ## The twisted quadratic character modulo `d · Q` -/

/-- Positive part of `(quadratic mod d) × (principal mod Q)`, both lifted to `d · Q`. -/
abbrev quadTwistP : PTm 2 := mulPB (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM)

/-- Negative part of `(quadratic mod d) × (principal mod Q)`, both lifted to `d · Q`. -/
abbrev quadTwistM : PTm 2 := mulMB (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM)

/-- The parameter `⟨⟨d, d⟩, ⟨Q, Q⟩⟩` of the twisted character. -/
abbrev quadTwistPar (d Q : PTm k) : PTm k := pairT (pairT d d) (pairT Q Q)

/-- An odd prime is `≥ 1`. -/
theorem rcc_prime_one_le {d : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) : Γ ⊢[PRAAx] le (succ zero) d :=
  Common.one_le_of_pos (Common.pos_of_two_le (AnalyticNumberTheory.Mobius.prime_two hp))

theorem twist_mulP {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift (d * Q))) ⟶
      (lt (var 0) (Syn.shift (Syn.shift (d * Q))) ⟶
      (inst2 quadTwistP (rem (var 1 * var 0) (Syn.shift (Syn.shift (d * Q)))) (Syn.shift (Syn.shift (quadTwistPar d Q))) ≐
        inst2 quadTwistP (var 1) (Syn.shift (Syn.shift (quadTwistPar d Q))) *
          inst2 quadTwistP (var 0) (Syn.shift (Syn.shift (quadTwistPar d Q))) +
        inst2 quadTwistM (var 1) (Syn.shift (Syn.shift (quadTwistPar d Q))) *
          inst2 quadTwistM (var 0) (Syn.shift (Syn.shift (quadTwistPar d Q))))))) := by
  have hd : Γ ⊢[PRAAx] le (succ zero) d := rcc_prime_one_le hp
  exact mul_mulP (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM)
    (q := d * Q) (t := pairT d d) (s := pairT Q Q)
    (lift_mulP quadP quadM (q := d * Q) (M := Q) hd hQ (.eqRefl _) (quad_mulP hp hodd))
    (lift_mulM quadP quadM (q := d * Q) (M := Q) hd hQ (.eqRefl _) (quad_mulM hp hodd))
    (lift_mulP prinP prinM (q := d * Q) (M := d) hQ hd (mul_comm d Q) (prin_mulP hQ))
    (lift_mulM prinP prinM (q := d * Q) (M := d) hQ hd (mul_comm d Q) (prin_mulM Q))

theorem twist_mulM {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift (d * Q))) ⟶
      (lt (var 0) (Syn.shift (Syn.shift (d * Q))) ⟶
      (inst2 quadTwistM (rem (var 1 * var 0) (Syn.shift (Syn.shift (d * Q)))) (Syn.shift (Syn.shift (quadTwistPar d Q))) ≐
        inst2 quadTwistP (var 1) (Syn.shift (Syn.shift (quadTwistPar d Q))) *
          inst2 quadTwistM (var 0) (Syn.shift (Syn.shift (quadTwistPar d Q))) +
        inst2 quadTwistM (var 1) (Syn.shift (Syn.shift (quadTwistPar d Q))) *
          inst2 quadTwistP (var 0) (Syn.shift (Syn.shift (quadTwistPar d Q))))))) := by
  have hd : Γ ⊢[PRAAx] le (succ zero) d := rcc_prime_one_le hp
  exact mul_mulM (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM)
    (q := d * Q) (t := pairT d d) (s := pairT Q Q)
    (lift_mulP quadP quadM (q := d * Q) (M := Q) hd hQ (.eqRefl _) (quad_mulP hp hodd))
    (lift_mulM quadP quadM (q := d * Q) (M := Q) hd hQ (.eqRefl _) (quad_mulM hp hodd))
    (lift_mulP prinP prinM (q := d * Q) (M := d) hQ hd (mul_comm d Q) (prin_mulP hQ))
    (lift_mulM prinP prinM (q := d * Q) (M := d) hQ hd (mul_comm d Q) (prin_mulM Q))

theorem twist_bound {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
      le (inst2 quadTwistP (var 0) (Syn.shift (quadTwistPar d Q)) + inst2 quadTwistM (var 0) (Syn.shift (quadTwistPar d Q)))
        (succ zero)) := by
  have hd : Γ ⊢[PRAAx] le (succ zero) d := rcc_prime_one_le hp
  exact mul_bound (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM)
    (q := d * Q) (t := pairT d d) (s := pairT Q Q)
    (lift_bound quadP quadM (q := d * Q) hd (quad_bound d))
    (lift_bound prinP prinM (q := d * Q) hQ (prin_bound Q))

theorem twist_oneP {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] inst2 quadTwistP (rem (succ zero) (d * Q)) (quadTwistPar d Q) ≐ succ zero := by
  have hd : Γ ⊢[PRAAx] le (succ zero) d := rcc_prime_one_le hp
  exact mul_oneP (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM)
    (q := d * Q) (t := pairT d d) (s := pairT Q Q)
    (lift_oneP quadP (q := d * Q) (M := Q) hd hQ (.eqRefl _) (quad_oneP hp))
    (lift_oneM quadM (q := d * Q) (M := Q) hd hQ (.eqRefl _) (quad_oneM hp))
    (lift_oneP prinP (q := d * Q) (M := d) hQ hd (mul_comm d Q) (prin_oneP hQ))
    (lift_oneM prinM (q := d * Q) (M := d) hQ hd (mul_comm d Q) (prin_oneM Q))

theorem twist_oneM {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] inst2 quadTwistM (rem (succ zero) (d * Q)) (quadTwistPar d Q) ≐ zero := by
  have hd : Γ ⊢[PRAAx] le (succ zero) d := rcc_prime_one_le hp
  exact mul_oneM (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM)
    (q := d * Q) (t := pairT d d) (s := pairT Q Q)
    (lift_oneM quadM (q := d * Q) (M := Q) hd hQ (.eqRefl _) (quad_oneM hp))
    (lift_oneM prinM (q := d * Q) (M := d) hQ hd (mul_comm d Q) (prin_oneM Q))

/-- The twisted quadratic character `(· / d) × 1_Q`, lifted to `d · Q`, is a real character modulo `d · Q`
(parameter `quadTwistPar d Q`): the five shared hypotheses. -/
theorem twist_char {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    (Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift (d * Q))) ⟶
      (lt (var 0) (Syn.shift (Syn.shift (d * Q))) ⟶
      (inst2 quadTwistP (rem (var 1 * var 0) (Syn.shift (Syn.shift (d * Q)))) (Syn.shift (Syn.shift (quadTwistPar d Q))) ≐
        inst2 quadTwistP (var 1) (Syn.shift (Syn.shift (quadTwistPar d Q))) *
          inst2 quadTwistP (var 0) (Syn.shift (Syn.shift (quadTwistPar d Q))) +
        inst2 quadTwistM (var 1) (Syn.shift (Syn.shift (quadTwistPar d Q))) *
          inst2 quadTwistM (var 0) (Syn.shift (Syn.shift (quadTwistPar d Q)))))))) ∧
    (Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift (d * Q))) ⟶
      (lt (var 0) (Syn.shift (Syn.shift (d * Q))) ⟶
      (inst2 quadTwistM (rem (var 1 * var 0) (Syn.shift (Syn.shift (d * Q)))) (Syn.shift (Syn.shift (quadTwistPar d Q))) ≐
        inst2 quadTwistP (var 1) (Syn.shift (Syn.shift (quadTwistPar d Q))) *
          inst2 quadTwistM (var 0) (Syn.shift (Syn.shift (quadTwistPar d Q))) +
        inst2 quadTwistM (var 1) (Syn.shift (Syn.shift (quadTwistPar d Q))) *
          inst2 quadTwistP (var 0) (Syn.shift (Syn.shift (quadTwistPar d Q)))))))) ∧
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
      le (inst2 quadTwistP (var 0) (Syn.shift (quadTwistPar d Q)) + inst2 quadTwistM (var 0) (Syn.shift (quadTwistPar d Q)))
        (succ zero))) ∧
    (Γ ⊢[PRAAx] inst2 quadTwistP (rem (succ zero) (d * Q)) (quadTwistPar d Q) ≐ succ zero) ∧
    (Γ ⊢[PRAAx] inst2 quadTwistM (rem (succ zero) (d * Q)) (quadTwistPar d Q) ≐ zero) :=
  ⟨twist_mulP hp hodd hQ, twist_mulM hp hodd hQ, twist_bound hp hQ, twist_oneP hp hQ, twist_oneM hp hQ⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
