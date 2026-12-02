import IPRADerivations.AnalyticNumberTheory.GRH.GroupAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.QuadraticCharacter
import IPRADerivations.AnalyticNumberTheory.GoldbachPhi
import IPRADerivations.DiophantineNumberTheory.SquareResidues
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.SumOrder

/-!
# GRH in iPRA, step 58: the quadratic character has mean zero

The twist step of the report (`chapters/disks.tex`, `dsk:group-twist`) uses that the quadratic character
modulo an odd prime has mean zero. With the two parts `quadP`, `quadM` of step 57 (parameter `t = p`), for a
prime `p` with `par p = 1`, so `p = 2h + 1` with `h = half p`:

  `Σ_{c<p} χp(c) = h` (`quad_orth_pos`), `Σ_{c<p} χm(c) = h` (`quad_orth_neg`),

hence `Σ_{c<p} χ(c) = Σ χp − Σ χm = 0` (`quad_orth`). No nonresidue has to be exhibited.

**The count.** The cell `hitA(c, y, p) = [(y + 1)² mod p = c]` (variables `0 = c`, `1 = y`, `2 = p`) counts
the roots `x = y + 1 ∈ [1, h]` of `x² ≡ c`. In the nested-sum form of `Core/Fubini` the row of `c` is the body
`rowB hitA` read at `(y, ⟨c, p⟩)`, and the column of `y` is `colB hitA` read at `(c, ⟨y, p⟩)`.

1. `quad_hits`: for `c < p`, `χp(c) = Σ_{y<h} hitA(c, y, p)`.
   * A hit makes `c` a unit (`x = y + 1 < p` is a unit, `QuadraticCharacter.qc_unit_mul`) and a square
     (`qc_rb_of_sq`), so every hit is at most `χp(c)` (`qo_hit_le`); when `χp(c) = 0` the row vanishes
     (`qo_sum_zero`). This covers `c = 0` and the units with `rb p c = 0` at once.
   * When `c` is a unit with `rb p c = 1`, the witness `x₀ < p` of the residue bit is positive (else
     `c ≡ 0`), and `SquareResidues.half_cases` with `neg_sq` moves it to `x₁ ∈ [1, h]` (`x₀` or `p − x₀`).
     Any hit `y < h` then has `(y + 1)² ≡ x₁²`, so `y + 1 = x₁` by `FourSquaresSeed.sq_inj` in both orders
     (`qo_eq_of_sq`): the row is the delta sum `Σ_{y<h} [x₁ − 1 = y] = 1` (`Core/Fubini.sum_delta`,
     `qo_sum_one`).
2. Exchange (`Core/Fubini.fubini`): `Σ_{c<p} Σ_{y<h} hitA = Σ_{y<h} Σ_{c<p} hitA`, and each column is the
   delta sum `Σ_{c<p} [(y + 1)² mod p = c] = 1` since the residue is below `p` (`qo_col_one`); `h` ones add up
   to `h` (`Core/SumOrder.sum_one_body`). This is `quad_orth_pos`.
3. `χp + χm = [gcd(c, p) = 1]` pointwise (`qc_quad_split`), so `Σ χp + Σ χm = φ(p) = p − 1 = 2h`
   (`GoldbachPhi.phi_prime`), and `quad_orth_neg` follows from `quad_orth_pos`.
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

/-! ## Shifts -/

theorem qo_shf_half (a : PTm k) : Syn.shift (half a) = half (Syn.shift a) := by
  simp only [Syn.shift, half, subst_ap1]

theorem qo_shf_rem (x y : PTm k) : Syn.shift (rem x y) = rem (Syn.shift x) (Syn.shift y) :=
  ga_sh_rem x y

theorem qo_shf_mul (a b : PTm k) : Syn.shift (a * b) = Syn.shift a * Syn.shift b :=
  ga_sh_mul a b

theorem qo_shf_zero : Syn.shift (zero : PTm k) = zero := by
  simp only [Syn.shift, ConciseIPRA.PTm.subst_zero]

theorem qo_shf_inst2 (b : PTm 2) (i x : PTm k) :
    Syn.shift (inst2 b i x) = inst2 b (Syn.shift i) (Syn.shift x) :=
  ga_sh_inst2 b i x

/-- The constant body `1`. -/
theorem qo_inst2_one (i x : PTm k) : inst2 (one : PTm 2) i x = one := by
  simp only [inst2, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-! ## The hit cell -/

/-- The hit cell `[(y + 1)² mod p = c]`: variable `0 = c`, `1 = y`, `2 = p`. -/
def hitA : PTm 3 := eqb (rem (succ (var 1) * succ (var 1)) (var 2)) (var 0)

theorem inst3_hitA (c y p : PTm k) : inst3 hitA c y p = eqb (rem (succ y * succ y) p) c := by
  simp [inst3, hitA]

/-- The row of `c`, read at `(y, ⟨c, p⟩)`. -/
theorem qo_row_at (y c p : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB hitA) y (pairT c p) ≐ eqb (rem (succ y * succ y) p) c := by
  rw [inst2_rowB, inst3_hitA]
  exact Common.congrEqb (congrAp2 remF (.eqRefl _) (snd_pair c p)) (fst_pair c p)

/-- The column of `y`, read at `(c, ⟨y, p⟩)`. -/
theorem qo_col_at (c y p : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB hitA) c (pairT y p) ≐ eqb (rem (succ y * succ y) p) c := by
  rw [inst2_colB, inst3_hitA]
  have ey : Γ ⊢[PRAAx] fstT (pairT y p) ≐ y := fst_pair y p
  exact Common.congrEqb (congrAp2 remF (congrMul (congrSucc ey) (congrSucc ey)) (snd_pair y p)) (.eqRefl c)

/-! ## Roots below `h` -/

/-- `y < h` gives `y + 1 < p` for `p = 2h + 1`. -/
theorem qo_succ_lt {y p : PTm k} (ep : Γ ⊢[PRAAx] p ≐ two * half p + one)
    (hy : Γ ⊢[PRAAx] lt y (half p)) : Γ ⊢[PRAAx] lt (succ y) p := by
  have e : Γ ⊢[PRAAx] p ≐ succ (half p) + half p := by ipra_lc natEq ep
  have h1 : Γ ⊢[PRAAx] le (succ (succ y)) (succ (half p)) := Order.succ_le_succ hy
  exact le_trans h1 (le_of_eq_add e)

/-- `gcd(y + 1, p) = 1` for a prime `p` and `y + 1 < p`. -/
theorem qo_unit_succ {y p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hlt : Γ ⊢[PRAAx] lt (succ y) p) :
    Γ ⊢[PRAAx] gcd (succ y) p ≐ succ zero := by
  have hnd : Γ ⊢[PRAAx] neg (dvd p (succ y)) :=
    .impI (DiophantineNumberTheory.FourSquaresSeed.not_dvd_small (Common.succ_pos y).wk hlt.wk Prf.hyp0)
  exact DiophantineNumberTheory.Coprime.gcd_comm_one (Common.succ_pos y) (gcd_prime hp hnd)

/-- A hit `(y + 1)² ≡ c` with `y < h` and `c < p` makes `c` a unit and a square: `χp(c) = 1`. -/
theorem qo_hit_quadP {y c p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hc : Γ ⊢[PRAAx] lt c p) (hy : Γ ⊢[PRAAx] lt y (half p))
    (hit : Γ ⊢[PRAAx] rem (succ y * succ y) p ≐ c) : Γ ⊢[PRAAx] inst2 quadP c p ≐ succ zero := by
  rw [inst2_quadP]
  have hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p) := prime_eq_succ_pred hp
  have hlt : Γ ⊢[PRAAx] lt (succ y) p := qo_succ_lt (odd_of hodd) hy
  have hu : Γ ⊢[PRAAx] gcd (succ y) p ≐ succ zero := qo_unit_succ hp hlt
  have g : Γ ⊢[PRAAx] gcd c p ≐ succ zero :=
    (DiophantineNumberTheory.QuarticStep.congrGcd hit.eqSymm (.eqRefl p)).eqTrans (qc_unit_mul hp1 hu hu)
  have hcc : Γ ⊢[PRAAx] rem c p ≐ c := AnalyticNumberTheory.ConvolutionAssoc.rem_small hc
  have r : Γ ⊢[PRAAx] rb p c ≐ succ zero := qc_rb_of_sq hlt (hit.eqTrans hcc.eqSymm)
  exact (congrMul (eqb_of_eq g) r).eqTrans (one_mul (succ zero))

/-- Below `h`, a hit is at most `χp(c)`. -/
theorem qo_hit_le {y c p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hc : Γ ⊢[PRAAx] lt c p) (hy : Γ ⊢[PRAAx] lt y (half p)) :
    Γ ⊢[PRAAx] le (eqb (rem (succ y * succ y) p) c) (inst2 quadP c p) := by
  refine .orE (eq_or_ne (rem (succ y * succ y) p) c) ?_ ?_
  · let Δ : List (Fm PTm k) := (rem (succ y * succ y) p ≐ c) :: Γ
    have h0 : Δ ⊢[PRAAx] rem (succ y * succ y) p ≐ c := Prf.hyp0
    have q : Δ ⊢[PRAAx] inst2 quadP c p ≐ succ zero := qo_hit_quadP hp.wk hodd.wk hc.wk hy.wk h0
    exact le_congr (.eqRefl _) q.eqSymm (Common.eqb_le_one _ _)
  · let Δ : List (Fm PTm k) := neg (rem (succ y * succ y) p ≐ c) :: Γ
    have h0 : Δ ⊢[PRAAx] neg (rem (succ y * succ y) p ≐ c) := Prf.hyp0
    have z : Δ ⊢[PRAAx] eqb (rem (succ y * succ y) p) c ≐ zero := eqb_of_ne h0
    exact le_congr z.eqSymm (.eqRefl _) (zero_le _)

/-- Two hits below `h` are the same root: from `(y₁ + 1)² ≡ (y + 1)²` and `y, y₁ < h`, `y₁ = y`. -/
theorem qo_eq_of_sq {y y1 p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ep : Γ ⊢[PRAAx] p ≐ two * half p + one) (hy : Γ ⊢[PRAAx] lt y (half p))
    (hy1 : Γ ⊢[PRAAx] lt y1 (half p))
    (e : Γ ⊢[PRAAx] rem (succ y1 * succ y1) p ≐ rem (succ y * succ y) p) : Γ ⊢[PRAAx] y1 ≐ y := by
  refine .orE (eq_or_ne y1 y) Prf.hyp0 (.orE (Order.lt_or_gt_of_ne Prf.hyp0) ?_ ?_)
  · exact .botE _ (DiophantineNumberTheory.FourSquaresSeed.sq_inj hp.wk.wk ep.wk.wk
      (Order.succ_le_succ Prf.hyp0) hy.wk.wk e.wk.wk)
  · exact .botE _ (DiophantineNumberTheory.FourSquaresSeed.sq_inj hp.wk.wk ep.wk.wk
      (Order.succ_le_succ Prf.hyp0) hy1.wk.wk e.wk.wk.eqSymm)

/-- Two equality bits agree when the equalities imply each other. -/
theorem qo_eqb_iff {A B C D : PTm k} (h1 : ((A ≐ B) :: Γ) ⊢[PRAAx] C ≐ D)
    (h2 : ((C ≐ D) :: Γ) ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] eqb A B ≐ eqb C D := by
  refine Permutation.eqb_swap (.impI (.impI ?_)) (.impI h1)
  exact .impE Prf.hyp1 (.impE (Prf.impI h2).wk.wk Prf.hyp0)

/-- With the hit `(y₁ + 1)² ≡ c` below `h`: `[(y + 1)² ≡ c] = [y₁ = y]` for `y < h`. -/
theorem qo_hit_eqb {y y1 c p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ep : Γ ⊢[PRAAx] p ≐ two * half p + one) (hy : Γ ⊢[PRAAx] lt y (half p))
    (hy1 : Γ ⊢[PRAAx] lt y1 (half p)) (h1 : Γ ⊢[PRAAx] rem (succ y1 * succ y1) p ≐ c) :
    Γ ⊢[PRAAx] eqb (rem (succ y * succ y) p) c ≐ eqb y1 y := by
  refine qo_eqb_iff ?_ ?_
  · exact qo_eq_of_sq hp.wk ep.wk hy.wk hy1.wk (h1.wk.eqTrans Prf.hyp0.eqSymm)
  · have h : ((y1 ≐ y) :: Γ) ⊢[PRAAx] succ y ≐ succ y1 := congrSucc Prf.hyp0.eqSymm
    exact (congrAp2 remF (congrMul h h) (.eqRefl p)).eqTrans h1.wk

/-! ## Step 1: the rows -/

/-- `χp(c) = 0` makes the row of `c` vanish. -/
theorem qo_sum_zero {c p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hc : Γ ⊢[PRAAx] lt c p) (h0 : Γ ⊢[PRAAx] inst2 quadP c p ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB hitA)) (half p) (pairT c p) ≐ zero := by
  have hp' := AnalyticNumberTheory.Fermat.prime_shift hp
  have hodd' := qc_shift_odd hodd
  have hc' := Order.shift_lt hc
  have h0' : Γ.map Fm.shift ⊢[PRAAx] inst2 quadP (Syn.shift c) (Syn.shift p) ≐ zero := by
    simpa only [qo_shf_inst2, qo_shf_zero] using Order.shift_eq h0
  refine sum_zero_of_bounded (rowB hitA) (pairT c p) (half p) (.allI (.impI ?_))
  rw [shift_pairT, qo_shf_half]
  have bound := qo_hit_le (y := var 0) hp'.wk hodd'.wk hc'.wk Prf.hyp0
  exact (qo_row_at (var 0) (Syn.shift c) (Syn.shift p)).eqTrans
    ((monus_zero _).eqSymm.eqTrans (le_congr (.eqRefl _) h0'.wk bound))

/-- A root `x ∈ [1, h]` of `x² ≡ c` makes the row of `c` the single hit at `y = x − 1`. -/
theorem qo_sum_one {x c p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hx1 : Γ ⊢[PRAAx] x ≐ succ (pred x)) (hxh : Γ ⊢[PRAAx] le x (half p))
    (hsq : Γ ⊢[PRAAx] rem (x * x) p ≐ c) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB hitA)) (half p) (pairT c p) ≐ succ zero := by
  have hy : Γ ⊢[PRAAx] lt (pred x) (half p) := le_congr hx1 (.eqRefl _) hxh
  have hr : Γ ⊢[PRAAx] rem (succ (pred x) * succ (pred x)) p ≐ c :=
    (congrAp2 remF (congrMul hx1 hx1).eqSymm (.eqRefl p)).eqTrans hsq
  have hy' : Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift (pred x)) (half (Syn.shift p)) := by
    simpa only [qo_shf_half] using Order.shift_lt hy
  have hr' : Γ.map Fm.shift ⊢[PRAAx]
      rem (succ (Syn.shift (pred x)) * succ (Syn.shift (pred x))) (Syn.shift p) ≐ Syn.shift c := by
    simpa only [qo_shf_rem, qo_shf_mul, shift_succ''] using Order.shift_eq hr
  refine ga_sum_delta_const (rowB hitA) hy (.allI (.impI ?_))
  rw [shift_pairT, qo_shf_half, ga_sh_one]
  exact (qo_row_at _ _ _).eqTrans ((qo_hit_eqb (AnalyticNumberTheory.Fermat.prime_shift hp).wk
    (odd_of (qc_shift_odd hodd)).wk Prf.hyp0 hy'.wk hr'.wk).eqTrans (Common.mul_one_right' _))

/-- A root `x < p` of `x² ≡ c` for a unit `c < p`, moved into `[1, h]`. -/
theorem qo_root_of {x c p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hc : Γ ⊢[PRAAx] lt c p) (hu : Γ ⊢[PRAAx] gcd c p ≐ succ zero) (hx : Γ ⊢[PRAAx] lt x p)
    (hsq : Γ ⊢[PRAAx] rem (x * x) p ≐ rem c p) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB hitA)) (half p) (pairT c p) ≐ succ zero := by
  have hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p) := prime_eq_succ_pred hp
  have hp2 : Γ ⊢[PRAAx] le two p := AnalyticNumberTheory.Mobius.prime_two hp
  have ep : Γ ⊢[PRAAx] p ≐ two * half p + one := odd_of hodd
  have hcc : Γ ⊢[PRAAx] rem c p ≐ c := AnalyticNumberTheory.ConvolutionAssoc.rem_small hc
  have hsq' : Γ ⊢[PRAAx] rem (x * x) p ≐ c := hsq.eqTrans hcc
  -- `x ≠ 0`, since `c` is a unit
  have hc1 : Γ ⊢[PRAAx] c ≐ succ (pred c) := AnalyticNumberTheory.Euler.pos_of_cop hp2 hu
  have hx1 : Γ ⊢[PRAAx] x ≐ succ (pred x) := by
    refine .orE (zero_or_succ x) ?_ Prf.hyp0
    let Δ : List (Fm PTm k) := (x ≐ zero) :: Γ
    have h0 : Δ ⊢[PRAAx] x ≐ zero := Prf.hyp0
    have z : Δ ⊢[PRAAx] rem (x * x) p ≐ zero :=
      (congrAp2 remF (mul_eq_zero_of_left h0) (.eqRefl p)).eqTrans (rem_zero p)
    have e : Δ ⊢[PRAAx] c ≐ zero := hsq'.wk.eqSymm.eqTrans z
    exact succ_ne_zero' _ (hc1.wk.eqSymm.eqTrans e)
  refine .orE (DiophantineNumberTheory.SquareResidues.half_cases ep (le_of_lt hx)) ?_ ?_
  · -- `x ≤ h`
    have h0 : (le x (half p) :: Γ) ⊢[PRAAx] le x (half p) := Prf.hyp0
    exact qo_sum_one hp.wk hodd.wk hx1.wk h0 hsq'.wk
  · -- `p − x ≤ h`
    let Δ : List (Fm PTm k) := le (monus p x) (half p) :: Γ
    have h0 : Δ ⊢[PRAAx] le (monus p x) (half p) := Prf.hyp0
    have m1 : Δ ⊢[PRAAx] monus p x ≐ succ (pred (monus p x)) :=
      Common.pos_of_one_le (Common.one_le_monus_of_lt x p hx.wk)
    have ms : Δ ⊢[PRAAx] rem (monus p x * monus p x) p ≐ c :=
      (DiophantineNumberTheory.SquareResidues.neg_sq hp1.wk (le_of_lt hx.wk)).eqTrans hsq'.wk
    exact qo_sum_one hp.wk hodd.wk m1 h0 ms

/-- A unit `c < p` with `rb p c = 1` has exactly one root in `[1, h]`. -/
theorem qo_root {c p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hc : Γ ⊢[PRAAx] lt c p) (hu : Γ ⊢[PRAAx] gcd c p ≐ succ zero) (hr : Γ ⊢[PRAAx] rb p c ≐ succ zero) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB hitA)) (half p) (pairT c p) ≐ succ zero := by
  have w := DiophantineNumberTheory.PairProduct.sq_search_witness hr
  exact qo_root_of hp hodd hc hu w.andE₁ w.andE₂

/-- **Step 1**: for `c < p`, `χp(c) = Σ_{y<h} [(y + 1)² mod p = c]`. -/
theorem quad_hits {c p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hc : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] inst2 quadP c p ≐ ap2 (sumF (rowB hitA)) (half p) (pairT c p) := by
  refine .orE (Common.eqb_zero_or_one (gcd c p) (succ zero)) ?_ ?_
  · -- not a unit
    let Δ : List (Fm PTm k) := (eqb (gcd c p) (succ zero) ≐ zero) :: Γ
    have u : Δ ⊢[PRAAx] eqb (gcd c p) (succ zero) ≐ zero := Prf.hyp0
    have q : Δ ⊢[PRAAx] inst2 quadP c p ≐ zero := by
      rw [inst2_quadP]
      exact mul_eq_zero_of_left u
    exact q.eqTrans (qo_sum_zero hp.wk hodd.wk hc.wk q).eqSymm
  · refine .orE (qc_rb_cases p c).wk ?_ ?_
    · -- a unit and a nonresidue
      let Δ : List (Fm PTm k) := (rb p c ≐ zero) :: (eqb (gcd c p) (succ zero) ≐ one) :: Γ
      have r : Δ ⊢[PRAAx] rb p c ≐ zero := Prf.hyp0
      have q : Δ ⊢[PRAAx] inst2 quadP c p ≐ zero := by
        rw [inst2_quadP]
        exact mul_eq_zero_of_right r
      exact q.eqTrans (qo_sum_zero hp.wk.wk hodd.wk.wk hc.wk.wk q).eqSymm
    · -- a unit and a residue
      let Δ : List (Fm PTm k) := (rb p c ≐ succ zero) :: (eqb (gcd c p) (succ zero) ≐ one) :: Γ
      have r : Δ ⊢[PRAAx] rb p c ≐ succ zero := Prf.hyp0
      have u : Δ ⊢[PRAAx] eqb (gcd c p) (succ zero) ≐ succ zero := Prf.hyp1
      have q : Δ ⊢[PRAAx] inst2 quadP c p ≐ succ zero := by
        rw [inst2_quadP]
        exact (congrMul u r).eqTrans (one_mul (succ zero))
      have s : Δ ⊢[PRAAx] ap2 (sumF (rowB hitA)) (half p) (pairT c p) ≐ succ zero :=
        qo_root hp.wk.wk hodd.wk.wk hc.wk.wk (Common.eq_of_eqb u) r
      exact q.eqTrans s.eqSymm

/-! ## Step 2: the columns and the exchange -/

/-- Every root `y + 1` hits exactly one residue: `Σ_{c<p} [(y + 1)² mod p = c] = 1`. -/
theorem qo_col_one (y : PTm k) {p : PTm k} (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] inst2 (pB hitA) y (pairT p p) ≐ one := by
  rw [inst2_pB]
  refine (congrAp2 (sumF (colB hitA)) (fst_pair p p) (Common.congrPairT (.eqRefl y) (snd_pair p p))).eqTrans ?_
  refine ga_sum_delta_const (colB hitA) (AnalyticNumberTheory.Multiplicative.rem_lt' hp1 (succ y * succ y))
    (.allI (.impI ?_))
  rw [shift_pairT, qo_shf_rem, qo_shf_mul, shift_succ'', ga_sh_one]
  exact (qo_col_at _ _ _).eqTrans (Common.mul_one_right' _)

/-- **Step 2**: `Σ_{c<p} χp(c) = h` for an odd prime `p = 2h + 1`. -/
theorem quad_orth_pos {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF quadP) p p ≐ half p := by
  have hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p) := prime_eq_succ_pred hp
  have hp' : Γ.map Fm.shift ⊢[PRAAx] Primes.prime (Syn.shift p) := AnalyticNumberTheory.Fermat.prime_shift hp
  have hodd' : Γ.map Fm.shift ⊢[PRAAx] par (Syn.shift p) ≐ one := qc_shift_odd hodd
  have hp1' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift p ≐ succ (pred (Syn.shift p)) := Common.pos_shift hp1
  -- the rows: `χp(c) = Σ_{y<h} hitA(c, y, p)`
  have rows : Γ ⊢[PRAAx] ap2 (sumF quadP) p p ≐ ap2 (sumF (oB hitA)) p (pairT (half p) p) := by
    refine sum_congr_bounded quadP (oB hitA) p (pairT (half p) p) p (.allI (.impI ?_))
    rw [shift_pairT, qo_shf_half]
    exact (quad_hits hp'.wk hodd'.wk Prf.hyp0).eqTrans (oB_at hitA _ _ _).eqSymm
  -- the columns: each is `1`
  have cols : Γ ⊢[PRAAx] ap2 (sumF (pB hitA)) (half p) (pairT p p) ≐ half p := by
    refine (sum_congr_bounded (pB hitA) (one : PTm 2) (pairT p p) p (half p) (.allI (.impI ?_))).eqTrans
      (sum_one_body (half p) p)
    rw [shift_pairT, qo_inst2_one]
    exact qo_col_one (var 0) hp1'.wk
  exact rows.eqTrans ((fubini hitA p (half p) p).eqTrans cols)

/-! ## Step 3: the negative part -/

/-- **Step 3**: `Σ_{c<p} χm(c) = h` for an odd prime `p = 2h + 1`, from `Σ χp + Σ χm = φ(p) = 2h`. -/
theorem quad_orth_neg {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF quadM) p p ≐ half p := by
  have hsplit : Γ ⊢[PRAAx] ap2 (sumF (addBody quadP quadM)) p p ≐ AnalyticNumberTheory.Totient.phi p := by
    refine sum_congr_bounded (addBody quadP quadM) AnalyticNumberTheory.Totient.totBody p p p
      (.allI (.impI ?_))
    rw [inst2_addBody, AnalyticNumberTheory.Totient.inst2_tot]
    exact qc_quad_split (var 0) (Syn.shift p)
  have e1 : Γ ⊢[PRAAx] ap2 (sumF quadP) p p + ap2 (sumF quadM) p p ≐ AnalyticNumberTheory.Totient.phi p :=
    (sum_add quadP quadM p p).eqSymm.eqTrans hsplit
  have e2 : Γ ⊢[PRAAx] ap2 (sumF quadP) p p ≐ half p := quad_orth_pos hp hodd
  have e3 : Γ ⊢[PRAAx] AnalyticNumberTheory.Totient.phi p + one ≐ p :=
    AnalyticNumberTheory.GoldbachPhi.phi_prime hp
  have e4 : Γ ⊢[PRAAx] p ≐ two * half p + one := odd_of hodd
  ipra_lc natEq e1 - natEq e2 + natEq e3 + natEq e4

/-- The signed reading: `Σ_{c<p} χ(c) = Σ χp − Σ χm = 0`, i.e. the two parts have equal sums. -/
theorem quad_orth {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF quadP) p p ≐ ap2 (sumF quadM) p p :=
  (quad_orth_pos hp hodd).eqTrans (quad_orth_neg hp hodd).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
