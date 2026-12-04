import IPRADerivations.Core.IntOrder
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.AbsDiff
import IPRADerivations.Geometry.HypercubeSplit

/-!
# Clearing the constants in the quadratic smoothing margin

At the cutoff `N = 2(B+1)` and `X = N²`, the square lower bound and the signed
Abel error imply the claimed reciprocal margin whenever the exact weighted
identity holds. All cancellations use positive natural factors.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_le le_absd_r)
open LeanProofs.IPRA.Geometry.HypercubeSplit (le_cancel_pos)

variable {k : Nat} {Γ : List (Fm PTm k)}

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private abbrev square (n : PTm k) : PTm k := n * n
private abbrev cube (n : PTm k) : PTm k := square n * n
private abbrev cutoff (B : PTm k) : PTm k := two * succ B

private theorem margin_scale {q C F P M : PTm k} (hc : Γ ⊢[PRAAx] le one C)
    (hq : Γ ⊢[PRAAx] le C q)
    (h : Γ ⊢[PRAAx] le (num 3 * F + num 8 * C * M) (num 8 * C * P)) :
    Γ ⊢[PRAAx] le (num 3 * F + num 8 * q * M) (num 8 * q * P) := by
  let A := num 8 * C
  have hA : Γ ⊢[PRAAx] A ≐ succ (pred A) :=
    Common.pos_mul (Common.succ_pos (num 7)) (Common.pos_of_one_le hc)
  have hm := le_cancel_pos hA (le_trans (le_add_left (A * M) (num 3 * F)) h)
  have e := natEq (eq_add_of_le h)
  have ed := natEq (eq_add_of_le hm)
  have eq := natEq (eq_add_of_le hq)
  refine le_of_eq_add (d := monus (A * P) (num 3 * F + A * M) + num 8 * monus q C * monus P M) ?_
  ipra_lc [A] e + 8 * (𝔞 P - 𝔞 M) * eq + 8 * 𝔞 (monus q C) * ed

/-- The exact cleared inequality at the finite reciprocal sum. -/
theorem quadratic_margin_from_sums (B q F : PTm k) (S E T : ZT k)
    (hq : Γ ⊢[PRAAx] le (succ B) q)
    (hS : Γ ⊢[PRAAx] zle (ZT.ofNat (pred (cutoff B) * square (square (cutoff B)))) (ZT.natLit 2 * S))
    (hE : Γ ⊢[PRAAx] le (absd E.pos E.neg) (num 3 * B * F * square (square (cutoff B))))
    (hT : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (two * cube (square (cutoff B))) * T) (ZT.ofNat (num 6 * F) * S + E)) :
    Γ ⊢[PRAAx] le (num 3 * F + num 8 * q * T.neg) (num 8 * q * T.pos) := by
  let C := succ B
  let N := cutoff B
  let X := square N
  let U := ZT.ofNat (pred N * square X)
  let V := ZT.natLit 2 * S
  let W : ZT k := -ZT.ofNat (num 3 * B * F * square X)
  let dS := monus (V.pos + U.neg) (U.pos + V.neg)
  let dE := monus (E.pos + W.neg) (W.pos + E.neg)
  have eS := zle_toZ hS
  have eEn : Γ ⊢[PRAAx] zle W E :=
    le_congr (zero_add _).eqSymm (.eqRefl _) (le_trans (le_absd_r E.pos E.neg) (add_le_add_left _ hE))
  have eE := zle_toZ eEn
  have eT := ZT.toZ_eq hT
  have hc := Common.succ_pos (Γ := Γ) B
  have hn := Common.pos_mul (Common.succ_pos one) hc
  have hn' : Γ ⊢[PRAAx] N ≐ succ (pred N) := hn
  have hx : Γ ⊢[PRAAx] X ≐ num 4 * square C := by
    dsimp only [X, square, N, cutoff, C]
    ipra_ring
  let A := C * square X
  let L := num 3 * F + num 8 * C * T.neg
  let R := num 8 * C * T.pos
  have hscaled : Γ ⊢[PRAAx] A * R ≐ A * L + (num 3 * F * dS + dE) := by
    change ZT.toZ Γ U + 𝔞 dS = ZT.toZ Γ V at eS
    change ZT.toZ Γ W + 𝔞 dE = ZT.toZ Γ E at eE
    simp only [U, V, W, ZT.toZ_ofNat, ZT.toZ_mul, ZT.toZ_natLit, ZT.toZ_neg,
      toZ_def T] at eS eE eT
    ipra_lc [A, L, R, X, C, N, cutoff, cube, square] eT - 3 * 𝔞 F * eS - eE -
      2 * 𝔞 (square X) * (𝔞 T.pos - 𝔞 T.neg) * natEq hx - 3 * 𝔞 F * 𝔞 (square X) * natEq hn'
  have hX : Γ ⊢[PRAAx] X ≐ succ (pred X) := Common.pos_mul hn hn
  have hA : Γ ⊢[PRAAx] A ≐ succ (pred A) := Common.pos_mul hc (Common.pos_mul hX hX)
  exact margin_scale (Common.one_le_succ B) hq (le_cancel_pos hA (le_of_eq_add hscaled))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
