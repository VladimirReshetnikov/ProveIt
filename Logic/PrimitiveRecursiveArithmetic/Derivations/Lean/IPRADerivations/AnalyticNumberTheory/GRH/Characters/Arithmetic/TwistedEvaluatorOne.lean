import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharEvaluatorOne
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistedReciprocalMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistTail

/-!
# The compiled twisted quadratic evaluator at one

The principal-twist table has the same signed reading as the real character
at the product modulus. At the fixed cutoff it clears the positive real-part
check with the enclosure radius used in the translation plan.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The actual principal evaluation of the compiled twisted table at one. -/
def twistedOneTable (N d Q K : PTm k) : ZT k :=
  let y := twPar N Q (oneWeightParam K) d
  ⟨evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q y Q,
    evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q y Q⟩

private theorem twist_series_matches (κ χ : PTm 2) {d Q : PTm k} (N K : PTm k)
    (hd : Γ ⊢[PRAAx] le one d) (hQ : Γ ⊢[PRAAx] le one Q)
    (hu : Γ ⊢[PRAAx] charCarriesUnits χ (d * Q) (quadTwistPar d Q))
    (read : ∀ {j : Nat} {Δ : List (Fm PTm j)} (i y d' Q' : PTm j), (Δ ⊢[PRAAx] le one Q') →
      (Δ ⊢[PRAAx] inst2 (tabMassB (twWB rwG κ)) i (pairT Q' (pairT y (pairT d' d'))) ≐
        inst2 rwG (succ i) y * inst2 χ (succ i) (quadTwistPar d' Q')))
    (periodic : ∀ {j : Nat} {Δ : List (Fm PTm j)} {d' Q' : PTm j},
      (Δ ⊢[PRAAx] le one d') → (Δ ⊢[PRAAx] le one Q') → ∀ n : PTm j,
      (Δ ⊢[PRAAx] inst2 χ (rem n (d' * Q')) (quadTwistPar d' Q') ≐ inst2 χ n (quadTwistPar d' Q'))) :
    Γ ⊢[PRAAx] ap2 (sumF (tabMassB (twWB rwG κ))) N (pairT Q (pairT (oneWeightParam K) (pairT d d))) ≐
      ap2 (sumF (tabSerB rwG χ)) N (pairT (d * Q) (pairT (oneWeightParam K) (quadTwistPar d Q))) := by
  refine sum_congr_bounded _ _ _ _ N (.allI (.impI ?_))
  let C := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let i : PTm (k + 1) := var 0
  let d' := Syn.shift d
  let Q' := Syn.shift Q
  let q' := d' * Q'
  let t' := quadTwistPar d' Q'
  let K' := Syn.shift K
  have h1 : Syn.shift (one : PTm k) = one := by simp [Syn.shift]
  simp only [oneWeightParam, shift_pairT, rcc_shift_mul, h1]
  have hd' : C ⊢[PRAAx] le one d' := (Order.shift_one_le hd).wk
  have hQ' : C ⊢[PRAAx] le one Q' := (Order.shift_one_le hQ).wk
  have hq' : C ⊢[PRAAx] le one q' := rcc_one_le_mod hd' hQ' (.eqRefl _)
  have hu' : C ⊢[PRAAx] charCarriesUnits χ q' t' := by
    simpa only [rcc_shift_mul, mzb_sh_par] using
      (shift_char_carries_units χ hu).wk (ψ := lt (var 0) (Syn.shift N))
  have e := (perB_at (Γ := C) χ (succ i) q' t').eqTrans (periodic hd' hQ' (succ i))
  exact (read i (oneWeightParam K') d' Q' hQ').eqTrans
    ((congrMul (rwG_at K' one one (succ i)) e.eqSymm).eqTrans
      ((mul_comm _ _).eqTrans (real_one_table_series_at χ hq' hu' i K').eqSymm))

/-- Read both actual twisted table parts as the real-character evaluator at
the product modulus. -/
theorem twisted_one_table_parts {d Q : PTm k} (N K : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le one Q) :
    let U := twistedOneTable N d Q K
    let V := realOneTable quadTwistP quadTwistM N (d * Q) K (quadTwistPar d Q)
    Γ ⊢[PRAAx] (U.pos ≐ V.pos) ⋏ (U.neg ≐ V.neg) := by
  have hd' := rcc_prime_one_le hd
  have hq := rcc_one_le_mod hd' hQ (.eqRefl (d * Q))
  let y := oneWeightParam K
  have eP := tw_eval_principal_pos rwG (N := N) (d := d) (y := y) hQ
  have eM := tw_eval_principal_neg rwG (N := N) (d := d) (y := y) hQ
  have e := tab_eval rwG quadTwistP quadTwistM (N := N) (y := y) (t := quadTwistPar d Q) hq
  have p := twist_series_matches quadP quadTwistP N K hd' hQ (twist_unit_factorP hd hQ)
    (fun i z d' _ hh => tw_series_twistP rwG i z d' hh) ttl_twistP_rem
  have m := twist_series_matches quadM quadTwistM N K hd' hQ (twist_unit_factorM hd hQ)
    (fun i z d' _ hh => tw_series_twistM rwG i z d' hh) ttl_twistM_rem
  exact .andI (eP.eqTrans (p.eqTrans e.andE₁.eqSymm)) (eM.eqTrans (m.eqTrans e.andE₂.eqSymm))

/-- The signed value of the compiled principal-twisted table at the fixed Z1
cutoff is at least (23/(64q)), with (q=dQ). -/
theorem twisted_one_table_margin {d Q : PTm k}
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    let q := d * Q
    let K := realOnePrecision q
    let U := twistedOneTable (realOneCutoff q) d Q K
    Γ ⊢[PRAAx] le (num 23 * pw two K + num 64 * q * U.neg) (num 64 * q * U.pos) := by
  let q := d * Q
  let N := realOneCutoff q
  let K := realOnePrecision q
  have hq := rcc_one_le_mod (rcc_prime_one_le hd) hQ (.eqRefl q)
  have h := real_one_table_margin_from_exact quadTwistP quadTwistM hq (twist_bound hd hQ)
    (twist_unit_factorP hd hQ) (twist_unit_factorM hd hQ)
    (twisted_finite_reciprocal_margin hd ho hQ hc (real_one_cutoff_ge q))
  have e := twisted_one_table_parts N K hd hQ
  exact le_congr (congrAdd (.eqRefl _) (congrMul (.eqRefl _) e.andE₂.eqSymm))
    (congrMul (.eqRefl _) e.andE₁.eqSymm) h

/-- At the same dyadic precision, all later cutoffs differ from the fixed
twisted table by at most (2/(64q)), within the receiver's tail allowance. -/
theorem twisted_one_table_tail {d Q M : PTm k}
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hM : Γ ⊢[PRAAx] le (realOneCutoff (d * Q)) M) :
    let q := d * Q
    let K := realOnePrecision q
    let U := twistedOneTable (realOneCutoff q) d Q K
    let V := twistedOneTable M d Q K
    Γ ⊢[PRAAx] le (num 64 * q * absd (V.pos + U.neg) (V.neg + U.pos)) (two * pw two K) := by
  let q := d * Q
  let K := realOnePrecision q
  exact le_trans (mul_le_mul_left (num 64 * q) (twist_eval_cauchy hd ho hQ hc K one one hM))
    (real_one_tail_budget q K)

/-- Subtracting the full Z1 enclosure radius (5/(64q)) from the actual
rounded table leaves at least (18/(64q)). -/
theorem twisted_one_enclosure_margin {d Q : PTm k}
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    let q := d * Q
    let K := realOnePrecision q
    let D := pw two K
    let U := twistedOneTable (realOneCutoff q) d Q K
    Γ ⊢[PRAAx] le (num 18 * D + num 5 * D + num 64 * q * U.neg) (num 64 * q * U.pos) :=
  le_congr (by ipra_ring) (.eqRefl _) (twisted_one_table_margin hd ho hQ hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
