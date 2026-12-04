import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistedEvaluatorOne

/-!
# The enclosure of the compiled twisted evaluator at one

Comparing two precisions to the same exact reciprocal row at the fixed
cutoff, followed by the tail bound at the finer precision, encloses all
later observations of the actual evaluator.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd)
open LeanProofs.IPRA.Geometry.HypercubeSplit (le_cancel_pos)

variable {k : Nat} {Γ : List (Fm PTm k)}

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private abbrev signedDistance (U V : ZT k) : PTm k :=
  absd (U.pos + V.neg) (U.neg + V.pos)

private abbrev scaleParts (S : PTm k) (U : ZT k) : ZT k := ⟨S * U.pos, S * U.neg⟩

private theorem distance_scaled (S : PTm k) (U V : ZT k) :
    Γ ⊢[PRAAx] signedDistance (scaleParts S U) (scaleParts S V) ≐ S * signedDistance U V :=
  (AbsDiff.absd_congr (mul_add _ _ _).eqSymm (mul_add _ _ _).eqSymm).eqTrans
    (AbsDiff.absd_scale_eq _ _ _)

private theorem distance_triangle (U V W : ZT k) :
    Γ ⊢[PRAAx] le (signedDistance U W) (signedDistance U V + signedDistance V W) :=
  le_congr ((AbsDiff.absd_congr (by ipra_ring) (by ipra_ring)).eqTrans
      (AbsDiff.absd_shift_eq (U.pos + W.neg) (U.neg + W.pos) (V.neg + V.pos)))
    (.eqRefl _) (AbsDiff.absd_add (U.pos + V.neg) (V.pos + W.neg) (U.neg + V.pos) (V.neg + W.pos))

private theorem twisted_rounding {d Q : PTm k} (N K : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le one Q) :
    let q := d * Q
    let T := (reciprocalCharacter quadTwistP quadTwistM).sum N (pairT N (pairT q (quadTwistPar d Q)))
    Γ ⊢[PRAAx] le (signedDistance (scaleParts (fact N) (twistedOneTable N d Q K))
        (scaleParts (pw two K) T)) (fact N * N) := by
  have hq := rcc_one_le_mod (rcc_prime_one_le hd) hQ (.eqRefl (d * Q))
  have e := twisted_one_table_parts N K hd hQ
  have h := real_one_table_rounding quadTwistP quadTwistM (N := N) (K := K) hq (twist_bound hd hQ)
    (twist_unit_factorP hd hQ) (twist_unit_factorM hd hQ)
  exact le_congr (AbsDiff.absd_congr
    (congrAdd (congrMul (.eqRefl _) e.andE₁.eqSymm) (.eqRefl _))
    ((congrAdd (.eqRefl _) (congrMul (.eqRefl _) e.andE₂.eqSymm)).eqTrans (add_comm _ _))) (.eqRefl _) h

private theorem twisted_finer_at_cutoff {d Q : PTm k} (N K r : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le one Q) :
    let S := pw two r
    let U := twistedOneTable N d Q K
    let V := twistedOneTable N d Q (K + r)
    Γ ⊢[PRAAx] le (signedDistance V (scaleParts S U)) (N + S * N) := by
  let q := d * Q
  let S := pw two r
  let D := pw two K
  let E := pw two (K + r)
  let F := fact N
  let U := twistedOneTable N d Q K
  let V := twistedOneTable N d Q (K + r)
  let T := (reciprocalCharacter quadTwistP quadTwistM).sum N (pairT N (pairT q (quadTwistPar d Q)))
  have h := natEq (pw_add (Γ := Γ) two K r)
  have meet := twisted_rounding N K hd hQ
  have higher := twisted_rounding N (K + r) hd hQ
  have scaled : Γ ⊢[PRAAx] le
      (signedDistance (scaleParts S (scaleParts F U)) (scaleParts S (scaleParts D T))) (S * (F * N)) :=
    le_congr (distance_scaled _ _ _).eqSymm (.eqRefl _) (mul_le_mul_left S meet)
  have reorder (x y : PTm k) : Γ ⊢[PRAAx] S * (F * x) + S * (D * y) ≐ E * y + F * (S * x) := by
    ipra_lc [S, F, D, E] -𝔞 y * h
  have lower : Γ ⊢[PRAAx] le (signedDistance (scaleParts E T) (scaleParts F (scaleParts S U))) (S * (F * N)) :=
    le_congr ((AbsDiff.absd_congr (reorder U.pos T.neg) (reorder U.neg T.pos)).eqTrans
        (AbsDiff.absd_symm _ _)) (.eqRefl _) scaled
  have compare := le_trans (distance_triangle (Γ := Γ) (scaleParts F V) (scaleParts E T)
    (scaleParts F (scaleParts S U))) (add_le_add₂ higher lower)
  exact le_cancel_pos (Primes.fact_pos N)
    (le_congr (distance_scaled _ _ _) (by ipra_ring) compare)

/-- Every compiled principal-twisted table at a later cutoff and any higher
precision is within (4/(64q)) of the fixed Z1 observation, in the
translation plan's enclosure of radius (5/(64q)). -/
theorem twisted_one_later_table_enclosure {d Q M : PTm k} (r : PTm k)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le one Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one)
    (hM : Γ ⊢[PRAAx] le (realOneCutoff (d * Q)) M) :
    let q := d * Q
    let K := realOnePrecision q
    let S := pw two r
    let U := twistedOneTable (realOneCutoff q) d Q K
    let V := twistedOneTable M d Q (K + r)
    Γ ⊢[PRAAx] le (num 64 * q * absd (V.pos + S * U.neg) (V.neg + S * U.pos)) (num 4 * pw two (K + r)) := by
  let q := d * Q
  let N := realOneCutoff q
  let K := realOnePrecision q
  let S := pw two r
  let E := pw two (K + r)
  let U := twistedOneTable N d Q K
  let A := twistedOneTable N d Q (K + r)
  let V := twistedOneTable M d Q (K + r)
  let B := num 64 * q
  have hn := real_one_precision q (rcc_one_le_mod (rcc_prime_one_le hd) hQ (.eqRefl q))
  have hDE : Γ ⊢[PRAAx] le (pw two K) E := pw_le_pw_exp Common.one_le_two (le_add_right K r)
  have hNE := le_trans hn hDE
  have scale : Γ ⊢[PRAAx] le (B * (N + S * N)) (two * E) :=
    le_congr (by dsimp only [B, N, realOneCutoff]; ipra_ring) (by ipra_ring)
      (add_le_add₂ hNE (le_congr (mul_comm _ _) ((pw_add two K r).eqTrans (mul_comm _ _)).eqSymm
        (mul_le_mul_left S hn)))
  have ha := le_trans (mul_le_mul_left B (twisted_finer_at_cutoff N K r hd hQ)) scale
  have hv : Γ ⊢[PRAAx] le (B * signedDistance V A) (two * E) :=
    le_trans (mul_le_mul_left B (twist_eval_cauchy hd ho hQ hc (K + r) one one hM))
      (real_one_tail_budget q (K + r))
  refine le_trans (mul_le_mul_left B (distance_triangle (Γ := Γ) V A (scaleParts S U))) ?_
  exact le_congr (mul_add _ _ _).eqSymm (by ipra_ring) (add_le_add₂ hv ha)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
