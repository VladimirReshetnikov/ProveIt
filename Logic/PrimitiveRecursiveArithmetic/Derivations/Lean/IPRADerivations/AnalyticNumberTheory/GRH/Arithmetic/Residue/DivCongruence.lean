import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.MonoConv

/-!
# GRH in iPRA, step 27: long division preserves the dividend modulo `p`

`GRH/Arithmetic/Polynomials/PolyDivide` reduces the degree of `R_u`. This module proves that nothing is lost: with the
accumulated subtractions

    S_u(j) = Σ_{t < u} c_t · [s_t ≤ j] · D_{j − s_t},     s_t = K ∸ (t + 1),   c_t = coef(R_t, s_t + d),

every coefficient `j < d + K` satisfies `(R_{u,j} + S_u(j)) mod p = A_j` (`div_congr`). Step `t`
adds `(p − c_t) X` to the coefficient of `R` and `c_t X` to `S`, with `X = [s_t ≤ j] D_{j−s_t}`;
since `c_t < p` the two add up to `p X`, which vanishes modulo `p`. Only scalar remainder
arithmetic (`GRH/Arithmetic/Residue/ModArith`) is used. `S_u(j)` is a library sum over `t` whose body reads the six
parameters `p, d, K, D, A, j` from one nested pair (`pack6`).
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

/-! ## Six packed parameters -/

/-- `⟨⟨p, d⟩, ⟨⟨K, D⟩, ⟨A, j⟩⟩⟩`. -/
abbrev pack6 (p d K D A j : PTm k) : PTm k := pairT (pairT p d) (pairT (pairT K D) (pairT A j))

abbrev g6p (y : PTm k) : PTm k := fstT (fstT y)
abbrev g6d (y : PTm k) : PTm k := sndT (fstT y)
abbrev g6K (y : PTm k) : PTm k := fstT (fstT (sndT y))
abbrev g6D (y : PTm k) : PTm k := sndT (fstT (sndT y))
abbrev g6A (y : PTm k) : PTm k := fstT (sndT (sndT y))
abbrev g6j (y : PTm k) : PTm k := sndT (sndT (sndT y))

theorem pack6_p (p d K D A j : PTm k) : Γ ⊢[PRAAx] g6p (pack6 p d K D A j) ≐ p :=
  (congrFstT (fst_pair _ _)).eqTrans (fst_pair _ _)
theorem pack6_d (p d K D A j : PTm k) : Γ ⊢[PRAAx] g6d (pack6 p d K D A j) ≐ d :=
  (congrSndT (fst_pair _ _)).eqTrans (snd_pair _ _)
theorem pack6_K (p d K D A j : PTm k) : Γ ⊢[PRAAx] g6K (pack6 p d K D A j) ≐ K :=
  (congrFstT ((congrFstT (snd_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (fst_pair _ _)
theorem pack6_D (p d K D A j : PTm k) : Γ ⊢[PRAAx] g6D (pack6 p d K D A j) ≐ D :=
  (congrSndT ((congrFstT (snd_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (snd_pair _ _)
theorem pack6_A (p d K D A j : PTm k) : Γ ⊢[PRAAx] g6A (pack6 p d K D A j) ≐ A :=
  (congrFstT ((congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
theorem pack6_j (p d K D A j : PTm k) : Γ ⊢[PRAAx] g6j (pack6 p d K D A j) ≐ j :=
  (congrSndT ((congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)

/-! ## The accumulated subtractions -/

/-- The term of step `t`: `c_t · [s_t ≤ j] · D_{j − s_t}`, all read from the packed parameter. -/
def subB : PTm 2 :=
  coef (g6p (var 1)) (remAt (g6p (var 1)) (g6d (var 1)) (g6K (var 1)) (g6D (var 1)) (g6A (var 1)) (var 0))
      (monus (g6K (var 1)) (succ (var 0)) + g6d (var 1)) *
    leBit (monus (g6K (var 1)) (succ (var 0))) (g6j (var 1)) *
    app PacketPolynomial.monicAt
      (four (g6p (var 1)) (g6d (var 1)) (g6D (var 1)) (monus (g6j (var 1)) (monus (g6K (var 1)) (succ (var 0)))))

/-- `S_u(j)`. -/
abbrev subAt (p d K D A j u : PTm k) : PTm k := ap2 (sumF subB) u (pack6 p d K D A j)

/-- The term of step `t`, read off the packed parameter. -/
theorem subB_term (p d K D A j t : PTm k) :
    Γ ⊢[PRAAx] inst2 subB t (pack6 p d K D A j) ≐
      coef p (remAt p d K D A t) (monus K (succ t) + d) * leBit (monus K (succ t)) j *
        app PacketPolynomial.monicAt (four p d D (monus j (monus K (succ t)))) := by
  simp only [inst2, subB, g6p, g6d, g6K, g6D, g6A, g6j, subst_remAt, coef, rem, quo, pw, leBit,
    PTm.subst_mul, PTm.subst_add, PTm.subst_monus, subst_ap2, subst_fstT, subst_sndT, subst_four,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  -- Unpack the six parameters.
  have hp := pack6_p (Γ := Γ) p d K D A j
  have hd := pack6_d (Γ := Γ) p d K D A j
  have hK := pack6_K (Γ := Γ) p d K D A j
  have hD := pack6_D (Γ := Γ) p d K D A j
  have hA := pack6_A (Γ := Γ) p d K D A j
  have hj := pack6_j (Γ := Γ) p d K D A j
  have hs : Γ ⊢[PRAAx] monus (g6K (pack6 p d K D A j)) (succ t) ≐ monus K (succ t) :=
    congrMonus hK (.eqRefl _)
  have hR : Γ ⊢[PRAAx]
      remAt (g6p (pack6 p d K D A j)) (g6d (pack6 p d K D A j)) (g6K (pack6 p d K D A j))
          (g6D (pack6 p d K D A j)) (g6A (pack6 p d K D A j)) t ≐ remAt p d K D A t := by
    refine congrApp divF (fun i => ?_)
    refine Fin.cases (.eqRefl _) (fun i => ?_) i
    rcases casesFive i with h | h | h | h | h <;> subst i
    · exact hp
    · exact hd
    · exact hK
    · exact hD
    · exact hA
  refine congrMul (congrMul (coef_congr hp hR (congrAdd hs hd)) (congrMonus (.eqRefl _) (congrMonus hs hj)))
    (congrApp _ (fun i => ?_))
  rcases casesFour i with h | h | h | h <;> subst i
  · exact hp
  · exact hd
  · exact hD
  · exact congrMonus hj hs

/-! ## The invariant -/

/-- One step of the congruence: if `Y + Z = p · X`, then
`(rem (R + Y) p + (S + Z)) rem p = (R + S) rem p`. -/
theorem step_congr {R S Y Z X p : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hYZ : Γ ⊢[PRAAx] Y + Z ≐ p * X) :
    Γ ⊢[PRAAx] rem (rem (R + Y) p + (S + Z)) p ≐ rem (R + S) p := by
  have hpp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  have e : Γ ⊢[PRAAx] (R + Y) + (S + Z) ≐ (R + S) + p * X := by
    ipra_lc natEq hYZ
  refine (rem_add_congr hpp (rem_rem' _ hpp) (.eqRefl _)).eqTrans ?_
  exact (congrAp2 remF e (.eqRefl _)).eqTrans (rem_add_mul' hpp)

/-- Long division preserves every coefficient below `d + K` modulo `p`:
`(R_{u,j} + S_u(j)) mod p = A_j` for `u ≤ K`. -/
theorem div_congr (p d K D A : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) {u j : PTm k}
    (hu : Γ ⊢[PRAAx] le u K) (hj : Γ ⊢[PRAAx] lt j (d + K)) :
    Γ ⊢[PRAAx] rem (coef p (remAt p d K D A u) j + subAt p d K D A j u) p ≐ coef p A j := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let P : Fm PTm (k + 1) :=
    rem (coef (sh p) (remAt (sh p) (sh d) (sh K) (sh D) (sh A) (var 0)) (sh j) +
        subAt (sh p) (sh d) (sh K) (sh D) (sh A) (sh j) (var 0)) (sh p) ≐ coef (sh p) (sh A) (sh j)
  have hpp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, sh, subst_remAt, subAt, coef, rem, quo, pw, Fm.subst_eq, PTm.subst_add, subst_ap2,
      subst_pairT, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have hR := remAt_zero (Γ := Γ) p d K D A
    refine (congrAp2 remF (congrAdd (coef_congr (.eqRefl _) hR (.eqRefl _)) (sum_zero _ _))
      (.eqRefl _)).eqTrans ?_
    exact (congrAp2 remF (add_zero _) (.eqRefl _)).eqTrans
      (Prf.andE₂ (Division.div_mod_of_lt hpp (coef_lt p A j hp)))
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift K) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, sh, subst_remAt, subAt, coef, rem, quo, pw, Fm.subst_eq, PTm.subst_add, subst_ap2,
      subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift K) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have hpΔ : Δ ⊢[PRAAx] le (succ zero) (sh p) := (Order.shift_one_le hp).wk.wk
    have hjΔ : Δ ⊢[PRAAx] lt (sh j) (sh d + sh K) := by
      have h := Order.shift_lt hj
      have e : Syn.shift (d + K) = sh d + sh K := by simp only [sh, Syn.shift, PTm.subst_add]
      rw [e] at h
      exact h.wk.wk
    let R := remAt (sh p) (sh d) (sh K) (sh D) (sh A) (var 0)
    let s : PTm (k + 1) := monus (sh K) (succ (var 0))
    let c : PTm (k + 1) := coef (sh p) R (s + sh d)
    -- The new coefficient and the new subtraction term.
    have eR : Δ ⊢[PRAAx] coef (sh p) (remAt (sh p) (sh d) (sh K) (sh D) (sh A) (succ (var 0))) (sh j) ≐
        rem (coef (sh p) R (sh j) + monus (sh p) c * leBit s (sh j) *
          app PacketPolynomial.monicAt (four (sh p) (sh d) (sh D) (monus (sh j) s))) (sh p) :=
      (coef_congr (.eqRefl _) (remAt_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans
        ((step_coef _ _ _ _ _ _ _ hpΔ hjΔ).eqTrans (stepVal_lib _ _ _ _ _ _ _ hpΔ))
    have eS : Δ ⊢[PRAAx] subAt (sh p) (sh d) (sh K) (sh D) (sh A) (sh j) (succ (var 0)) ≐
        subAt (sh p) (sh d) (sh K) (sh D) (sh A) (sh j) (var 0) + c * leBit s (sh j) *
          app PacketPolynomial.monicAt (four (sh p) (sh d) (sh D) (monus (sh j) s)) :=
      (sum_succ' subB _ _).eqTrans (congrAdd (.eqRefl _) (subB_term _ _ _ _ _ _ _))
    have hc : Δ ⊢[PRAAx] lt c (sh p) := coef_lt _ _ _ hpΔ
    have em := eq_add_of_le (le_of_lt hc)
    have hYZ : Δ ⊢[PRAAx]
        monus (sh p) c * leBit s (sh j) * app PacketPolynomial.monicAt (four (sh p) (sh d) (sh D) (monus (sh j) s)) +
          c * leBit s (sh j) * app PacketPolynomial.monicAt (four (sh p) (sh d) (sh D) (monus (sh j) s)) ≐
        sh p * (leBit s (sh j) * app PacketPolynomial.monicAt (four (sh p) (sh d) (sh D) (monus (sh j) s))) := by
      ipra_lc 𝔞 (leBit s (sh j)) * 𝔞 (app PacketPolynomial.monicAt (four (sh p) (sh d) (sh D) (monus (sh j) s))) *
        natEq em.eqSymm
    exact (congrAp2 remF (congrAdd eR eS) (.eqRefl _)).eqTrans ((step_congr hpΔ hYZ).eqTrans ih)
  have h := qfIndAtMost (P := P) hu trivial base step
  simp only [P, sh, subst_remAt, subAt, coef, rem, quo, pw, Fm.subst_eq, PTm.subst_add, subst_ap2,
    subst_pairT, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
