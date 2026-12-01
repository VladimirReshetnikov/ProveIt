import IPRADerivations.AnalyticNumberTheory.GRH.FactorBudget

/-!
# GRH in iPRA, step 45: the packet's factor count at the first layer

At `j = 1` the packet's factor count `factorSum(p, 1, d, w)` keeps only its row `t = 0`. The row
`t` carries the mask `[1 mod (t + 1) = 0]`, and for `t ≥ 1` the packet's quotient
`quotientR(1, t + 1)` is `0`, so the remainder is `1` and the mask is `0` (`mask_one_succ`). At
`t = 0` the remainder is `1 mod 1 = 0`, so the mask is `1` and the weight is `0 + 1 = 1`
(`mask_one_zero`). For `d ≥ 1` the count is therefore the inner sum of the first row
(`fs_first_layer`):

    factorSum(p, 1, d, w) = Σ_{a < p^{0+1}} irred(p, 0 + 1, a) · divides(p, 0 + 1, a, d, w).

Every monic polynomial of degree `1` is irreducible in the packet's sense: the scan of
`irred(p, 1, a)` runs over `t < 1 ∸ 1 = 0` and is empty (`irred_one`). With the parameters packed
as `⟨p, ⟨d, w⟩⟩` the count is a library sum (`Core/Definitions.sumF`) over the linear factors
`X + a`, `a < p` (`first_layer_count`):

    factorSum(p, 1, d, w) = Σ_{a < p} divides(p, 1, a, d, w).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The masks at `j = 1` -/

/-- `[x = 0] = 0` for `x = 1`. -/
theorem zbit_of_one {x : PTm k} (h : Γ ⊢[PRAAx] x ≐ succ zero) : Γ ⊢[PRAAx] zbit x ≐ zero := by
  have hlt : Γ ⊢[PRAAx] lt (num 0) x := one_le_of_eq_one h
  exact (congrMul (leBit_of_lt hlt) (.eqRefl (leBit (num 0) x))).eqTrans (zero_mul _)

/-- For `t ≥ 1` the mask `[1 mod (t + 1) = 0]` is `0`. -/
theorem mask_one_succ (V : Fin 4 → PTm k) (t : PTm k) (h1 : Γ ⊢[PRAAx] V 1 ≐ succ zero) :
    Γ ⊢[PRAAx] maskVal V (succ t) ≐ zero := by
  have hy : Γ ⊢[PRAAx] succ t + num 1 ≐ succ (succ t) :=
    (add_succ (succ t) zero).eqTrans (congrSucc (add_zero _))
  have hy1 : Γ ⊢[PRAAx] le (succ zero) (succ t + num 1) :=
    le_congr (.eqRefl _) hy.eqSymm (Order.succ_le_succ (zero_le (succ t)))
  have hy2 : Γ ⊢[PRAAx] lt (succ zero) (succ t + num 1) :=
    le_congr (.eqRefl _) hy.eqSymm (Order.succ_le_succ (Order.succ_le_succ (zero_le t)))
  have hr : Γ ⊢[PRAAx] pmod (V 1) (succ t + num 1) ≐ succ zero :=
    (pmod_congr h1 (.eqRefl _)).eqTrans (pmod_of_lt hy1 hy2)
  show Γ ⊢[PRAAx] zbit (pmod (V 1) (succ t + num 1)) ≐ zero
  exact zbit_of_one hr

/-- At `t = 0` the mask `[1 mod 1 = 0]` is `1`. -/
theorem mask_one_zero (V : Fin 4 → PTm k) (h1 : Γ ⊢[PRAAx] V 1 ≐ succ zero) :
    Γ ⊢[PRAAx] maskVal V zero ≐ succ zero := by
  have hz1 : Γ ⊢[PRAAx] (zero + num 1 : PTm k) ≐ succ zero := zero_add _
  have hr : Γ ⊢[PRAAx] pmod (V 1) (zero + num 1) ≐ num 0 :=
    (pmod_congr h1 hz1).eqTrans (pmod_self (le_refl _))
  show Γ ⊢[PRAAx] zbit (pmod (V 1) (zero + num 1)) ≐ succ zero
  exact eqBit_of_eq hr

/-- The rows `t ≥ 1` of `factorSum(p, 1, d, w)` vanish. -/
theorem fs_row_succ (V : Fin 4 → PTm k) (t : PTm k) (h1 : Γ ⊢[PRAAx] V 1 ≐ succ zero) :
    Γ ⊢[PRAAx] fsVal V (succ t) ≐ zero :=
  (congrMul ((congrMul (mask_one_succ V t h1) (.eqRefl _)).eqTrans (zero_mul _)) (.eqRefl _)).eqTrans
    (zero_mul _)

/-! ## The count is its first row -/

/-- For `d ≥ 1`, `factorSum(p, 1, d, w)` is the inner sum of its row `t = 0`. -/
theorem fs_first_layer (p d w : PTm k) (hd : Γ ⊢[PRAAx] le (succ zero) d) :
    Γ ⊢[PRAAx] app PacketPolynomial.factorSum (four p (succ zero) d w) ≐
      aggAt .total fsInner (pw p (zero + num 1)) (Fin.cases zero (four p (succ zero) d w)) := by
  have hread : Γ ⊢[PRAAx] app PacketPolynomial.factorSum (four p (succ zero) d w) ≐
      aggAt .total fsBody d (four p (succ zero) d w) :=
    readAgg (Γ := Γ) .total "t" fsBody (readVar _ _)
  have hd' : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le hd
  have c1 : Γ ⊢[PRAAx] aggAt .total fsBody d (four p (succ zero) d w) ≐
      aggAt .total fsBody (succ (pred d)) (four p (succ zero) d w) := by
    refine congrApp _ (fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hd'
    · exact .eqRefl _
  -- The rows after the first vanish.
  have e1 : Syn.shift (succ zero : PTm k) = succ zero := by simp [Syn.shift]
  have h1s : (Γ.map Fm.shift) ⊢[PRAAx] Syn.shift (four p (succ zero) d w 1) ≐ succ zero := by
    show (Γ.map Fm.shift) ⊢[PRAAx] Syn.shift (succ zero : PTm k) ≐ succ zero
    rw [e1]
    exact .eqRefl _
  have hf : (Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt fsBody (succ (var 0)) (fun i => Syn.shift (four p (succ zero) d w i)) ≐ zero :=
    (readFs (succ (var 0)) (fun i => Syn.shift (four p (succ zero) d w i))).eqTrans
      (fs_row_succ (fun i => Syn.shift (four p (succ zero) d w i)) (var 0) h1s)
  have c2 := agg_sum_from_one (Γ := Γ) fsBody (four p (succ zero) d w) (pred d) hf
  -- The first row.
  have c3 := agg_sum_succ (Γ := Γ) fsBody zero (four p (succ zero) d w)
  have c4 : Γ ⊢[PRAAx] aggAt .total fsBody zero (four p (succ zero) d w) +
      bodyAt fsBody zero (four p (succ zero) d w) ≐ fsVal (four p (succ zero) d w) zero :=
    (congrAdd (agg_zero_total fsBody (four p (succ zero) d w)) (readFs zero (four p (succ zero) d w))).eqTrans
      (zero_add _)
  have hz1 : Γ ⊢[PRAAx] (zero + num 1 : PTm k) ≐ succ zero := zero_add _
  have c5 : Γ ⊢[PRAAx] fsVal (four p (succ zero) d w) zero ≐
      aggAt .total fsInner (pw p (zero + num 1)) (Fin.cases zero (four p (succ zero) d w)) :=
    (congrMul ((congrMul (mask_one_zero (four p (succ zero) d w) (.eqRefl (succ zero))) hz1).eqTrans
      (one_mul _)) (.eqRefl _)).eqTrans (one_mul _)
  exact hread.eqTrans (c1.eqTrans (c2.eqTrans (c3.eqTrans (c4.eqTrans c5))))

/-! ## Monic polynomials of degree one are irreducible -/

/-- `irred(p, 1, a) = 1`: the scan over the degrees `t < 1 ∸ 1` is empty. -/
theorem irred_one (p a : PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.irred (three p (succ zero) a) ≐ succ zero := by
  have hb : Γ ⊢[PRAAx] monus (succ zero) (num 1) ≐ (zero : PTm k) :=
    (succ_monus_succ zero zero).eqTrans (zero_monus zero)
  have hagg0 : Γ ⊢[PRAAx] aggAt .everyBit irrOuter (monus (succ zero) (num 1)) (three p (succ zero) a) ≐
      aggAt .everyBit irrOuter zero (three p (succ zero) a) := by
    refine congrApp _ (fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hb
    · exact .eqRefl _
  have hagg : Γ ⊢[PRAAx] aggAt .everyBit irrOuter (monus (succ zero) (num 1)) (three p (succ zero) a) ≐
      succ zero :=
    hagg0.eqTrans (agg_zero_everyBit irrOuter (three p (succ zero) a))
  have hl : Γ ⊢[PRAAx] leBit (num 1) (succ zero : PTm k) ≐ succ zero := leBit_of_le (le_refl _)
  exact (readIrred (three p (succ zero) a)).eqTrans ((congrMul hl hagg).eqTrans (one_mul _))

/-- A term of the inner sum at degree `1` is the divisibility bit of the linear factor. -/
theorem inner_first (V : Fin 5 → PTm k) (x : PTm k) (h0 : Γ ⊢[PRAAx] V 0 + num 1 ≐ succ zero) :
    Γ ⊢[PRAAx] innerVal V x ≐ app PacketPolynomial.divides (five (V 1) (succ zero) x (V 3) (V 4)) := by
  have hi : Γ ⊢[PRAAx] app PacketPolynomial.irred (three (V 1) (V 0 + num 1) x) ≐ succ zero :=
    (irred_congr h0).eqTrans (irred_one (V 1) x)
  have hdv : Γ ⊢[PRAAx] app PacketPolynomial.divides (five (V 1) (V 0 + num 1) x (V 3) (V 4)) ≐
      app PacketPolynomial.divides (five (V 1) (succ zero) x (V 3) (V 4)) :=
    divides_congr_e h0
  exact (congrMul hi hdv).eqTrans (one_mul _)

theorem shf_zero_add_one {Δ : List (Fm PTm (k + 1))} :
    Δ ⊢[PRAAx] Syn.shift (zero : PTm k) + num 1 ≐ succ zero := by
  rw [shf_zero]
  exact zero_add _

/-! ## The count as a library sum -/

/-- `divides(p, 1, a, d, w)` with `a` in variable `0` and `⟨p, ⟨d, w⟩⟩` in variable `1`. -/
def linB : PTm 2 :=
  app PacketPolynomial.divides
    (five (fstT (var 1)) (succ zero) (var 0) (fstT (sndT (var 1))) (sndT (sndT (var 1))))

theorem inst2_linB (i y : PTm k) :
    inst2 linB i y =
      app PacketPolynomial.divides (five (fstT y) (succ zero) i (fstT (sndT y)) (sndT (sndT y))) := by
  simp only [inst2, linB, subst_app5, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- The term `a` of the sum, read off the packed parameter. -/
theorem lin_term (p d w i : PTm k) :
    Γ ⊢[PRAAx] inst2 linB i (pairT p (pairT d w)) ≐
      app PacketPolynomial.divides (five p (succ zero) i d w) := by
  rw [inst2_linB]
  refine congrApp _ (fun l => ?_)
  rcases casesFive l with h' | h' | h' | h' | h' <;> subst l
  · exact fst_pair p (pairT d w)
  · exact .eqRefl (succ zero)
  · exact .eqRefl i
  · exact (congrFstT (snd_pair p (pairT d w))).eqTrans (fst_pair d w)
  · exact (congrSndT (snd_pair p (pairT d w))).eqTrans (snd_pair d w)

/-- For `d ≥ 1`: `factorSum(p, 1, d, w) = Σ_{a < p} divides(p, 1, a, d, w)`. -/
theorem first_layer_count (p d w : PTm k) (hd : Γ ⊢[PRAAx] le (succ zero) d) :
    Γ ⊢[PRAAx] app PacketPolynomial.factorSum (four p (succ zero) d w) ≐
      ap2 (sumF linB) p (pairT p (pairT d w)) := by
  have hz1 : Γ ⊢[PRAAx] (zero + num 1 : PTm k) ≐ succ zero := zero_add _
  have hJ : Γ ⊢[PRAAx] pw p (zero + num 1) ≐ p := (congrAp2 powF hz1 (.eqRefl p)).eqTrans (pw_one p)
  refine (fs_first_layer p d w hd).eqTrans ((agg_eq_sum fsInner linB (Fin.cases zero (four p (succ zero) d w))
    (pairT p (pairT d w)) (pw p (zero + num 1)) ?_).eqTrans (congrAp2 (sumF linB) hJ (.eqRefl _)))
  simp only [shift_pairT]
  let ws : Fin 5 → PTm (k + 1) :=
    fun l => Syn.shift (Fin.cases (motive := fun _ => PTm k) zero (four p (succ zero) d w) l)
  exact (readFsInner (var 0) ws).eqTrans ((inner_first ws (var 0) shf_zero_add_one).eqTrans
    (lin_term (Syn.shift p) (Syn.shift d) (Syn.shift w) (var 0)).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
