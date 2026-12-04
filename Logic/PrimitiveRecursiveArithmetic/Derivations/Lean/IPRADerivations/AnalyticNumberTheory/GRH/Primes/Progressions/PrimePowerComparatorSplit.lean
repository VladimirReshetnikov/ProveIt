import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.PrimePowerCutoffTable
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ProgressionEndpoint

/-!
# Split the compiled gcd comparator into linear and higher layers

The exponent-zero slot is masked out. The exponent-one slot is the same
linear gcd factor as in the literal root-degree packet. The remaining
factors use the original cutoff scan, with the exponent offset by two.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerComparatorSplit

open_ipra
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations
open PrimePowerCutoffTable
open PrimePowerComparator (comparatorProduct gcdFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Parameters of the original block for base `p`. -/
abbrev comparatorRowData (m y p : PTm n) : PTm n :=
  pairT (p*succ y) (pairT y (pairT y m))

/-- The unchanged comparator row, starting at exponent two. -/
def comparatorHigherRow (m y p : PTm n) : PTm n :=
  ap2 (prodF (offB (offB comparatorScanBody))) (monus (succ y) (num 2))
    (pairT (num 2) (comparatorRowData m y p))

ipra_subst comparatorHigherRow [comparatorRowData, subst_ap2, subst_pairT]

/-- For the outer product, the fixed parameter carries the cutoff and degree. -/
def comparatorHigherBody : PTm 2 := comparatorHigherRow (sndT (var 1)) (fstT (var 1)) (var 0)

def comparatorHigher (m y : PTm n) : PTm n :=
  ap2 (prodF comparatorHigherBody) (succ y) (pairT y m)

/-- Instantiate the higher-row product at its actual cutoff and degree. -/
theorem comparator_higher_body_at (m y p : PTm n) :
    Γ ⊢[PRAAx] inst2 comparatorHigherBody p (pairT y m) ≐ comparatorHigherRow m y p := by
  simp only [comparatorHigherBody, inst2, subst_comparatorHigherRow, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (comparatorHigherRow (var 0) (var 1) (var 2) : PTm 3)
    with [snd_pair y m, fst_pair y m, .eqRefl p]

private theorem cell_zero (m y p : PTm n) : Γ ⊢[PRAAx] comparatorCell m y p zero ≐ one := by
  refine .orE (comparator_cell_cases m y p zero (zero_lt_succ y)) ?_ Prf.hyp0.andE₂
  exact le_lt_absurd _ Prf.hyp0.andE₁.andE₂.andE₁ (zero_lt_succ zero)

private theorem gcd_cell_one (m p : PTm n) :
    Γ ⊢[PRAAx] gcdFactor p (pw p one) m ≐ pw p (gcd m (monus p one)) := by
  change Γ ⊢[PRAAx] gcdFactor p (pw p one) m ≐ gcdFactor p p m
  ipra_congr (gcdFactor (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, pw_one p, .eqRefl m]

private theorem cell_one (m y p : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 2) y) (hp : Γ ⊢[PRAAx] le p y) :
    Γ ⊢[PRAAx] comparatorCell m y p one ≐ inst2 layerOneB' p m := by
  rw [inst_layerOneB']
  have hlt : Γ ⊢[PRAAx] lt one (succ y) := Order.succ_le_succ (le_trans le_one_two hy)
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · let Z := ap1 primeCode p ≐ zero
    let Δ := Z :: Γ
    have notPrime : Δ ⊢[PRAAx] neg (le one (ap1 primeCode p)) := .impI
      (le_lt_absurd Fm.bot (le_congr (.eqRefl _) Prf.hyp1 Prf.hyp0) (zero_lt_succ zero))
    have layer : Δ ⊢[PRAAx] layerOneVal' p m ≐ one :=
      (congrAdd (.eqRefl _) (mul_eq_zero_of_left
        ((Common.congrSg (Prf.hyp0 (Γ := Γ) (φ := Z))).eqTrans LeanProofs.IPRA.Signum.sg_zero))).eqTrans
          (add_zero _)
    refine .orE (comparator_cell_cases m y p one hlt.wk) ?_
      (Prf.hyp0.andE₂.eqTrans layer.wk.eqSymm)
    exact .botE _ (.impE notPrime.wk Prf.hyp0.andE₁.andE₁)
  · let Z := ap1 primeCode p ≐ succ (pred (ap1 primeCode p))
    let Δ := Z :: Γ
    have prime : Δ ⊢[PRAAx] le one (ap1 primeCode p) := Common.one_le_of_pos Prf.hyp0
    have valid : Δ ⊢[PRAAx] le one (ap1 primeCode p) ⋏ (le one one ⋏ le (pw p one) y) :=
      .andI prime (.andI (le_refl one) (le_congr (pw_one p).eqSymm (.eqRefl _) hp.wk))
    have nonzero : Δ ⊢[PRAAx] le one (pw p (gcd m (monus p one))) :=
      pw_one_le (le_trans le_one_two (test_facts prime).andE₁) _
    have layer : Δ ⊢[PRAAx] layerOneVal' p m ≐ pw p (gcd m (monus p one)) :=
      (congrAdd (.eqRefl _) (mul_eq_of_left_one (Common.sg_of_one_le prime))).eqTrans
        (eq_add_of_le nonzero).eqSymm
    refine .orE (comparator_cell_cases m y p one hlt.wk)
      (Prf.hyp0.andE₂.eqTrans ((gcd_cell_one m p).eqTrans layer.wk.eqSymm)) ?_
    exact .botE _ (.impE Prf.hyp0.andE₁ valid.wk)

/-- Every original comparator cell in its exponent range is at least one. -/
theorem comparator_cell_pos (m y p j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ y)) :
    Γ ⊢[PRAAx] le one (comparatorCell m y p j) := by
  refine .orE (comparator_cell_cases m y p j hj) ?_ (one_le_of_eq_one Prf.hyp0.andE₂)
  unfold gcdFactor at *
  exact le_congr (.eqRefl _) Prf.hyp0.andE₂.eqSymm
    (pw_one_le (le_trans le_one_two (test_facts Prf.hyp0.andE₁.andE₁).andE₁) _)

/-- The first two original scan slots have product equal to the linear factor. -/
private theorem comparator_first_two (m y p : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 2) y) (hp : Γ ⊢[PRAAx] le p y) :
    Γ ⊢[PRAAx] ap2 (prodF (offB comparatorScanBody)) (num 2) (comparatorRowData m y p) ≐
      inst2 layerOneB' p m := by
  let f := offB comparatorScanBody
  let x := comparatorRowData m y p
  have head : Γ ⊢[PRAAx] ap2 (prodF f) one x ≐ one :=
    (prod_succ f zero x).eqTrans
      ((congrMul (prod_zero f x) (cell_zero m y p)).eqTrans (one_mul _))
  exact (prod_succ f one x).eqTrans
    ((congrMul head (cell_one m y p hy hp)).eqTrans (one_mul _))

private theorem comparator_row_split (m y p : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 2) y) (hp : Γ ⊢[PRAAx] le p y) :
    Γ ⊢[PRAAx] inst2 comparatorBaseBody p (pairT (succ y) (pairT y (pairT y m))) ≐
      inst2 layerOneB' p m * comparatorHigherRow m y p := by
  let f := offB comparatorScanBody
  let x := comparatorRowData m y p
  let J := monus (succ y) (num 2)
  have width : Γ ⊢[PRAAx] succ y ≐ num 2+J := eq_add_of_le (le_trans hy (le_succ_self y))
  exact (BlockedProduct.block_body_at comparatorScanBody p (succ y) (pairT y (pairT y m))).eqTrans
    ((congrAp2 (prodF f) width (.eqRefl x)).eqTrans
      ((prod_split_at f (num 2) J x).eqTrans (congrMul (comparator_first_two m y p hy hp) (.eqRefl _))))

private abbrev comparatorLinearBody : PTm 2 := layerOneVal' (var 0) (sndT (var 1))

private theorem comparator_linear_body_at (m y p : PTm n) :
    Γ ⊢[PRAAx] inst2 comparatorLinearBody p (pairT y m) ≐ inst2 layerOneB' p m := by
  have read : inst2 comparatorLinearBody p (pairT y m) =
      layerOneVal' p (sndT (pairT y m)) := by
    simp only [comparatorLinearBody, inst2, layerOneVal', LeanProofs.IPRA.Signum.sg, pw, gcd,
      PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_ap1, subst_ap2, subst_ex2, subst_sndT,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [read, ← inst_layerOneB']
  exact congrInst2 layerOneB' (.eqRefl _) (snd_pair _ _)

/-- The actual cutoff comparator has the literal packet's linear layer,
times its own higher-prime-power product. -/
theorem cutoff_comparator_split (m y : PTm n) (hy : Γ ⊢[PRAAx] le (num 2) y) :
    Γ ⊢[PRAAx] comparatorProduct (cutoffTable y) m (retainedCount y) ≐
      firstLayer' m y * comparatorHigher m y := by
  let bodies : PTm 2 := comparatorLinearBody * comparatorHigherBody
  have split := cutoff_comparator_eq_blocks (Γ := Γ) m y
  have grouped := prod_mul_body (Γ := Γ) comparatorLinearBody
    comparatorHigherBody (succ y) (pairT y m)
  have head : Γ ⊢[PRAAx] ap2 (prodF comparatorLinearBody) (succ y) (pairT y m) ≐
      firstLayer' m y := by
    apply prod_congr_bounded
    simp only [shift_pairT]
    exact .allI (.impI (comparator_linear_body_at _ _ _))
  refine split.eqTrans ((prod_congr_bounded comparatorBaseBody bodies _ _ (succ y) ?_).eqTrans
    (grouped.eqTrans (congrMul head (.eqRefl _))))
  simp only [shift_succ'', shift_pairT, bodies, inst2_prodMul]
  refine .allI (.impI ?_)
  have hrow := comparator_row_split (Syn.shift m) (Syn.shift y) (var 0)
    (shift_two_le hy).wk (Order.le_of_lt_succ Prf.hyp0)
  exact hrow.eqTrans (congrMul (comparator_linear_body_at _ _ _).eqSymm
    (comparator_higher_body_at _ _ _).eqSymm)

/-- Every exponent in a higher row lies in the original scan. -/
theorem comparator_higher_exponent_lt {y i : PTm n} (hy : Γ ⊢[PRAAx] le (num 2) y)
    (hi : Γ ⊢[PRAAx] lt i (monus (succ y) (num 2))) :
    Γ ⊢[PRAAx] lt (num 2+i) (succ y) := by
  have width := eq_add_of_le (le_trans hy (le_succ_self y))
  have h := Common.add_le_add (le_refl (num 2)) hi
  have read : Γ ⊢[PRAAx] succ (num 2+i) ≐ num 2+succ i := by ipra_ring
  exact le_congr read.eqSymm width.eqSymm h

/-- The original higher part of each row is positive. -/
theorem comparator_higher_row_pos (m y p : PTm n) (hy : Γ ⊢[PRAAx] le (num 2) y) :
    Γ ⊢[PRAAx] le one (comparatorHigherRow m y p) := by
  apply prod_one_le_bounded
  simp only [comparatorRowData, Syn.shift, subst_pairT, PTm.subst_mul, PTm.subst_num,
    PTm.subst_monus, ConciseIPRA.PTm.subst_succ]
  refine .allI (.impI ?_)
  let Y := Syn.shift y
  let M := Syn.shift m
  let P := Syn.shift p
  let i : PTm (n+1) := var 0
  let Δ := lt i (monus (succ Y) (num 2)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (num 2+i) (succ Y) :=
    comparator_higher_exponent_lt (shift_two_le hy).wk Prf.hyp0
  have read := inst2_offB_pair (Γ := Δ) (offB comparatorScanBody) i (num 2) (comparatorRowData M Y P)
  exact le_congr (.eqRefl _) read.eqSymm (comparator_cell_pos M Y P (num 2+i) hi)

/-- The original higher-prime-power product is positive. -/
theorem comparator_higher_pos (m y : PTm n) (hy : Γ ⊢[PRAAx] le (num 2) y) :
    Γ ⊢[PRAAx] le one (comparatorHigher m y) := by
  apply prod_one_le_bounded
  simp only [shift_pairT]
  refine .allI (.impI ?_)
  exact le_congr (.eqRefl _) (comparator_higher_body_at _ _ _).eqSymm
    (comparator_higher_row_pos (Syn.shift m) (Syn.shift y) (var 0) (shift_two_le hy).wk)

/-- The actual compiled comparator is at least the shared first layer. -/
theorem comparator_ge_first_layer (m y : PTm n) (hy : Γ ⊢[PRAAx] le (num 2) y) :
    Γ ⊢[PRAAx] le (firstLayer' m y) (comparatorProduct (cutoffTable y) m (retainedCount y)) :=
  le_of_eq_mul_one_le (cutoff_comparator_split m y hy) (comparator_higher_pos m y hy)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerComparatorSplit
