import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.SourceIndexArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrimePowerComparator

/-!
# A finite natural product for the original source index

The factor at the level uses the product of four natural source data.
The other selected exponents use natural division of one common floor.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceIndexProduct

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open SourceIndexArithmetic (supportBit factor subst_factor)
open StandardArithmetic (eval_inst2 eval_add eval_succ eval_monus eval_mul eval_pw eval_quo eval_zero)
open StandardEuclideanReading (eval_eqb)
open StandardGaussianFiniteFolds (eval_numeral)
open PrimePowerComparator (eval_prodF)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exact half-loss exponent at the level. -/
def levelExponent (m f b dim : PTm k) : PTm k := m * f * b * dim

/-- At an exceptional prime, the exponent is a natural division. -/
def exponent (p N U E : PTm k) : PTm k :=
  eqb p N * E + monus one (eqb p N) * quo U p

ipra_subst exponent [subst_eqb, subst_ap2, PTm.subst_add, PTm.subst_mul]

private def slot (p N cutoff d q m U E : PTm k) : PTm k :=
  factor p N cutoff d q m (exponent p N U E)

ipra_subst slot [subst_factor, subst_exponent]

private def parameters (N cutoff d q m U E : PTm k) : PTm k :=
  pairT (pairT N cutoff) (pairT (pairT d q) (pairT m (pairT U E)))

private def slotBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let z := sndT y
  slot (var 0) (fstT x) (sndT x) (fstT (fstT y)) (sndT (fstT y))
    (fstT z) (fstT (sndT z)) (sndT (sndT z))

private theorem slot_body_at (p N cutoff d q m U E : PTm k) :
    Γ ⊢[PRAAx] inst2 slotBody p (parameters N cutoff d q m U E) ≐ slot p N cutoff d q m U E := by
  simp only [slotBody, parameters, inst2, subst_slot, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let X := pairT N cutoff
  let Y := pairT d q
  let Z := pairT U E
  let W := pairT m Z
  have l := fst_pair (Γ := Γ) X (pairT Y W)
  have r := snd_pair (Γ := Γ) X (pairT Y W)
  have y := r.fstE
  have w := r.sndE
  have z := w.sndE
  ipra_congr (slot (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl p, l.fstE, l.sndE, y.fstE, y.sndE, w.fstE, z.fstE, z.sndE]

/-- The product through positions strictly below `len`. -/
def scanProduct (N cutoff d q m U E len : PTm k) : PTm k :=
  ap2 (prodF slotBody) len (parameters N cutoff d q m U E)

/-- At every internal index, the object fold appends exactly its
masked original prime power with the computed exponent. -/
theorem scan_product_succ (N cutoff d q m U E len : PTm k) :
    Γ ⊢[PRAAx] scanProduct N cutoff d q m U E (succ len) ≐
      scanProduct N cutoff d q m U E len *
        factor len N cutoff d q m (exponent len N U E) := by
  exact (prod_succ_inst slotBody len (parameters N cutoff d q m U E)).eqTrans
    (congrMul (.eqRefl _) (slot_body_at len N cutoff d q m U E))

/-- The natural source index product, with a scan covering the cutoff
and the level. -/
def indexProduct (N cutoff d q m U E : PTm k) : PTm k :=
  scanProduct N cutoff d q m U E (succ N + cutoff)

/-- The four natural inputs are the factors of the exact level exponent. -/
theorem read_level_exponent (m f b dim : PTm k) (e : Fin k → ℕ) :
    termValue (levelExponent m f b dim) e =
      termValue m e * termValue f e * termValue b e * termValue dim e := by
  simp only [levelExponent, eval_mul]

/-- Read the computed exponent at each positive input. -/
theorem read_exponent (p N U E : PTm k) (e : Fin k → ℕ) (hp : 0 < termValue p e) :
    termValue (exponent p N U E) e =
      if termValue p e = termValue N e then termValue E e else termValue U e / termValue p e := by
  by_cases h : termValue p e = termValue N e <;>
    simp [exponent, eval_eqb, eval_quo _ _ _ hp, h]

/-- The mask and computed exponent give exactly the finite product over
the certified source support. -/
theorem read_index_product (N cutoff d q m U E : PTm k) (e : Fin k → ℕ) (S : Finset ℕ)
    (hCover : S ⊆ Finset.range (termValue N e + 1 + termValue cutoff e))
    (hPositive : ∀ p ∈ S, 0 < p)
    (hSupport : ∀ p < termValue N e + 1 + termValue cutoff e,
      termValue (supportBit (num p) N cutoff d q m) e = if p ∈ S then 1 else 0) :
    termValue (indexProduct N cutoff d q m U E) e =
      ∏ p ∈ S, p ^ (if p = termValue N e then termValue E e else termValue U e / p) := by
  unfold indexProduct scanProduct
  rw [eval_prodF, eval_add, eval_succ]
  have hFilter : (Finset.range (termValue N e + 1 + termValue cutoff e)).filter (· ∈ S) = S := by
    ext p
    exact ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2 ⟨hCover h, h⟩⟩
  rw [← hFilter, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  have hRead := (eval_inst2 slotBody (num p) (parameters N cutoff d q m U E) e).symm
  rw [eval_numeral] at hRead
  rw [hRead, StandardArithmetic.eval_eq e (slot_body_at (num p) N cutoff d q m U E)]
  rw [slot, factor, eval_pw, eval_mul, hSupport p (Finset.mem_range.1 hp)]
  by_cases h : p ∈ S
  · rw [if_pos h, Nat.one_mul, if_pos h,
      read_exponent _ _ _ _ e (by simpa only [eval_numeral] using hPositive p h), eval_numeral]
  · rw [if_neg h, Nat.zero_mul, if_neg h, Nat.pow_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceIndexProduct
