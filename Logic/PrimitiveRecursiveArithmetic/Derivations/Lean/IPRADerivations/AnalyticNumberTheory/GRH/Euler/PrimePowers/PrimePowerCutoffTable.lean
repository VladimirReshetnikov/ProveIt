import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrimePowerComparator
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.PrimeTest
import IPRADerivations.Foundations.FilteredProduct
import IPRADerivations.Foundations.BlockedProduct
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.BoundedSyntax

/-!
# The compiled cutoff table of prime powers

Scan the square of side y+1 in radix y+1. Keep the indices with a
prime base, positive exponent and power within the cutoff, and use
the base and power as the two product-comparator fields.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerCutoffTable

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.PTm (pred)
open LeanProofs.IPRA.Foundations
open BoundedSyntax (BFm formula bit bit_subst bit_cases bounded_reflection)
open MasterCertificate (entry sequence sequence_decode sequence_length)
open SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PrimePowerComparator (comparatorProduct progressionProducts comparator_product_eq_progression_products
  gcdFactor subst_gcdFactor gcdRow gcd_row_at)
open FilteredProduct (selectedProduct selectedBody selected_body_at maskedProduct selected_product_eq_masked)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def baseAt (y i : PTm n) : PTm n := quo i (succ y)
def exponentAt (y i : PTm n) : PTm n := rem i (succ y)
def powerAt (y i : PTm n) : PTm n := pw (baseAt y i) (exponentAt y i)

ipra_subst baseAt [quo, subst_ap2]
ipra_subst exponentAt [rem, subst_ap2]
ipra_subst powerAt [pw, subst_ap2, subst_baseAt, subst_exponentAt]

private def cutoffSyntax : BFm 2 :=
  .and (.le one (ap1 primeCode (baseAt (var 1) (var 0))))
    (.and (.le one (exponentAt (var 1) (var 0))) (.le (powerAt (var 1) (var 0)) (var 1)))

private def keepBody : PTm 2 := bit cutoffSyntax var

private theorem keep_at (y i : PTm n) :
    inst2 keepBody i y = bit cutoffSyntax ![i,y] := by
  simp only [keepBody, inst2, bit_subst, Syn.subst_var]

private theorem keep_iff (y i : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (inst2 keepBody i y ≐ one)
      (le one (ap1 primeCode (baseAt y i)) ⋏ (le one (exponentAt y i) ⋏ le (powerAt y i) y)) := by
  rw [keep_at]
  simpa only [cutoffSyntax, formula, BFm.le, le, Fm.subst_and, Fm.subst_eq, LeanProofs.IPRA.PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_ap1, subst_baseAt, subst_exponentAt,
    subst_powerAt, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    using bounded_reflection (Γ := Γ) cutoffSyntax ![i,y]

def scanBound (y : PTm n) : PTm n := succ y * succ y
def retainedCount (y : PTm n) : PTm n := FilteredEnumerationCode.count keepBody (scanBound y) y
def retainedIndices (y : PTm n) : PTm n := FilteredEnumerationCode.list keepBody (scanBound y) y

def row (y i : PTm n) : PTm n := pairT (baseAt y i) (powerAt y i)
ipra_subst row [subst_pairT, subst_baseAt, subst_powerAt]

private def rowBody : PTm 2 := row (fstT (var 1)) (entry (sndT (var 1)) (var 0))

/-- The compiled list of exact base-power pairs at the cutoff. -/
def cutoffTable (y : PTm n) : PTm n :=
  sequence rowBody (retainedCount y) (pairT y (retainedIndices y))

/-- The table has one slot for every retained index. -/
theorem cutoff_table_length (y : PTm n) : Γ ⊢[PRAAx] length (cutoffTable y) ≐ retainedCount y :=
  sequence_length _ _ _

/-- At a live index the two stored fields are the original pair. -/
theorem cutoff_table_row (y j : PTm n) (hj : Γ ⊢[PRAAx] lt j (retainedCount y)) :
    Γ ⊢[PRAAx] entry (cutoffTable y) j ≐ row y (entry (retainedIndices y) j) := by
  refine (sequence_decode rowBody (x := pairT y (retainedIndices y)) hj).eqTrans ?_
  simp only [rowBody, inst2, subst_row, subst_fstT, subst_sndT, MasterCertificate.subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (row (var 0) (entry (var 1) (var 2)) : PTm 3)
    with [fst_pair y (retainedIndices y), snd_pair y (retainedIndices y), .eqRefl j]

/-- Every live row has a prime base, positive exponent and power within the cutoff. -/
theorem cutoff_retained (y j : PTm n) (hj : Γ ⊢[PRAAx] lt j (retainedCount y)) :
    let i := entry (retainedIndices y) j
    Γ ⊢[PRAAx] Primes.prime (baseAt y i) ⋏ (le one (exponentAt y i) ⋏ le (powerAt y i) y) := by
  let i := entry (retainedIndices y) j
  have h := FilteredEnumerationCode.entry_valid keepBody (scanBound y) y j hj
  have hz : Γ ⊢[PRAAx] neg (bit cutoffSyntax ![i,y] ≐ zero) := by
    simpa only [i, retainedIndices, keep_at] using h
  have on : Γ ⊢[PRAAx] inst2 keepBody i y ≐ one := by
    rw [keep_at]
    exact .orE (BoundedSyntax.bit_cases cutoffSyntax ![i,y]) (.botE _ (.impE hz.wk Prf.hyp0)) Prf.hyp0
  have valid := (keep_iff y i).iffMp on
  exact .andI (prime_of_test valid.andE₁) valid.andE₂

/-- The original scan indices are strictly increasing. -/
theorem cutoff_indices_increasing (y i j : PTm n)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (retainedCount y)) :
    Γ ⊢[PRAAx] lt (entry (retainedIndices y) i) (entry (retainedIndices y) j) :=
  FilteredEnumerationCode.increasing keepBody (scanBound y) y i j hij hj

/-- The rank of the candidate in the original bounded enumeration. -/
def retainedPosition (y i : PTm n) : PTm n := FilteredEnumeration.rank keepBody i y

ipra_subst retainedPosition [FilteredEnumeration.rank,subst_ap2]

/-- Every live original cutoff ordinal is the rank of its own candidate code. -/
theorem cutoff_position_of_entry (y j : PTm n) (hj : Γ ⊢[PRAAx] lt j (retainedCount y)) :
    Γ ⊢[PRAAx] retainedPosition y (entry (retainedIndices y) j) ≐ j := by
  have read : Γ ⊢[PRAAx] entry (retainedIndices y) j ≐ FilteredEnumeration.sel keepBody j (scanBound y) y :=
    FilteredEnumerationCode.list_lookup keepBody (scanBound y) y j hj
  have r := (FilteredEnumeration.sel_spec keepBody hj).andE₂.andE₂
  have e : Γ ⊢[PRAAx] retainedPosition y (entry (retainedIndices y) j) ≐
      retainedPosition y (FilteredEnumeration.sel keepBody j (scanBound y) y) := by
    ipra_congr (retainedPosition (var 0) (var 1) : PTm 2) with [.eqRefl y,read] using [subst_retainedPosition]
  exact e.eqTrans r

theorem cutoff_index_listed (y i : PTm n) (hi : Γ ⊢[PRAAx] lt i (scanBound y))
    (hp : Γ ⊢[PRAAx] Primes.prime (baseAt y i)) (hk : Γ ⊢[PRAAx] le one (exponentAt y i))
    (hh : Γ ⊢[PRAAx] le (powerAt y i) y) :
    Γ ⊢[PRAAx] lt (retainedPosition y i) (retainedCount y) ⋏
      entry (retainedIndices y) (retainedPosition y i) ≐ i := by
  have on := (keep_iff y i).iffMpr (.andI (one_le_of_eq_one (test_of_prime hp)) (.andI hk hh))
  have no : Γ ⊢[PRAAx] neg (inst2 keepBody i y ≐ zero) :=
    .impI (BoundedReflection.one_ne_zero _ (on.wk.eqSymm.eqTrans Prf.hyp0))
  exact FilteredEnumerationCode.listed keepBody (scanBound y) y i hi no

/-- Every accepted candidate within the square occurs in the compiled table. -/
theorem cutoff_lists_candidate (y i : PTm n) (hi : Γ ⊢[PRAAx] lt i (scanBound y))
    (hp : Γ ⊢[PRAAx] Primes.prime (baseAt y i)) (hk : Γ ⊢[PRAAx] le one (exponentAt y i))
    (hh : Γ ⊢[PRAAx] le (powerAt y i) y) :
    Γ ⊢[PRAAx] lt (retainedPosition y i) (retainedCount y) ⋏
      entry (cutoffTable y) (retainedPosition y i) ≐ row y i := by
  have atIndex := cutoff_index_listed y i hi hp hk hh
  have same := cutoff_table_row y (retainedPosition y i) atIndex.andE₁
  exact .andI atIndex.andE₁ (same.eqTrans (by
    ipra_congr (row (var 0) (var 1) : PTm 2) with [.eqRefl y, atIndex.andE₂]))

/-- The original divisor progression decomposition on the actual
computed cutoff in iPRA. -/
theorem compiled_cutoff_divisor_product (m y : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] comparatorProduct (cutoffTable y) m (retainedCount y) ≐
      progressionProducts (cutoffTable y) m (retainedCount y) :=
  comparator_product_eq_progression_products _ _ _ hm

private def factorBody : PTm 2 :=
  gcdFactor (baseAt (fstT (var 1)) (var 0)) (powerAt (fstT (var 1)) (var 0)) (sndT (var 1))

private theorem factor_body_at (i y m : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody i (pairT y m) ≐ gcdFactor (baseAt y i) (powerAt y i) m := by
  simp only [factorBody, inst2, subst_gcdFactor, subst_baseAt, subst_powerAt, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (gcdFactor (baseAt (var 0) (var 1)) (powerAt (var 0) (var 1)) (var 2) : PTm 3)
    with [fst_pair y m, .eqRefl i, snd_pair y m]

ipra_subst scanBound
ipra_subst retainedCount [subst_scanBound, FilteredEnumerationCode.subst_count]
ipra_subst retainedIndices [subst_scanBound, FilteredEnumerationCode.subst_list]
ipra_subst cutoffTable [MasterCertificate.subst_sequence, subst_pairT, subst_retainedCount, subst_retainedIndices]

private theorem shift_scan (y : PTm n) : Syn.shift (scanBound y) = scanBound (Syn.shift y) :=
  subst_scanBound _ _

theorem shift_retainedCount (y : PTm n) :
    Syn.shift (retainedCount y) = retainedCount (Syn.shift y) :=
  subst_retainedCount _ _

theorem shift_cutoffTable (y : PTm n) :
    Syn.shift (cutoffTable y) = cutoffTable (Syn.shift y) :=
  subst_cutoffTable _ _

/-- Scan every radix address and multiply insertions accepted by the original filter. -/
def scannedComparator (m y : PTm n) : PTm n :=
  maskedProduct keepBody factorBody (scanBound y) y (pairT y m)

/-- The actual stored-table comparator agrees inside iPRA with the direct
product over its bounded radix scan. -/
theorem cutoff_comparator_eq_scanned (m y : PTm n) :
    Γ ⊢[PRAAx] comparatorProduct (cutoffTable y) m (retainedCount y) ≐ scannedComparator m y := by
  have selected : Γ ⊢[PRAAx] comparatorProduct (cutoffTable y) m (retainedCount y) ≐
      selectedProduct keepBody factorBody (scanBound y) y (pairT y m) := by
    apply prod_congr_bounded
    simp only [shift_retainedCount, shift_pairT, shift_cutoffTable, shift_scan]
    refine .allI (.impI ?_)
    let Y := Syn.shift y
    let M := Syn.shift m
    let j : PTm (n+1) := var 0
    let Δ := lt j (retainedCount Y) :: Γ.map Fm.shift
    let i := entry (retainedIndices Y) j
    let s := FilteredEnumeration.sel keepBody j (scanBound Y) Y
    have hr : Δ ⊢[PRAAx] lt j (retainedCount Y) := Prf.hyp0
    have index : Δ ⊢[PRAAx] i ≐ s := FilteredEnumerationCode.list_lookup keepBody (scanBound Y) Y j hr
    have readRow := cutoff_table_row Y j hr
    have fields := congrInst2 (gcdFactor (fstT (var 0)) (sndT (var 0)) (var 1)) readRow (.eqRefl M)
    have reduce : Δ ⊢[PRAAx] gcdFactor (fstT (row Y i)) (sndT (row Y i)) M ≐
        gcdFactor (baseAt Y s) (powerAt Y s) M := by
      dsimp only [row]
      ipra_congr (gcdFactor (var 0) (var 1) (var 2) : PTm 3) with [
        (fst_pair (baseAt Y i) (powerAt Y i)).eqTrans
          (show Δ ⊢[PRAAx] baseAt Y i ≐ baseAt Y s from by
            ipra_congr (baseAt (var 0) (var 1) : PTm 2) with [.eqRefl Y, index]),
        (snd_pair (baseAt Y i) (powerAt Y i)).eqTrans
          (show Δ ⊢[PRAAx] powerAt Y i ≐ powerAt Y s from by
            ipra_congr (powerAt (var 0) (var 1) : PTm 2) with [.eqRefl Y, index]),
        .eqRefl M]
    refine (gcd_row_at j (cutoffTable Y) M).eqTrans ?_
    have move : Δ ⊢[PRAAx] gcdFactor (fstT (entry (cutoffTable Y) j)) (sndT (entry (cutoffTable Y) j)) M ≐
        gcdFactor (fstT (row Y i)) (sndT (row Y i)) M := by
      simpa only [inst2, subst_gcdFactor, subst_fstT, subst_sndT, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one] using fields
    exact move.eqTrans (reduce.eqTrans (((selected_body_at keepBody factorBody j (scanBound Y) Y (pairT Y M)).eqTrans
      (factor_body_at s Y M)).eqSymm))
  exact selected.eqTrans (selected_product_eq_masked keepBody factorBody (scanBound y) y (pairT y m))


/-- The original masked body, indexed by a flat radix address. -/
abbrev comparatorScanBody : PTm 2 := FilteredProduct.maskedBody keepBody factorBody

/-- Row factors for the original comparator with one row per base. -/
abbrev comparatorBaseBody : PTm 2 := BlockedProduct.blockBody comparatorScanBody

/-- Group the direct comparator scan into consecutive blocks of fixed
base. The inner coordinate then ranges over the original exponents. -/
theorem cutoff_comparator_eq_blocks (m y : PTm n) :
    Γ ⊢[PRAAx] comparatorProduct (cutoffTable y) m (retainedCount y) ≐
      ap2 (prodF comparatorBaseBody) (succ y) (pairT (succ y) (pairT y (pairT y m))) :=
  (cutoff_comparator_eq_scanned m y).eqTrans
    (BlockedProduct.flat_product_eq_blocks comparatorScanBody (succ y) (succ y) (pairT y (pairT y m)))

/-- Read a single original masked factor at the encoded base and
exponent. The original predicate is retained, and the selected factor
uses the actual base and prime power. -/
theorem comparator_block_cell (m y p j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ y)) :
    let a := p*succ y+j
    let s := sg (inst2 keepBody a y)
    Γ ⊢[PRAAx] inst2 (offB comparatorScanBody) j
      (pairT (p*succ y) (pairT y (pairT y m))) ≐
        s*gcdFactor p (pw p j) m + monus one s := by
  let a := p*succ y+j
  let s := sg (inst2 keepBody a y)
  have hy : Γ ⊢[PRAAx] succ y ≐ succ (pred (succ y)) :=
    congrSucc (pred_succ y).eqSymm
  have hp : Γ ⊢[PRAAx] baseAt y a ≐ p := FiniteSetExponential.pair_fst hy hj
  have hk : Γ ⊢[PRAAx] exponentAt y a ≐ j := FiniteSetExponential.pair_snd hy hj
  have e : Γ ⊢[PRAAx] powerAt y a ≐ pw p j := congrAp2 powF hk hp
  have fac : Γ ⊢[PRAAx] gcdFactor (baseAt y a) (powerAt y a) m ≐ gcdFactor p (pw p j) m := by
    ipra_congr (gcdFactor (var 0) (var 1) (var 2) : PTm 3) with [hp,e,.eqRefl m]
  exact (inst2_offB_pair comparatorScanBody j (p*succ y) (pairT y (pairT y m))).eqTrans
    ((FilteredProduct.masked_factor_at keepBody factorBody a y (pairT y m)).eqTrans
      (congrAdd (congrMul (.eqRefl s) ((factor_body_at a y m).eqTrans fac)) (.eqRefl _)))


/-- The factor at exponent `j` in the block for base `p`. -/
abbrev comparatorCell (m y p j : PTm n) : PTm n :=
  inst2 (offB comparatorScanBody) j (pairT (p*succ y) (pairT y (pairT y m)))

private theorem encoded_keep_iff (y p j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ y)) :
    Γ ⊢[PRAAx] Fm.iff (inst2 keepBody (p*succ y+j) y ≐ one)
      (le one (ap1 primeCode p) ⋏ (le one j ⋏ le (pw p j) y)) := by
  have hy : Γ ⊢[PRAAx] succ y ≐ succ (pred (succ y)) := congrSucc (pred_succ y).eqSymm
  have hp : Γ ⊢[PRAAx] baseAt y (p*succ y+j) ≐ p := FiniteSetExponential.pair_fst hy hj
  have hk : Γ ⊢[PRAAx] exponentAt y (p*succ y+j) ≐ j := FiniteSetExponential.pair_snd hy hj
  have ha : Γ ⊢[PRAAx] powerAt y (p*succ y+j) ≐ pw p j := congrAp2 powF hk hp
  have hprime := congrAp1 primeCode hp
  have read := keep_iff (Γ := Γ) y (p*succ y+j)
  refine .iffI (.impI ?_) (.impI ?_)
  · have h := read.wk.iffMp Prf.hyp0
    exact .andI (le_congr (.eqRefl _) hprime.wk h.andE₁)
      (.andI (le_congr (.eqRefl _) hk.wk h.andE₂.andE₁) (le_congr ha.wk (.eqRefl _) h.andE₂.andE₂))
  · exact read.wk.iffMpr (.andI (le_congr (.eqRefl _) hprime.wk.eqSymm Prf.hyp0.andE₁)
      (.andI (le_congr (.eqRefl _) hk.wk.eqSymm Prf.hyp0.andE₂.andE₁)
        (le_congr ha.wk.eqSymm (.eqRefl _) Prf.hyp0.andE₂.andE₂)))

/-- The original comparator cell either contributes its checked gcd
factor or is masked to one by the original prime-power test. -/
theorem comparator_cell_cases (m y p j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ y)) :
    let valid := le one (ap1 primeCode p) ⋏ (le one j ⋏ le (pw p j) y)
    Γ ⊢[PRAAx] (valid ⋏ (comparatorCell m y p j ≐ gcdFactor p (pw p j) m)) ⋎
      (neg valid ⋏ (comparatorCell m y p j ≐ one)) := by
  let a := p*succ y+j
  let valid := le one (ap1 primeCode p) ⋏ (le one j ⋏ le (pw p j) y)
  have cases : Γ ⊢[PRAAx] (inst2 keepBody a y ≐ zero) ⋎ (inst2 keepBody a y ≐ one) := by
    rw [keep_at]
    exact BoundedSyntax.bit_cases cutoffSyntax ![a,y]
  have read := comparator_block_cell m y p j hj
  have select := encoded_keep_iff y p j hj
  refine .orE cases ?_ ?_
  · have reject : (inst2 keepBody a y ≐ zero) :: Γ ⊢[PRAAx] neg valid :=
      .impI (BoundedReflection.one_ne_zero Fm.bot ((select.wk.wk.iffMpr Prf.hyp0).eqSymm.eqTrans Prf.hyp1))
    have z := (Common.congrSg (Prf.hyp0 (Γ := Γ) (φ := inst2 keepBody a y ≐ zero))).eqTrans sg_zero
    have e := (congrAdd (congrMul z (.eqRefl (gcdFactor p (pw p j) m)))
      (congrMonus (.eqRefl one) z)).eqTrans
        ((congrAdd (zero_mul _) (monus_zero _)).eqTrans (zero_add _))
    exact .orI₂ (.andI reject (read.wk.eqTrans e))
  · have s := (Common.congrSg (Prf.hyp0 (Γ := Γ) (φ := inst2 keepBody a y ≐ one))).eqTrans (sg_succ zero)
    have e := (congrAdd (congrMul s (.eqRefl (gcdFactor p (pw p j) m)))
      (congrMonus (.eqRefl one) s)).eqTrans
        ((congrAdd (one_mul _) (monus_self _)).eqTrans (add_zero _))
    exact .orI₁ (.andI (select.wk.iffMp Prf.hyp0) (read.wk.eqTrans e))


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerCutoffTable
