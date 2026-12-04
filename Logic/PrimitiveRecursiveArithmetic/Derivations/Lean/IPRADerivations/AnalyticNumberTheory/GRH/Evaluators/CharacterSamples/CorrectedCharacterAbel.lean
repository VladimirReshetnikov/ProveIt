import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharacterMeanZeroTable
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootWrappedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianAbelVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianPeriodicSums

/-!
# Abel bounds for the exact corrected retained-character table

The character body is the periodic reader of the mean-zero table, with
the actual offset used by the weighted evaluator. An aligned whole-period
window has zero Abel boundary and every prefix has a common radius bound.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CorrectedCharacterAbel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CharacterMeanZeroTable (rowBody row_body_at correctedTable subst_correctedTable
  correctedCycleSum corrected_cycle_zero correctedTable_entry_bounded)
open CharacterRootWrappedProduct (root_sample_bounded)
open ComplexQuarticAbel (productBody)
open GaussianAbelVariation (prefixRadius weightDifference zero_boundary_bound)
open GaussianPeriodicSums (periodicBody periodicWindow rowRadius subst_rowRadius row_radius_at
  aligned_window_zero window_bound)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (valueRow valueTable valueTable_entry subst_valueTable)
open RetainedCharacterCycle (cycleSum)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual value row multiplies a root observation by a zero-one mask. -/
theorem original_entry_bound (C q h p i : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hi : Γ ⊢[PRAAx] lt i q) (hdigit : Γ ⊢[PRAAx] le (monus (entry C i) one) h) :
    Γ ⊢[PRAAx] bounded (entry (valueTable C q h p) i) (pw (num 3) (num 8)) one := by
  let m := monus one (eqb (entry C i) zero)
  have hm : Γ ⊢[PRAAx] bounded (naturalPoint m) one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono_one (Common.monus_le_self _ _)
      (CharacterPiRadius.natural_point_bounded m)
  exact bound_congr (valueTable_entry C q h p i hi).eqSymm (one_mul _) (one_mul _)
    (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) hm
      (root_sample_bounded p h (monus (entry C i) one) hh hdigit))

private theorem retained_order_positive (q a : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] lt a (count q)) :
    Γ ⊢[PRAAx] le one (fstT (entry (block q) a)) := by
  have h := AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq)
  have he := (congrFst (GeneratedExponentTables.block_entry q a ha)).eqTrans (fst_pair _ _)
  exact le_congr (.eqRefl _) he.eqSymm (Common.one_le_of_pos h)

theorem retained_original_radius (q a p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] lt a (count q)) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] rowRadius rowBody q (valueTable (sndT T) q (fstT T) p)
      (pw (num 3) (num 8)) one := by
  dsimp only
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
  let qs := Syn.shift q
  let ks := Syn.shift a
  let ps := Syn.shift p
  let T := entry (block qs) ks
  have hqs : Δ ⊢[PRAAx] le one qs := (Order.shift_one_le hq).wk
  have has : Δ ⊢[PRAAx] lt ks (count qs) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_lt, GeneratedExponentTables.subst_count, qs, ks] using ha.shift.wk
  have hd : Δ ⊢[PRAAx] le (monus (entry (sndT T) (var 0)) one) (fstT T) :=
    le_of_lt (RetainedCharacterCycle.packet_exponent_lt qs ks (var 0)
      (Common.pos_of_one_le hqs) has Prf.hyp0)
  simpa only [Δ, qs, ks, ps, T, Syn.shift, subst_valueTable, subst_entry, subst_fstT, subst_sndT,
    GeneratedExponentTables.subst_block, row_body_at, subst_ap2, PTm.subst_num, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
    (original_entry_bound (sndT T) qs (fstT T) ps (var 0) (retained_order_positive qs ks hqs has)
      Prf.hyp0 hd)

theorem corrected_radius (C q h p R A D : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D)
    (hRows : Γ ⊢[PRAAx] rowRadius rowBody q (valueTable C q h p) R one)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h p) (q*A) D) :
    Γ ⊢[PRAAx] rowRadius rowBody q (correctedTable C q h p) (R+one) one := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
  let s (t : PTm n) := Syn.shift t
  have hAs : Δ ⊢[PRAAx] le (s A) (s D) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_le, s] using hA.shift.wk
  have hRs : Δ ⊢[PRAAx] rowRadius rowBody (s q) (valueTable (s C) (s q) (s h) (s p)) (s R) one := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_rowRadius, subst_valueTable, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, s] using hRows.shift.wk
  have hCs : Δ ⊢[PRAAx] bounded (cycleSum (s C) (s q) (s h) (s p)) (s q*s A) (s D) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_bounded, cycleSum, subst_sum, subst_valueTable,
      PTm.subst_mul, s] using hCycle.shift.wk
  have hrow := row_radius_at rowBody _ _ _ _ _ hRs Prf.hyp0
  rw [row_body_at] at hrow
  simpa only [Δ, Syn.shift, subst_correctedTable, row_body_at, PTm.subst_add, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, s] using
    correctedTable_entry_bounded (s C) (s q) (s h) (s p) (var 0) (s R) (s A) (s D)
      (Order.shift_one_le hq).wk (Order.shift_one_le hD).wk Prf.hyp0 hAs hrow hCs

/-- The open evaluator body uses the offset supplied in its numerical datum. -/
def correctedBody : PTm 2 := offB (periodicBody rowBody)

def data (start C q h p : PTm n) : PTm n := pairT start (pairT q (correctedTable C q h p))

ipra_subst data [subst_correctedTable]

/-- The exact corrected table has the same prefix bound on every window. -/
theorem corrected_prefix_radius (start N C q h p R A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D)
    (hRows : Γ ⊢[PRAAx] rowRadius rowBody q (valueTable C q h p) R one)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h p) (q*A) D) :
    Γ ⊢[PRAAx] prefixRadius correctedBody N (data start C q h p) (two*(q*(R+one))) one := by
  have hc := corrected_radius C q h p R A D hq hD hA hRows hCycle
  have hz := corrected_cycle_zero C q h p hq
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let s (t : PTm n) := Syn.shift t
  let T := correctedTable (s C) (s q) (s h) (s p)
  have hrs : Δ ⊢[PRAAx] rowRadius rowBody (s q) T (s R+one) one := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_rowRadius, subst_correctedTable, PTm.subst_add, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, T, s] using hc.shift.wk
  have hzs : Δ ⊢[PRAAx] sum rowBody (s q) T ≐ GaussianRationalHorner.qzero := by
    simpa only [Δ, Fm.shift, Syn.shift, correctedCycleSum, Fm.subst_eq, subst_sum,
      subst_correctedTable, GaussianRationalHorner.subst_qzero, T, s] using hz.shift.wk
  simpa only [Δ, Syn.shift, subst_data, subst_pairT, subst_correctedTable, PTm.subst_add, PTm.subst_mul, two, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, correctedBody, data,
    periodicWindow, T, s] using window_bound rowBody (s start) (succ (var 0)) (s q)
      T (s R+one) one (Order.shift_one_le hq).wk (le_refl one) hzs hrs

/-- The actual corrected weighted fold on aligned complete periods. -/
theorem corrected_window_abel (g v : PTm 2) (C q h p K L R A D y B E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D)
    (hE : Γ ⊢[PRAAx] le one E)
    (hRows : Γ ⊢[PRAAx] rowRadius rowBody q (valueTable C q h p) R one)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h p) (q*A) D)
    (hDrops : Γ ⊢[PRAAx] ComplexQuarticShellTail.monotoneDropRows (weightDifference g) v
      (q*L) (data (q*K) C q h p) y one B E) :
    let cap := two*(q*(R+one))
    Γ ⊢[PRAAx] bounded (sum (productBody correctedBody g) (q*L) (data (q*K) C q h p))
      (cap*monus (inst2 v zero y) (inst2 v (q*L) y)+(q*L)*(cap*B)) E := by
  dsimp only
  have hz := aligned_window_zero rowBody K L q (correctedTable C q h p) hq
    (corrected_cycle_zero C q h p hq)
  exact bound_congr (.eqRefl _) (.eqRefl _) (one_mul E)
    (zero_boundary_bound correctedBody g v _ _ y _ one B E (le_refl one) hE hz
      (corrected_prefix_radius (q*K) (q*L) C q h p R A D hq hD hA hRows hCycle) hDrops)

/-- The exact retained packet provides the original row cap at every
precision. The only sampler error premise is the full-cycle bound. -/
theorem retained_corrected_window_abel (g v : PTm 2) (q a p K L A D y B E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D) (hE : Γ ⊢[PRAAx] le one E)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum (sndT (entry (block q) a)) q
      (fstT (entry (block q) a)) p) (q*A) D)
    (hDrops : Γ ⊢[PRAAx] ComplexQuarticShellTail.monotoneDropRows (weightDifference g) v
      (q*L) (data (q*K) (sndT (entry (block q) a)) q (fstT (entry (block q) a)) p) y one B E) :
    let T := entry (block q) a
    let cap := two*(q*(pw (num 3) (num 8)+one))
    Γ ⊢[PRAAx] bounded (sum (productBody correctedBody g) (q*L) (data (q*K) (sndT T) q (fstT T) p))
      (cap*monus (inst2 v zero y) (inst2 v (q*L) y)+(q*L)*(cap*B)) E :=
  corrected_window_abel g v (sndT (entry (block q) a)) q (fstT (entry (block q) a)) p
    K L (pw (num 3) (num 8)) A D y B E hq hD hA hE (retained_original_radius q a p hq ha) hCycle hDrops

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CorrectedCharacterAbel
