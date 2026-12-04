import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSupportMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSpanMass
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalSpanRankBound

/-!
# The mask of rows in the span of a terminal prefix

The packed mask retains exactly the rows rejected by the compiled extension
test. Its omitted rows therefore give the exact summand tested by the
weighted extension calculation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowRejectedMask

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianSuperellipticSubspaceFromSpan (hasCoefficients subst_hasCoefficients)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qzero_canonical)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr recode_eq)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (zeroVector)
open LeanProofs.IPRA.Analysis.GaussianRationalSpanRankBound (rank_le_spanning_rows)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.BoundedFormulas (not_of_zero not_of_one)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowMinor (rowSelectionTable subst_rowSelectionTable)
open TerminalRowSpanWeight (validityData)
open TerminalRowSpanExtension (rowExtensionBit subst_rowExtensionBit row_extension_bit_cases
  row_extension_rejected_iff_member zero_vector_has_coefficients)
open TerminalRowSpanMass (extensionRowMass row_sum_le_extension_mass)
open TerminalRowSupportMinimum (retained packMask subst_packMask binaryDigits pack_mask_bound
  pack_mask_at maskedRows subst_maskedRows masked_rows_shape masked_row_retained masked_row_omitted
  retained_cases zeroRow subst_zeroRow zero_row_at eligible omittedBody omittedWeight omitted_body_at
  omega omega_le_omitted winner winner_correct)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rejectionData (A P R N : PTm n) : PTm n :=
  pairT A (pairT P (pairT R N))

ipra_subst rejectionData [subst_pairT]

private def rejectionBody : PTm 2 :=
  monus one (rowExtensionBit (fstT (var 1)) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0))

private theorem rejection_body_at (A P R N i : PTm n) :
    Γ ⊢[PRAAx] inst2 rejectionBody i (rejectionData A P R N) ≐ monus one (rowExtensionBit A P R N i) := by
  simp only [rejectionBody, inst2, PTm.subst_monus, subst_rowExtensionBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  let d := rejectionData A P R N
  have first : Γ ⊢[PRAAx] fstT d ≐ A := fst_pair _ _
  have rest : Γ ⊢[PRAAx] sndT d ≐ pairT P (pairT R N) := snd_pair _ _
  have tail := (congrSnd rest).eqTrans (snd_pair P (pairT R N))
  refine congrMonus (.eqRefl _) ?_
  ipra_congr (rowExtensionBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [first, (congrFst rest).eqTrans (fst_pair _ _), (congrFst tail).eqTrans (fst_pair _ _),
      (congrSnd tail).eqTrans (snd_pair _ _), .eqRefl i] using [subst_rowExtensionBit]

private theorem rejection_digits (A P b R N : PTm n) :
    Γ ⊢[PRAAx] binaryDigits rejectionBody b (rejectionData A P R N) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift, subst_rejectionData]
  exact lt_congr (rejection_body_at _ _ _ _ _).eqSymm (.eqRefl _)
    (Order.lt_succ_of_le (Common.monus_le_self _ _))

/-- Rows in the prefix span are encoded by one digits, over precisely `b` rows. -/
def rejectedMask (A P b R N : PTm n) : PTm n :=
  packMask rejectionBody b (rejectionData A P R N)

ipra_subst rejectedMask [subst_packMask, subst_rejectionData]

/-- The mask belongs to the finite search space of the support minimum. -/
theorem rejected_mask_bound (A P b R N : PTm n) :
    Γ ⊢[PRAAx] lt (rejectedMask A P b R N) (pw (succ one) b) :=
  pack_mask_bound _ _ _ (rejection_digits A P b R N)

/-- The actual bit is the complement of the compiled extension predicate. -/
theorem rejected_mask_at (A P b R N i : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] retained (rejectedMask A P b R N) i ≐ monus one (rowExtensionBit A P R N i) :=
  (pack_mask_at _ _ _ _ (rejection_digits A P b R N) hi).eqTrans (rejection_body_at _ _ _ _ _)

/-- At each bounded index, retention is equivalent to actual prefix-span membership. -/
theorem rejected_mask_retained_iff_member (A P b R N i : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] Fm.iff (retained (rejectedMask A P b R N) i ≐ one)
      (hasCoefficients (rowSelectionTable A P R N) R N (entry A i)) := by
  let e := rowExtensionBit A P R N i
  have read := rejected_mask_at A P b R N i hi
  have rule := row_extension_rejected_iff_member (Γ := Γ) A P R N i
  refine .andI (.impI ?_) (.impI ?_)
  · refine rule.wk.iffMp (.orE (row_extension_bit_cases A P R N i) Prf.hyp0 ?_)
    have on : (e ≐ one) :: (retained (rejectedMask A P b R N) i ≐ one) :: Γ ⊢[PRAAx] e ≐ one := Prf.hyp0
    exact one_ne_zero _ (Prf.hyp1.eqSymm.eqTrans (read.wk.wk.eqTrans (not_of_one on)))
  · exact read.wk.eqTrans (not_of_zero (rule.wk.iffMpr Prf.hyp0))

private theorem member_row_congr (T R N : PTm n) {v v' : PTm n}
    (he : Γ ⊢[PRAAx] v ≐ v') (h : Γ ⊢[PRAAx] hasCoefficients T R N v) :
    Γ ⊢[PRAAx] hasCoefficients T R N v' := by
  let body : Fm PTm 4 := hasCoefficients (var 0) (var 1) (var 2) (var 3)
  have src : Γ ⊢[PRAAx] body.subst ![T, R, N, v] := by simpa [body] using h
  have dst := Prf.eqSubst body ![T, R, N, v] ![T, R, N, v']
    (fun j => by fin_cases j <;> first | exact .eqRefl _ | exact he) src
  simpa [body] using dst

/-- A retained row of the actual padded mask belongs to the selected span. -/
theorem rejected_mask_retained_row_member (A P b R N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i b) (h : Γ ⊢[PRAAx] retained (rejectedMask A P b R N) i ≐ one) :
    Γ ⊢[PRAAx] hasCoefficients (rowSelectionTable A P R N) R N
      (entry (maskedRows A b N (rejectedMask A P b R N)) i) := by
  have hm := (rejected_mask_retained_iff_member A P b R N i hi).iffMp h
  have he := masked_row_retained A b N (rejectedMask A P b R N) i hi h
  exact member_row_congr _ _ _ he.eqSymm hm

private theorem canonical_zero_vector (N : PTm n) : Γ ⊢[PRAAx] zeroVector (zeroRow N) N := by
  refine .allI (.impI ?_)
  simp only [Syn.shift, subst_zeroRow]
  exact (recode_congr (zero_row_at (Syn.shift N) (var 0) Prf.hyp0)).eqTrans
    (recode_eq qzero qzero_canonical)

/-- All rows of the zero-padded mask lie in the prefix span. -/
theorem rejected_mask_rows_member (A P b R N : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift b) ⟶
      hasCoefficients (Syn.shift (rowSelectionTable A P R N)) (Syn.shift R) (Syn.shift N)
        (entry (Syn.shift (maskedRows A b N (rejectedMask A P b R N))) (var 0))) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift, subst_rejectedMask, subst_maskedRows, subst_rowSelectionTable]
  let Δ := lt (var 0) (Syn.shift b) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let P' := Syn.shift P
  let b' := Syn.shift b
  let R' := Syn.shift R
  let N' := Syn.shift N
  let m := rejectedMask A' P' b' R' N'
  let i : PTm (n + 1) := var 0
  let T := rowSelectionTable A' P' R' N'
  have hi : Δ ⊢[PRAAx] lt i b' := Prf.hyp0
  refine .orE (retained_cases m i) ?_ (rejected_mask_retained_row_member A' P' b' R' N' i hi.wk Prf.hyp0)
  have he := masked_row_omitted A' b' N' m i hi.wk Prf.hyp0
  have hz := zero_vector_has_coefficients (Γ := Δ) T R' N' (zeroRow N') (canonical_zero_vector N')
  exact member_row_congr T R' N' he.eqSymm hz.wk

/-- The padded support mask has rank at most the number of prefix rows. -/
theorem rejected_mask_eligible (A P b R N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N) (hR : Γ ⊢[PRAAx] le R N) :
    Γ ⊢[PRAAx] eligible A b N (monus N R) (rejectedMask A P b R N) := by
  let m := rejectedMask A P b R N
  let T := rowSelectionTable A P R N
  have rankBound := rank_le_spanning_rows (maskedRows A b N m) T b R N
    (masked_rows_shape A b N m hA) (rejected_mask_rows_member A P b R N)
  exact le_congr (.eqRefl _) (Common.monus_monus_of_le hR).eqSymm rankBound

/-- For every codimension at most the width, the computed minimum has a literal attaining mask. -/
theorem omega_attained (w : PTm 2) (A b N q x : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N) (hq : Γ ⊢[PRAAx] le q N) :
    Γ ⊢[PRAAx] lt (winner w A b N q x) (pw (succ one) b) ⋏
      (eligible A b N q (winner w A b N q x) ⋏
        (omittedWeight w b x (winner w A b N q x) ≐ omega w A b N q x)) := by
  let R := monus N q
  let m := rejectedMask A zero b R N
  have hR := Common.monus_le_self (Γ := Γ) N q
  have hm := rejected_mask_eligible A zero b R N hA hR
  have eligibleAtQ : Γ ⊢[PRAAx] eligible A b N q m :=
    le_congr (.eqRefl _) (congrMonus (.eqRefl _) (Common.monus_monus_of_le hq)) hm
  exact winner_correct w A b N q x m (rejected_mask_bound A zero b R N) eligibleAtQ

/-- The complement of the rejection bit is the actual extension bit. -/
theorem rejected_mask_omission_at (A P b R N i : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] monus one (retained (rejectedMask A P b R N) i) ≐ rowExtensionBit A P R N i := by
  refine (congrMonus (.eqRefl _) (rejected_mask_at A P b R N i hi)).eqTrans ?_
  refine .orE (row_extension_bit_cases A P R N i) ?_ ?_
  · exact (not_of_one (not_of_zero Prf.hyp0)).eqTrans Prf.hyp0.eqSymm
  · exact (not_of_zero (not_of_one Prf.hyp0)).eqTrans Prf.hyp0.eqSymm

/-- Once the rejected mask passes the rank cutoff, the available mass is at least the exact support minimum. -/
theorem omega_le_extension_mass_of_rejected_rank (w : PTm 2) (A b N q x R v : PTm n)
    (h : Γ ⊢[PRAAx] eligible A b N q (rejectedMask A (digitRows b R v) b R N)) :
    Γ ⊢[PRAAx] le (omega w A b N q (validityData A b N x))
      (extensionRowMass w A b N x R v) := by
  let m := rejectedMask A (digitRows b R v) b R N
  let y := validityData A b N x
  have low := omega_le_omitted w A b N q y m (rejected_mask_bound A (digitRows b R v) b R N) h
  refine le_trans low (row_sum_le_extension_mass (omittedBody w) w A b N x R v (pairT m y)
    (.allI (.impI ?_)))
  simp only [Syn.shift, m, y, validityData, subst_rejectedMask, subst_digitRows, subst_pairT]
  let Δ := lt (var 0) (Syn.shift b) :: Γ.map Fm.shift
  let P := digitRows (Syn.shift b) (Syn.shift R) (Syn.shift v)
  let d := validityData (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x)
  let m' := rejectedMask (Syn.shift A) P (Syn.shift b) (Syn.shift R) (Syn.shift N)
  have read := omitted_body_at (Γ := Δ) w d m' (var 0)
  have bit := rejected_mask_omission_at (Γ := Δ) (Syn.shift A) P (Syn.shift b) (Syn.shift R)
    (Syn.shift N) (var 0) Prf.hyp0
  exact le_congr (read.eqTrans (congrMul (.eqRefl _) bit)).eqSymm (.eqRefl _) (le_refl _)

/-- At depth `R`, the exact extension mass is at least the weighted `N - R` cut. -/
theorem omega_le_extension_mass (w : PTm 2) (A b N x R v : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N) (hR : Γ ⊢[PRAAx] le R N) :
    Γ ⊢[PRAAx] le (omega w A b N (monus N R) (validityData A b N x))
      (extensionRowMass w A b N x R v) :=
  omega_le_extension_mass_of_rejected_rank w A b N (monus N R) x R v
    (rejected_mask_eligible A (digitRows b R v) b R N hA hR)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowRejectedMask
