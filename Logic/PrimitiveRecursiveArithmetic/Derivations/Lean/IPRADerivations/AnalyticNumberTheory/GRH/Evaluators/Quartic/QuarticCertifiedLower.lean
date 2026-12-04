import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.CertifiedLowerBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticTail

/-!
# A passing quartic certificate bounds every longer truncation

For a prime `p = 4m + 1`, use the four classes of the quartic character and
the regularized vector `Ũ = (regPB rwG, regMB rwG)` at `regPar N p y a b`,
where `y = ⟨K, ⟨a', b'⟩⟩` stores the root weights `w_n`. The residual test
for the signed certificate `V` is

    D · ‖c · e − Ũ ∗ V‖₁ + ‖V‖₁ · E ≤ D · c,  ‖V‖₁ ≥ 1.

These are the group algebra norms of the literal residual and certificate.
The conclusion uses the Gaussian norm `|Re| + |Im|` of the ordinary
weighted table `A_M` at the quartic character:

    E ≤ D · (b p φ(p)) · (‖Â_M‖₁ + 4p · w_(N+1))    for N ≤ M.

The unit-weighted means needed by the regularization follow from the quartic
orthogonality theorem. Both components therefore have the same scale
`regKt p b = b p φ(p)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd)
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem quartic_unit_absorb (j : Fin 4) (c : PTm k) {p m : PTm k} (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 (quarticClass j) c m ≐ inst2 gaUnitB c p * inst2 (quarticClass j) c m := by
  have hU : Γ ⊢[PRAAx] inst2 gaUnitB c p ≐ qchU m c :=
    (et_unit_at c p).eqTrans
      (Common.congrEqb (DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl _) hpm) (.eqRefl _))
  have absorb (x : PTm k) : Γ ⊢[PRAAx] qchU m c * x ≐ inst2 gaUnitB c p * (qchU m c * x) :=
    et_absorb_bit (.eqRefl _) hU
  fin_cases j
  · change Γ ⊢[PRAAx] inst2 quartC0 c m ≐ inst2 gaUnitB c p * inst2 quartC0 c m
    rw [inst2_quartC0]
    exact absorb _
  · change Γ ⊢[PRAAx] inst2 quartC1 c m ≐ inst2 gaUnitB c p * inst2 quartC1 c m
    rw [inst2_quartC1]
    exact absorb _
  · change Γ ⊢[PRAAx] inst2 quartC2 c m ≐ inst2 gaUnitB c p * inst2 quartC2 c m
    rw [inst2_quartC2]
    exact absorb _
  · change Γ ⊢[PRAAx] inst2 quartC3 c m ≐ inst2 gaUnitB c p * inst2 quartC3 c m
    rw [inst2_quartC3]
    exact absorb _

/-- Weighting a quartic class by the unit bit preserves its sum over one period. -/
theorem quartic_unit_sum (j : Fin 4) {p m : PTm k} (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB (quarticClass j))) p (pairT p m) ≐
      ap2 (sumF (quarticClass j)) p m := by
  refine sum_congr_bounded _ _ _ _ p (.allI (.impI ?_))
  rw [shift_pairT]
  exact (gev_ev_at gaUnitB (quarticClass j) (var 0) (Syn.shift p) (Syn.shift m)).eqTrans
    (quartic_unit_absorb j (var 0) (qch_shift_pm hpm).wk).eqSymm

private theorem reg_component_norm (W cp cm : PTm 2) {N p y a b m : PTm k}
    (hmean : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB cp)) p (pairT p m) ≐
      ap2 (sumF (gaEvB gaUnitB cm)) p (pairT p m)) :
    Γ ⊢[PRAAx] absd (evP (regPB W) (regMB W) cp cm p (regPar N p y a b) m)
      (evM (regPB W) (regMB W) cp cm p (regPar N p y a b) m) ≐
      regKt p b * absd (evP (tabB W) (zero : PTm 2) cp cm p (tabPar N p y) m)
        (evM (tabB W) (zero : PTm 2) cp cm p (tabPar N p y) m) := by
  have e := reg_eval_mean_zero W cp cm (N := N) (y := y) (a := a) (b := b) hmean
  exact (AbsDiff.absd_congr e.andE₁ e.andE₂).eqTrans (absd_scale_shift _ _ _ _)

/-- The Gaussian norm of the ordinary weighted table evaluated at the quartic character. -/
abbrev quarticTableNorm (W : PTm 2) (p m y N : PTm k) : PTm k :=
  gevNorm (tabB W) (zero : PTm 2) quartC0 quartC1 quartC2 quartC3 p (tabPar N p y) m

/-- The actual regularized table has Gaussian norm `regKt p b · ‖Â_N‖₁`. -/
theorem quartic_reg_norm (W : PTm 2) {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (N y a b : PTm k) :
    Γ ⊢[PRAAx] gevNorm (regPB W) (regMB W) quartC0 quartC1 quartC2 quartC3 p (regPar N p y a b) m ≐
      regKt p b * quarticTableNorm W p m y N := by
  have realMean := (quartic_unit_sum 0 hpm).eqTrans
    ((quart_mean_re hp hpm).eqTrans (quartic_unit_sum 2 hpm).eqSymm)
  have imagMean := (quartic_unit_sum 1 hpm).eqTrans
    ((quart_mean_im hp hpm).eqTrans (quartic_unit_sum 3 hpm).eqSymm)
  have realNorm := reg_component_norm W quartC0 quartC2 (N := N) (y := y) (a := a) (b := b) realMean
  have imagNorm := reg_component_norm W quartC1 quartC3 (N := N) (y := y) (a := a) (b := b) imagMean
  exact (congrAdd realNorm imagNorm).eqTrans (mul_add _ _ _).eqSymm

/-- The group algebra norm of `c · e − Ũ ∗ V` for the regularized root-weight table. -/
abbrev quarticResidualNorm (vp vm : PTm 2) (c p u v : PTm k) : PTm k :=
  gaNorm (gaSubScPB (gaSNegB (regPB rwG) (regMB rwG) vp vm)) (gaSubNB (gaSPosB (regPB rwG) (regMB rwG) vp vm))
    p (pairT (pairT c p) (gaPar p u v))

/-- A passing Gaussian residual test bounds the ordinary table at the certificate's truncation. -/
theorem quartic_cert_value (vp vm : PTm 2) (c D E : PTm k) {N p m y a b v : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm p v))
    (hT : Γ ⊢[PRAAx] le (D * quarticResidualNorm vp vm c p (regPar N p y a b) v + gaNorm vp vm p v * E) (D * c)) :
    Γ ⊢[PRAAx] le E (D * regKt p b * quarticTableNorm rwG p m y N) := by
  have h := gauss_cert_test (regPB rwG) (regMB rwG) vp vm quartC0 quartC1 quartC2 quartC3 c D E
    (q := p) (u := regPar N p y a b) (v := v) (t := m)
    (rcc_prime_one_le hp) (quart_mul0 hp hpm) (quart_mul1 hp hpm) (quart_mul2 hp hpm) (quart_mul3 hp hpm)
    (quart_bound hp hpm) (quart_one0 hp hpm) (quart_one1 hp hpm) (quart_one2 hp hpm) (quart_one3 hp hpm) hV hT
  exact le_congr (.eqRefl _) ((congrMul (.eqRefl D) (quartic_reg_norm rwG hp hpm N y a b)).eqTrans
    (mul_assoc _ _ _).eqSymm) h

private theorem quartic_norm_triangle (u v : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] le (gnorm (v 0) (v 1) (v 2) (v 3)) (gnorm (u 0) (u 1) (u 2) (u 3) + quarticDist u v) := by
  have re := absd_cross_le (le_refl (Γ := Γ) (absd (u 0 + v 2) (u 2 + v 0)))
  have im := absd_cross_le (le_refl (Γ := Γ) (absd (u 1 + v 3) (u 3 + v 1)))
  exact le_congr (.eqRefl _) ((gauss_ring_assoc4 _ _ _ _).eqSymm.eqTrans (gauss_ring_swap _ _ _ _))
    (Common.add_le_add re im)

/-- If the test passes at `N`, it bounds the Gaussian norm at every `M ≥ N` with the quartic tail error. -/
theorem quartic_certified_lower (vp vm : PTm 2) (c D E : PTm k) {N M p m a b K a' b' v : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (hNM : Γ ⊢[PRAAx] le N M)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm p v))
    (hT : Γ ⊢[PRAAx] le
      (D * quarticResidualNorm vp vm c p (regPar N p (pairT K (pairT a' b')) a b) v + gaNorm vp vm p v * E) (D * c)) :
    Γ ⊢[PRAAx] le E (D * regKt p b *
      (quarticTableNorm rwG p m (pairT K (pairT a' b')) M + num 4 * p * rootWeight K a' b' (succ N))) := by
  let y := pairT K (pairT a' b')
  have tail := quartic_eval_cauchy hp hpm hNM K a' b'
  have hNorm : Γ ⊢[PRAAx] le (quarticTableNorm rwG p m y N)
      (quarticTableNorm rwG p m y M + num 4 * p * rootWeight K a' b' (succ N)) :=
    le_trans (quartic_norm_triangle (quarticTableValues rwG p m y M) (quarticTableValues rwG p m y N))
      (add_le_add_left _ tail)
  exact le_trans (quartic_cert_value vp vm c D E hp hpm hV hT) (mul_le_mul_left _ hNorm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
