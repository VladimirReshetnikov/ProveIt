import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.CertificateTest
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.MeanZeroBridge
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.EvaluatorTail

/-!
# GRH in iPRA, step 70: a passing certificate bounds every longer truncation

Proposition `thm:cert` of the translation report (`chapters/disks.tex`) turns a residual test that passes at the
truncation `N` into a lower bound for the truncated `L`-values at every longer truncation. This module proves the
finite, real-character form for the quadratic character `χ` modulo an odd prime `p`, the regularized vector
`Ũ = (regPB rwG, regMB rwG)` of `GRH/Evaluators/Shared/EvaluatorTable` read at `regPar N p y a b` with the evaluator weights
`w_n = rootWeight K a' b' n` (`GRH/Evaluators/Shared/EvaluatorTail.rwG`, `y = ⟨K, ⟨a', b'⟩⟩`), and an arbitrary signed certificate
`V = (vp, vm)` with parameter `v`: if

  `D · ‖c · e − Ũ ∗ V‖₁ + ‖V‖₁ · E ≤ D · c` and `‖V‖₁ ≥ 1`,

then for every `M ≥ N`, `E ≤ D · Kt · |Â_M(χ)| + D · Kt · 2p · w_{N+1}` with `Kt = regKt p b = b p φ(p)` and
`|Â_M(χ)|` the distance of the two evaluations of the table `A_M` (`evP`, `evM` of `tabB rwG` at `tabPar M p y`).

**Results** (in the order of the targets).

1. `absd_scale_shift`: `|(T x + K) − (T y + K)| = T |x − y|` (from the library's `AbsDiff.absd_shift_eq` and
   `AbsDiff.absd_scale_eq`).
2. `absd_cross_le`: `|(P_M + M_N) − (M_M + P_N)| ≤ B` gives `|P_N − M_N| ≤ |P_M − M_M| + B`, the triangle
   inequality in the cross form that `quad_eval_cauchy` produces.
3. `quad_reg_abs`: `|evP Ũ − evM Ũ| = Kt · |evP A_N − evM A_N|`, from `reg_eval_quad` (`W := rwG`) and 1.
4. `quad_cert_value`: `ga_cert_test` at `Ũ`, the quadratic character (`q = t = p`, the five character hypotheses
   `quad_mulP`, `quad_mulM`, `quad_bound`, `quad_oneP`, `quad_oneM`, and `1 ≤ p` from `rcc_prime_one_le`), read
   through 3: `E ≤ D · Kt · |evP A_N − evM A_N|`.
5. `quad_certified_lower`: for `N ≤ M`, `E ≤ D · Kt · |evP A_M − evM A_M| + D · Kt · (2p · w_{N+1})`, from 4,
   `quad_eval_cauchy` at `N ≤ M`, 2 and `mul_le_mul_left`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_le le_absd_l le_absd_r)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Target 1: a common summand cancels in a distance -/

/-- **Target 1**: `|(T x + K) − (T y + K)| = T · |x − y|` (`AbsDiff.absd_shift_eq`, then `AbsDiff.absd_scale_eq`). -/
theorem absd_scale_shift (T x y K : PTm k) :
    Γ ⊢[PRAAx] absd (T * x + K) (T * y + K) ≐ T * absd x y :=
  (AbsDiff.absd_shift_eq (T * x) (T * y) K).eqTrans (AbsDiff.absd_scale_eq T x y)

/-! ## Target 2: the triangle inequality in the cross form -/

/-- **Target 2**: if `|(P_M + M_N) − (M_M + P_N)| ≤ B`, then `|P_N − M_N| ≤ |P_M − M_M| + B`. -/
theorem absd_cross_le {PM MM PN MN B : PTm k} (h : Γ ⊢[PRAAx] le (absd (PM + MN) (MM + PN)) B) :
    Γ ⊢[PRAAx] le (absd PN MN) (absd PM MM + B) := by
  have ha : Γ ⊢[PRAAx] le (PM + MN) ((MM + PN) + absd (PM + MN) (MM + PN)) := le_absd_l (PM + MN) (MM + PN)
  have hb : Γ ⊢[PRAAx] le (MM + PN) ((PM + MN) + absd (PM + MN) (MM + PN)) := le_absd_r (PM + MN) (MM + PN)
  have hc : Γ ⊢[PRAAx] le PM (MM + absd PM MM) := le_absd_l PM MM
  have hd : Γ ⊢[PRAAx] le MM (PM + absd PM MM) := le_absd_r PM MM
  -- `P_N ≤ (P_M + M_N + X) − M_M ≤ M_N + |P_M − M_M| + X`, and `X ≤ B`
  have h₁ : Γ ⊢[PRAAx] le PN (MN + (absd PM MM + B)) := by ipra_le sl hb + sl hc + sl h
  -- `M_N ≤ (M_M + P_N + X) − P_M ≤ P_N + |P_M − M_M| + X`, and `X ≤ B`
  have h₂ : Γ ⊢[PRAAx] le MN (PN + (absd PM MM + B)) := by ipra_le sl ha + sl hd + sl h
  exact absd_le h₁ h₂

/-! ## Target 3: the distance of the regularized vector -/

/-- **Target 3**: at the quadratic character modulo an odd prime `p`, the signed value of the regularized vector
`Ũ = (regPB rwG, regMB rwG)` is `Kt = regKt p b` times the signed value of the table `A_N`:
`|evP Ũ − evM Ũ| = Kt · |evP A_N − evM A_N|`. -/
theorem quad_reg_abs {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (N y a b : PTm k) :
    Γ ⊢[PRAAx] absd (evP (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p)
        (evM (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p) ≐
      regKt p b * absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p) := by
  have r := reg_eval_quad rwG (N := N) (y := y) (a := a) (b := b) hp hodd
  have eP : Γ ⊢[PRAAx] evP (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p ≐
      regKt p b * evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p + regK rwG quadP N p y a b p :=
    Prf.andE₁ r
  have eM : Γ ⊢[PRAAx] evM (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p ≐
      regKt p b * evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p + regK rwG quadP N p y a b p :=
    Prf.andE₂ r
  exact (cps_absd_congr eP eM).eqTrans
    (absd_scale_shift (regKt p b) (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)
      (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p) (regK rwG quadP N p y a b p))

/-! ## Target 4: the residual test at the quadratic character -/

theorem clb_ring_assoc (D T A : PTm k) : Γ ⊢[PRAAx] D * (T * A) ≐ D * T * A := by ipra_ring

/-- **Target 4**: `ga_cert_test` at the regularized vector `Ũ` and the quadratic character modulo an odd prime
`p` (`q = t = p`): if `‖V‖₁ ≥ 1` and `D · ‖c · e − Ũ ∗ V‖₁ + ‖V‖₁ · E ≤ D · c`, then
`E ≤ D · Kt · |evP A_N − evM A_N|`. -/
theorem quad_cert_value (vp vm : PTm 2) (c D E : PTm k) {N p y a b v : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm p v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB (regPB rwG) (regMB rwG) vp vm)) (gaSubNB (gaSPosB (regPB rwG) (regMB rwG) vp vm))
          p (pairT (pairT c p) (gaPar p (regPar N p y a b) v)) +
        gaNorm vp vm p v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E (D * regKt p b *
      absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)) := by
  have h : Γ ⊢[PRAAx] le E (D * absd (evP (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p)
      (evM (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p)) :=
    ga_cert_test (regPB rwG) (regMB rwG) vp vm quadP quadM c D E (q := p) (u := regPar N p y a b) (v := v)
      (t := p) (rcc_prime_one_le hp) (quad_mulP hp hodd) (quad_mulM hp hodd) (quad_bound p) (quad_oneP hp)
      (quad_oneM hp) hV hT
  have e : Γ ⊢[PRAAx] D * absd (evP (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p)
        (evM (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p) ≐
      D * regKt p b * absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p) :=
    (congrMul (.eqRefl D) (quad_reg_abs hp hodd N y a b)).eqTrans
      (clb_ring_assoc D (regKt p b) (absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)))
  exact le_congr (.eqRefl E) e h

/-! ## Target 5: every longer truncation -/

/-- **Target 5** (`thm:cert`, quadratic character, finite form): if the residual test passes for the regularized
vector at the truncation `N` (weights `w_n = rootWeight K a' b' n`), then for every `M ≥ N`
`E ≤ D · Kt · |evP A_M − evM A_M| + D · Kt · (2p · w_{N+1})`, `Kt = regKt p b = b p φ(p)`. -/
theorem quad_certified_lower (vp vm : PTm 2) (c D E : PTm k) {N M p a b K a' b' v : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) (hNM : Γ ⊢[PRAAx] le N M)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm p v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB (regPB rwG) (regMB rwG) vp vm)) (gaSubNB (gaSPosB (regPB rwG) (regMB rwG) vp vm))
          p (pairT (pairT c p) (gaPar p (regPar N p (pairT K (pairT a' b')) a b) v)) +
        gaNorm vp vm p v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E
      (D * regKt p b *
          absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p)
            (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p) +
        D * regKt p b * (two * p * rootWeight K a' b' (succ N))) := by
  have h4 : Γ ⊢[PRAAx] le E (D * regKt p b *
      absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a' b'))) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a' b'))) p)) :=
    quad_cert_value vp vm c D E hp hodd hV hT
  have hc : Γ ⊢[PRAAx] le
      (absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p +
          evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a' b'))) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p +
          evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a' b'))) p))
      (two * p * rootWeight K a' b' (succ N)) :=
    quad_eval_cauchy hp hodd K a' b' hNM
  have h2 : Γ ⊢[PRAAx] le
      (absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a' b'))) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a' b'))) p))
      (absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p)
          (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p) +
        two * p * rootWeight K a' b' (succ N)) :=
    absd_cross_le hc
  have h3 : Γ ⊢[PRAAx] le
      (D * regKt p b *
        absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a' b'))) p)
          (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a' b'))) p))
      (D * regKt p b *
        (absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p)
            (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p) +
          two * p * rootWeight K a' b' (succ N))) :=
    mul_le_mul_left (D * regKt p b) h2
  ipra_le sl h4 + sl h3

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
