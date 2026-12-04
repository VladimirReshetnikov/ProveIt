import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct

/-!
# A retained-word trace at a nonzero filling coefficient

Follow the computed convolution splits backwards through the actual
filling fold. Each step identifies a retained word of the removed
factor. The sum of their addresses equals the original degree.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSupportTrace

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open TerminalFillingPolynomialMinor (termAddress subst_termAddress)
open TerminalFillingPolynomialProduct
  (fillingPolynomial subst_fillingPolynomial fillingHorizon subst_fillingHorizon prefixDegree subst_prefixDegree
    lastWord subst_lastWord filling_support_step empty_filling_supported_degree)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 400000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def traceData (F b d e : PTm n) : PTm n := pairT F (pairT b (pairT d e))
private def initial : PTm 1 := sndT (sndT (sndT (var 0)))
private def nextBody : PTm 3 :=
  prefixDegree (fstT (var 2)) (fstT (sndT (var 2)))
    (monus (fstT (sndT (sndT (var 2)))) (succ (var 0))) (var 1)
private def traceF : PR 2 := rec2 initial nextBody

/-- The remaining prefix degree after examining the last (k)
filling factors. -/
def traceDegree (F b d e k : PTm n) : PTm n := ap2 traceF k (traceData F b d e)

ipra_subst traceData [subst_pairT]
ipra_subst traceDegree [subst_ap2, subst_traceData]

theorem trace_degree_zero (F b d e : PTm n) : Γ ⊢[PRAAx] traceDegree F b d e zero ≐ e := by
  refine (rec2_zero initial nextBody (traceData F b d e)).eqTrans ?_
  simp only [initial, traceData, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  exact ((snd_pair F (pairT b (pairT d e))).sndE).sndE

theorem trace_degree_succ (F b d e k : PTm n) : Γ ⊢[PRAAx]
    traceDegree F b d e (succ k) ≐ prefixDegree F b (monus d (succ k)) (traceDegree F b d e k) := by
  refine (rec2_succ initial nextBody k (traceData F b d e)).eqTrans ?_
  simp only [nextBody, traceDegree, traceData, subst_prefixDegree, subst_fstT, subst_sndT,
    PTm.subst_monus, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) F (pairT b (pairT d e))
  have rest := tail.sndE
  ipra_congr (prefixDegree (var 0) (var 1) (monus (var 2) (succ (var 3))) (var 4) : PTm 5)
    with [fst_pair _ _, tail.fstE, rest.fstE, .eqRefl k, .eqRefl _] using [traceF, nextBody]

/-- The retained word read in the factor at position (d-k-1). -/
def traceWord (F b d e k : PTm n) : PTm n :=
  lastWord F b (monus d (succ k)) (traceDegree F b d e k)

/-- The Kronecker address of the selected term of that factor. -/
def traceAddress (F b d e k : PTm n) : PTm n :=
  let c := entry F (monus d (succ k))
  termAddress (fstT c) b (sndT c) (wordCode (sndT c) (traceWord F b d e k)) (sndT c)

ipra_subst traceWord [subst_lastWord, subst_traceDegree, PTm.subst_monus, ConciseIPRA.PTm.subst_succ]
ipra_subst traceAddress [subst_entry, subst_traceWord, subst_termAddress, subst_wordCode, subst_fstT, subst_sndT,
  PTm.subst_monus, ConciseIPRA.PTm.subst_succ]

private def addressBody : PTm 2 := traceAddress (fstT (var 1)) (fstT (sndT (var 1)))
  (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

/-- The sum of the actual word addresses read so far. -/
def traceAddressSum (F b d e k : PTm n) : PTm n := ap2 (sumF addressBody) k (traceData F b d e)

ipra_subst traceAddressSum [subst_ap2, subst_traceData]

theorem trace_address_sum_zero (F b d e : PTm n) : Γ ⊢[PRAAx]
    traceAddressSum F b d e zero ≐ zero :=
  sum_zero _ _

theorem trace_address_sum_succ (F b d e k : PTm n) : Γ ⊢[PRAAx]
    traceAddressSum F b d e (succ k) ≐ traceAddressSum F b d e k + traceAddress F b d e k := by
  refine (sum_succ addressBody k (traceData F b d e)).eqTrans (congrAdd (.eqRefl _) ?_)
  simp only [addressBody, traceData, subst_traceAddress, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) F (pairT b (pairT d e))
  have rest := tail.sndE
  ipra_congr (traceAddress (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair _ _, tail.fstE, rest.fstE, rest.sndE, .eqRefl k]

/-- The actual coefficient at the given filling prefix and degree has
a code different from the canonical zero. -/
def coefficientSupported (F b d e : PTm n) : Fm PTm n :=
  neg (exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e ≐ qzero)

ipra_subst coefficientSupported [subst_neg, subst_exponentCoefficient, subst_fillingPolynomial,
  subst_fillingHorizon, subst_qzero]

private theorem support_congr (F b : PTm n) {d d' e e' : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ d') (he : Γ ⊢[PRAAx] e ≐ e') (h : Γ ⊢[PRAAx] coefficientSupported F b d e) :
    Γ ⊢[PRAAx] coefficientSupported F b d' e' := by
  have read : Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e ≐
      exponentCoefficient (fillingPolynomial F b d') (fillingHorizon F b d') e' := by
    ipra_congr (exponentCoefficient (fillingPolynomial (var 0) (var 1) (var 2))
      (fillingHorizon (var 0) (var 1) (var 2)) (var 3) : PTm 4)
        with [.eqRefl F, .eqRefl b, hd, he]
  exact .impI (.impE h.wk (read.wk.eqTrans Prf.hyp0))

private theorem remaining_succ (d k : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] monus d k ≐ succ (monus d (succ k)) := by
  have oldBalance := eq_add_of_le (le_trans (le_succ_self k) hk)
  have suffix := eq_add_of_le hk
  ipra_lc natEq suffix-natEq oldBalance

private theorem next_supported (F b d e k : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (h : Γ ⊢[PRAAx] coefficientSupported F b (monus d k) (traceDegree F b d e k)) :
    Γ ⊢[PRAAx] coefficientSupported F b (monus d (succ k)) (traceDegree F b d e (succ k)) ⋏
      (lt (traceWord F b d e k) (count (sndT (entry F (monus d (succ k))))) ⋏
        (traceDegree F b d e (succ k) + traceAddress F b d e k ≐ traceDegree F b d e k)) := by
  let c := monus d (succ k)
  let D := traceDegree F b d e k
  have current := support_congr F b (remaining_succ d k hk) (.eqRefl D) h
  have next := filling_support_step F b c D current
  have recurrence := trace_degree_succ (Γ := Γ) F b d e k
  exact .andI (support_congr F b (.eqRefl c) recurrence.eqSymm next.andE₁)
    (.andI next.andE₂.andE₁ ((congrAdd recurrence (.eqRefl _)).eqTrans next.andE₂.andE₂))

private def traceLaw (F b d e k : PTm n) : Fm PTm n :=
  le k d ⟶ (coefficientSupported F b (monus d k) (traceDegree F b d e k) ⋏
    traceDegree F b d e k + traceAddressSum F b d e k ≐ e)

ipra_subst traceLaw [subst_le, subst_coefficientSupported, subst_traceDegree, subst_traceAddressSum, PTm.subst_monus]

private theorem trace_law_zero (F b d e : PTm n) (h : Γ ⊢[PRAAx] coefficientSupported F b d e) :
    Γ ⊢[PRAAx] traceLaw F b d e zero := by
  refine .impI (.andI ?_ ?_)
  · exact support_congr F b (monus_zero d).eqSymm (trace_degree_zero F b d e).eqSymm h.wk
  · exact (congrAdd (trace_degree_zero F b d e) (trace_address_sum_zero F b d e)).eqTrans (add_zero _)

private theorem trace_law_step (F b d e k : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (h : Γ ⊢[PRAAx] traceLaw F b d e k) :
    Γ ⊢[PRAAx] coefficientSupported F b (monus d (succ k)) (traceDegree F b d e (succ k)) ⋏
      traceDegree F b d e (succ k) + traceAddressSum F b d e (succ k) ≐ e := by
  have old := Prf.impE h (le_trans (le_succ_self _) hk)
  have next := next_supported F b d e k hk old.andE₁
  refine .andI next.andE₁ ?_
  have sumStep := trace_address_sum_succ (Γ := Γ) F b d e k
  ipra_lc natEq sumStep+natEq next.andE₂.andE₂+natEq old.andE₂

/-- At every step the current degree is supported and the addresses
already read account for the difference from the original degree. -/
theorem trace_supported (F b d e k : PTm n) (h : Γ ⊢[PRAAx] coefficientSupported F b d e)
    (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] coefficientSupported F b (monus d k) (traceDegree F b d e k) ⋏
      traceDegree F b d e k + traceAddressSum F b d e k ≐ e := by
  have all : Γ ⊢[PRAAx] .all (traceLaw (Syn.shift F) (Syn.shift b) (Syn.shift d) (Syn.shift e) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, ⟨⟨trivial, trivial⟩, trivial⟩⟩) [subst_traceLaw]
    · exact trace_law_zero _ _ _ _ h
    · exact .impI (trace_law_step _ _ _ _ _ Prf.hyp0 Prf.hyp1)
  have gate : Γ ⊢[PRAAx] traceLaw F b d e k := by
    simpa only [subst_traceLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k
  exact .impE gate hk

/-- Each examined factor has a retained word at its recorded address. -/
theorem trace_word_retained (F b d e k : PTm n) (h : Γ ⊢[PRAAx] coefficientSupported F b d e)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] lt (traceWord F b d e k) (count (sndT (entry F (monus d (succ k))))) :=
  (next_supported F b d e k hk (trace_supported F b d e k h (le_trans (le_succ_self _) hk)).andE₁).andE₂.andE₁

/-- The actual retained words account for the full exponent of any
nonzero coefficient of the compiled filling polynomial. -/
theorem trace_addresses_recover_degree (F b d e : PTm n) (h : Γ ⊢[PRAAx] coefficientSupported F b d e) :
    Γ ⊢[PRAAx] traceAddressSum F b d e d ≐ e := by
  have result := trace_supported F b d e d h (le_refl d)
  have empty := support_congr F b (monus_self d) (.eqRefl (traceDegree F b d e d)) result.andE₁
  have finalDegree := empty_filling_supported_degree F b (traceDegree F b d e d) empty
  exact ((congrAdd finalDegree (.eqRefl _)).eqTrans (zero_add _)).eqSymm.eqTrans result.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSupportTrace
