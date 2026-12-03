import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.CongruenceTactic

/-!
# A bounded least search for a pair of witnesses

The two components are independently bounded. The verifier reads the
components of the pairing code and tests the given three-variable term
with those components and the query. The result is the least passing
code below the scan limit, or the limit itself when no pair passes.
-/

namespace LeanProofs.IPRA.Foundations.BoundedPairSearch

open_ipra exports
open BoundedSyntax (BFm formula bit bit_subst bit_cases bounded_reflection)
open BooleanizationCorollaries (first first_le first_found inst2_nf)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exclusive scan limit, which is also the failure sentinel. -/
def limit (A B : PTm n) : PTm n := succ (pairT A B)

ipra_subst limit [subst_pairT]

private def query (A B x : PTm n) : PTm n := pairT A (pairT B x)

ipra_subst query [subst_pairT]

private def guardSyntax (test : PTm 3) : BFm 4 :=
  .and (.lt (fstT (var 0)) (var 1)) (.and (.lt (sndT (var 0)) (var 2))
    (.eq (inst3 test (fstT (var 0)) (sndT (var 0)) (var 3)) one))

private def guard (test : PTm 3) (w A B x : PTm n) : PTm n :=
  bit (guardSyntax test) ![w,A,B,x]

ipra_subst guard [bit_subst]

private def body (test : PTm 3) : PTm 2 :=
  guard test (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- The actual least code search, using the original test on the decoded pair. -/
def search (test : PTm 3) (A B x : PTm n) : PTm n :=
  first (body test) (limit A B) (query A B x)

ipra_subst search [first, Search.mu, subst_ap2, subst_limit, subst_query]

/-- Both decoded witnesses are bounded, and their actual test returns one. -/
def accepted (test : PTm 3) (w A B x : PTm n) : Fm PTm n :=
  lt (fstT w) A ⋏ (lt (sndT w) B ⋏ (inst3 test (fstT w) (sndT w) x ≐ one))

private theorem guard_reflect (test : PTm 3) (w A B x : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (guard test w A B x ≐ one) (accepted test w A B x) := by
  have reflected := bounded_reflection (Γ := Γ) (guardSyntax test) ![w,A,B,x]
  have xArg : (![w,A,B,x] : Fin 4 → PTm n) 3 = x := rfl
  simpa only [guard,guardSyntax,accepted,formula,BFm.lt,BFm.le,lt,le,Fm.subst_and,Fm.subst_eq,
    subst_inst3,subst_fstT,subst_sndT,PTm.subst_monus,ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,xArg] using reflected

private theorem body_at (test : PTm 3) (w A B x : PTm n) : Γ ⊢[PRAAx]
    inst2 (body test) w (query A B x) ≐ guard test w A B x := by
  simp only [body,query,inst2,subst_guard,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := snd_pair (Γ := Γ) A (pairT B x)
  ipra_congr (guard test (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl w,fst_pair A (pairT B x),h.fstE,h.sndE]

private theorem body_cases (test : PTm 3) (w A B x : PTm n) : Γ ⊢[PRAAx]
    (inst2 (body test) w (query A B x) ≐ zero) ⋎ (inst2 (body test) w (query A B x) ≐ one) := by
  have e := body_at (Γ := Γ) test w A B x
  exact .orE (bit_cases (guardSyntax test) ![w,A,B,x])
    (.orI₁ (e.wk.eqTrans Prf.hyp0)) (.orI₂ (e.wk.eqTrans Prf.hyp0))

/-- The computed code is at most its failure sentinel. -/
theorem search_bound (test : PTm 3) (A B x : PTm n) : Γ ⊢[PRAAx] le (search test A B x) (limit A B) :=
  first_le (body test) _ _

/-- Below the sentinel, both actual outputs are bounded and pass the test. -/
theorem search_accepted (test : PTm 3) (A B x : PTm n)
    (h : Γ ⊢[PRAAx] lt (search test A B x) (limit A B)) :
    Γ ⊢[PRAAx] accepted test (search test A B x) A B x := by
  let w := search test A B x
  have found := first_found (body test) (body_cases test w A B x) h
  exact (guard_reflect test w A B x).iffMp ((body_at test w A B x).eqSymm.eqTrans found)

/-- Any pair of bounded witnesses that passes makes the scan succeed. -/
theorem search_of_witness (test : PTm 3) (A B x u z : PTm n) (hu : Γ ⊢[PRAAx] lt u A)
    (hz : Γ ⊢[PRAAx] lt z B) (ht : Γ ⊢[PRAAx] inst3 test u z x ≐ one) :
    Γ ⊢[PRAAx] lt (search test A B x) (limit A B) := by
  let w := pairT u z
  have hbound : Γ ⊢[PRAAx] lt w (limit A B) := Order.lt_succ_of_le (pairT_mono (le_of_lt hu) (le_of_lt hz))
  have hf := fst_pair (Γ := Γ) u z
  have hs := snd_pair (Γ := Γ) u z
  have testEq : Γ ⊢[PRAAx] inst3 test (fstT w) (sndT w) x ≐ inst3 test u z x :=
    congrInst3 test hf hs (.eqRefl x)
  have pass : Γ ⊢[PRAAx] accepted test w A B x :=
    .andI (lt_congr hf.eqSymm (.eqRefl _) hu)
      (.andI (lt_congr hs.eqSymm (.eqRefl _) hz) (testEq.eqTrans ht))
  have chosen := (body_at test w A B x).eqTrans ((guard_reflect test w A B x).iffMpr pass)
  have complement : Γ ⊢[PRAAx] inst2 (BooleanizationCorollaries.nf (body test)) w (query A B x) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) chosen).eqTrans (monus_self one)
  exact (Search.search_found complement hbound).andE₁

private def secondExists (test : PTm 3) (u B x : PTm n) : Fm PTm n :=
  .ex (lt (var 0) (Syn.shift B) ⋏ inst3 test (Syn.shift u) (var 0) (Syn.shift x) ≐ one)

ipra_subst secondExists [Syn.subst_shift,Syn.shift_subst,subst_inst3]

/-- The bounded existence of two independently supplied components. -/
def pairExists (test : PTm 3) (A B x : PTm n) : Fm PTm n :=
  .ex (lt (var 0) (Syn.shift A) ⋏ secondExists test (var 0) (Syn.shift B) (Syn.shift x))

ipra_subst pairExists [Syn.subst_shift,Syn.shift_subst,subst_secondExists]

/-- Introduce a bounded pair from an actual witness for each component. -/
theorem exists_of_witness (test : PTm 3) (A B x u z : PTm n) (hu : Γ ⊢[PRAAx] lt u A)
    (hz : Γ ⊢[PRAAx] lt z B) (ht : Γ ⊢[PRAAx] inst3 test u z x ≐ one) :
    Γ ⊢[PRAAx] pairExists test A B x := by
  have second : Γ ⊢[PRAAx] secondExists test u B x := by
    refine .exI z ?_
    simpa only [secondExists,Fm.subst_and,Fm.subst_eq,subst_lt,subst_inst3,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      (.andI hz ht : Γ ⊢[PRAAx] lt z B ⋏ inst3 test u z x ≐ one)
  refine .exI u ?_
  simpa only [pairExists,Fm.subst_and,subst_lt,subst_secondExists,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift] using (.andI hu second : Γ ⊢[PRAAx] lt u A ⋏ secondExists test u B x)

private theorem exists_of_success (test : PTm 3) (A B x : PTm n)
    (hs : Γ ⊢[PRAAx] lt (search test A B x) (limit A B)) : Γ ⊢[PRAAx] pairExists test A B x := by
  let w := search test A B x
  have h := search_accepted test A B x hs
  exact exists_of_witness test A B x (fstT w) (sndT w) h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂

/-- Eliminate the two bounded existentials into success of the actual search. -/
theorem search_of_exists (test : PTm 3) (A B x : PTm n)
    (h : Γ ⊢[PRAAx] pairExists test A B x) : Γ ⊢[PRAAx] lt (search test A B x) (limit A B) := by
  refine .exE h ?_
  let u : PTm (n + 1) := var 0
  let F := lt u (Syn.shift A) ⋏ secondExists test u (Syn.shift B) (Syn.shift x)
  let Δ := F :: Γ.map Fm.shift
  have hsecond : Δ ⊢[PRAAx] secondExists test u (Syn.shift B) (Syn.shift x) := Prf.hyp0.andE₂
  refine .exE hsecond ?_
  let z : PTm (n + 2) := var 0
  let A' := Syn.shift (Syn.shift A)
  let B' := Syn.shift (Syn.shift B)
  let x' := Syn.shift (Syn.shift x)
  let C := lt z B' ⋏ inst3 test (Syn.shift u) z x' ≐ one
  let Θ := C :: Δ.map Fm.shift
  have hu : Θ ⊢[PRAAx] lt (Syn.shift u) A' :=
    (Order.shift_lt (Prf.andE₁ (Prf.hyp0 : Δ ⊢[PRAAx] F))).wk
  have hz : Θ ⊢[PRAAx] lt z B' := Prf.hyp0.andE₁
  have ht : Θ ⊢[PRAAx] inst3 test (Syn.shift u) z x' ≐ one := Prf.hyp0.andE₂
  simpa only [Θ,Δ,F,C,A',B',x',z,Fm.shift,Syn.shift,subst_lt,subst_search,subst_limit] using
    search_of_witness test A' B' x' (Syn.shift u) z hu hz ht

/-- The result is below the sentinel exactly when a pair of bounded witnesses passes. -/
theorem success_iff (test : PTm 3) (A B x : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (lt (search test A B x) (limit A B)) (pairExists test A B x) :=
  .andI (.impI (exists_of_success test A B x Prf.hyp0)) (.impI (search_of_exists test A B x Prf.hyp0))

/-- Equality to the sentinel is exactly the failure of the bounded pair search. -/
theorem failure_iff (test : PTm 3) (A B x : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (search test A B x ≐ limit A B) (neg (pairExists test A B x)) := by
  refine .andI (.impI (.impI ?_)) (.impI ?_)
  · exact lt_irrefl _ _
      (lt_congr Prf.hyp1 (.eqRefl _) (search_of_exists test A B x Prf.hyp0))
  · refine .orE (lt_or_eq_of_le (search_bound test A B x)) ?_ Prf.hyp0
    exact .botE _ (.impE Prf.hyp1 (exists_of_success test A B x Prf.hyp0))

end LeanProofs.IPRA.Foundations.BoundedPairSearch
