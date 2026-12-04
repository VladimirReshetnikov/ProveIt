import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalIntegralCoefficientCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.Foundations.NumeralPrimes

/-!
# Encode finite signed integer witness tables

Compile a finite matrix of ordinary signed integers into the length and
reverse-stack format read by the coefficient certificate. The finite
lookup is an object proof at each index and the Gaussian readout is the
corresponding exact integer cast in the standard model.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedTableReading

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed embed_from_representation embed_congr native)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize normalize_integer normalize_preserves_value)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (drop drop_push drop_zero entry sequence subst_sequence stack stack_zero stack_succ)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open StandardArithmetic (holds_lt)
open StandardGaussian (readGaussian readGaussian_congr readGaussian_represented read_code readInteger readInteger_nat)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq)
open TerminalIntegralCoefficientCertificate (integerScalar integerTable integer_at)

set_option autoImplicit false

variable {k N R : ℕ} {Γ : List (Fm PTm k)}

private def vectorStack : ∀ N : ℕ, (Fin N → PTm k) → PTm k
  | 0, _ => zero
  | N + 1, v => pairT (v (Fin.last N)) (vectorStack N (fun i => v i.castSucc))

/-- A finite vector in the format of the object-language sequence decoder. -/
def vectorCode (v : Fin N → PTm k) : PTm k := pairT (num N) (vectorStack N v)

private theorem numeral_monus (a b : ℕ) : Γ ⊢[PRAAx] monus (num a) (num b) ≐ num (a - b) := by
  induction a generalizing b with
  | zero => simpa only [num,Nat.zero_sub] using (zero_monus (Γ := Γ) (num b))
  | succ a ih =>
      cases b with
      | zero => simpa only [num,Nat.sub_zero] using (monus_zero (Γ := Γ) (num (a + 1)))
      | succ b =>
          simpa only [num,Nat.succ_sub_succ_eq_sub] using (succ_monus_succ (num a) (num b)).eqTrans (ih b)

private theorem stack_entry (v : Fin N → PTm k) (i : Fin N) : Γ ⊢[PRAAx]
    fstT (drop (num (N - (i.val + 1))) (vectorStack N v)) ≐ v i := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.val_last,Nat.sub_self,num,vectorStack] using
          (congrFst (drop_zero (Γ := Γ) (pairT (v (Fin.last N)) (vectorStack N (fun j => v j.castSucc))))).eqTrans
            (fst_pair _ _)
      · have e : N + 1 - (j.val + 1) = (N - (j.val + 1)) + 1 := by omega
        simpa only [Fin.val_castSucc,e,num,vectorStack] using
          (congrFst (drop_push (Γ := Γ) (num (N - (j.val + 1))) (v (Fin.last N))
            (vectorStack N (fun j => v j.castSucc)))).eqTrans (ih (fun j => v j.castSucc) j)

/-- The encoded vector's numerical lookup is an exact object-language equality. -/
theorem vector_entry (v : Fin N → PTm k) (i : Fin N) :
    Γ ⊢[PRAAx] entry (vectorCode v) (num i.val) ≐ v i := by
  have depth := (congrMonus (fst_pair (Γ := Γ) (num N) (vectorStack N v)) (.eqRefl _)).eqTrans
    (numeral_monus N (i.val + 1))
  have tail := snd_pair (Γ := Γ) (num N) (vectorStack N v)
  exact (congrFst (congrAp2 _ depth tail)).eqTrans (stack_entry v i)

/-- The finite code of a constant vector is the same literal sequence
as the primitive-recursive constant body. -/
theorem constant_vector_sequence (x : PTm k) :
    Γ ⊢[PRAAx] vectorCode (fun _ : Fin N => x) ≐ sequence (var 1) (num N) x := by
  have sameStack (m : ℕ) : Γ ⊢[PRAAx] vectorStack m (fun _ : Fin m => x) ≐ stack (var 1) (num m) x := by
    induction m with
    | zero => exact (stack_zero (var 1) x).eqSymm
    | succ m ih =>
      have push : Γ ⊢[PRAAx] stack (var 1) (num (m + 1)) x ≐
          pairT x (stack (var 1) (num m) x) := by
        simpa only [num, inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
          stack_succ (var 1) (num m) x
      exact (congrPairT (.eqRefl x) ih).eqTrans push.eqSymm
  exact congrPairT (.eqRefl _) (sameStack N)

/-- The signed pair of an ordinary integer, in the native certificate format. -/
def signedPair (z : ℤ) : PTm k := pairT (num z.toNat) (num (-z).toNat)

/-- Encode a rectangular integer matrix in the exact order read by the certificate. -/
def signedTable (A : Fin R → Fin N → ℤ) : PTm k :=
  vectorCode fun i => vectorCode fun j => signedPair (A i j)

private theorem stack_le_constant (v : Fin N → PTm k) (x : PTm k)
    (h : ∀ i, Γ ⊢[PRAAx] le (v i) x) :
    Γ ⊢[PRAAx] le (vectorStack N v) (stack (var 1) (num N) x) := by
  induction N with
  | zero =>
    exact le_congr (.eqRefl _) (stack_zero (var 1) x).eqSymm (le_refl zero)
  | succ N ih =>
    have step : Γ ⊢[PRAAx] stack (var 1) (num (N + 1)) x ≐
        pairT x (stack (var 1) (num N) x) := by
      simpa only [num,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
        stack_succ (var 1) (num N) x
    exact le_congr (.eqRefl _) step.eqSymm
      (pairT_mono (h (Fin.last N)) (ih (fun i => v i.castSucc) (fun i => h i.castSucc)))

theorem vector_le_constant (v : Fin N → PTm k) (x : PTm k)
    (h : ∀ i, Γ ⊢[PRAAx] le (v i) x) :
    Γ ⊢[PRAAx] le (vectorCode v) (sequence (var 1) (num N) x) :=
  pairT_mono (le_refl _) (stack_le_constant v x h)

/-- An exclusive code bound obtained by replacing both parts of every signed cell by the cap. -/
def signedTableSearchBound (rows cols cap : PTm k) : PTm k :=
  succ (sequence (var 1) rows (sequence (var 1) cols (pairT cap cap)))

ipra_subst signedTableSearchBound [subst_sequence,subst_pairT,ConciseIPRA.PTm.subst_succ]

/-- A bounded integer matrix has a code below this literal primitive-recursive bound. -/
theorem signed_table_lt_search_bound (A : Fin R → Fin N → ℤ) (M : ℕ)
    (h : ∀ i j, |A i j| ≤ (M : ℤ)) :
    Γ ⊢[PRAAx] lt (signedTable A) (signedTableSearchBound (num R) (num N) (num M)) := by
  apply Order.lt_succ_of_le
  refine vector_le_constant _ _ (fun i => vector_le_constant _ _ fun j => ?_)
  obtain ⟨lo, hi⟩ := abs_le.mp (h i j)
  have pos : (A i j).toNat ≤ M := by omega
  have neg : (-A i j).toNat ≤ M := by omega
  exact pairT_mono (num_le pos) (num_le neg)

/-- Lookup of a signed witness cell returns its literal positive and negative parts. -/
theorem signed_table_cell (A : Fin R → Fin N → ℤ) (i : Fin R) (j : Fin N) :
    Γ ⊢[PRAAx] cell (signedTable A) (num i.val) (num j.val) ≐ signedPair (A i j) :=
  (LeanProofs.IPRA.Foundations.MasterCertificate.entry_congr (vector_entry _ i) (.eqRefl _)).eqTrans
    (vector_entry _ j)

/-- The real-axis embedding of a signed witness cell reads as its signed difference. -/
theorem read_integer_scalar (q : PTm k) (e : Fin k → ℕ) :
    readGaussian (integerScalar q) e = ⟨readInteger ⟨fstT q, sndT q⟩ e, 0⟩ := by
  let a : ZT k := ⟨fstT q, sndT q⟩
  have eq := normalize_integer (Γ := []) a a one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring))
  have rep := embed_from_representation (Γ := []) (normalize a one) a one
    (normalize_preserves_value a one (le_refl one))
  have oneE : termValue (one : PTm k) e = 1 := eval_numeral 1 e
  have h := readGaussian_represented _ _ _ e rep (by rw [oneE]; exact Nat.zero_lt_one)
  rw [native,(read_code a (ZT.ofNat zero) e).1,(read_code a (ZT.ofNat zero) e).2,readInteger_nat] at h
  exact (readGaussian_congr e (embed_congr eq.eqSymm)).trans (by
    simpa only [a,oneE,StandardArithmetic.eval_zero,Nat.cast_one,Nat.cast_zero,_root_.div_one] using h)

/-- An ordinary signed integer survives the finite certificate's scalar codec exactly. -/
theorem read_signed_scalar (z : ℤ) (e : Fin k → ℕ) :
    readGaussian (integerScalar (signedPair z)) e = (z : ℂ) := by
  rw [read_integer_scalar]
  apply Complex.ext
  · change readInteger ⟨fstT (signedPair z), sndT (signedPair z)⟩ e = (z : ℝ)
    simp only [readInteger,signedPair,StandardArithmetic.eval_eq e (fst_pair _ _),
      StandardArithmetic.eval_eq e (snd_pair _ _),eval_numeral]
    have h : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
    exact_mod_cast h
  · simp

/-- The actual integer witness matrix is read back at the evaluated dimensions. -/
theorem read_signed_table (r c : PTm k) (e : Fin k → ℕ)
    (A : Fin (termValue r e) → Fin (termValue c e) → ℤ)
    (i : Fin (termValue r e)) (j : Fin (termValue c e)) :
    readGaussian (cell (integerTable (signedTable A) r c) (num i.val) (num j.val)) e = (A i j : ℂ) := by
  have h : ([] : List (Fm PTm k)) ⊢[PRAAx]
      lt (num i.val) r ⟶ lt (num j.val) c ⟶
      cell (integerTable (signedTable A) r c) (num i.val) (num j.val) ≐
        integerScalar (cell (signedTable A) (num i.val) (num j.val)) :=
    .impI (.impI (integer_at _ _ _ _ _ Prf.hyp1 Prf.hyp0))
  have val := naturalTerms_sound h e (by simp)
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using i.isLt))
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using j.isLt))
  have scalarEq : ([] : List (Fm PTm k)) ⊢[PRAAx]
      integerScalar (cell (signedTable A) (num i.val) (num j.val)) ≐ integerScalar (signedPair (A i j)) := by
    ipra_congr (integerScalar (var 0) : PTm 1) with [signed_table_cell A i j]
  exact (read_eq_of_value_eq e val).trans ((readGaussian_congr e scalarEq).trans (read_signed_scalar _ e))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedTableReading
