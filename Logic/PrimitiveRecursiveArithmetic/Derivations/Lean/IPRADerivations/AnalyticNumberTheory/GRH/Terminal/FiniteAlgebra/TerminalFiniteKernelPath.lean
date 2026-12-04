import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteKernelMatrix

/-!
# The computed successive matrix actions of a source kernel path

The dimensions of the successive Weyl spaces and the supplied matrices of
their jet maps are part of the input. Primitive recursion keeps the
actual value vector from the previous stage and applies the next matrix
to it. The starting vector is the supplied source form value at the
initial point of the original class path.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteKernelPath

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RuntimeDeterminantPermutationReading (eval_entry entryValue)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussian (readGaussian)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector)
open TerminalFiniteAlgebraProducts (read_basis_vector_of_value_eq)
open TerminalFiniteKernelMatrix
  (basisKernelMatrix subst_basisKernelMatrix basis_kernel_matrix_length read_basis_kernel_matrix)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exact next stage uses both consecutive widths and the matrix at the
current stage, applied to the already computed value vector. -/
def kernelPathStep (T D W A j V : PTm k) : PTm k :=
  basisKernelMatrix T D (entry W j) (entry W (succ j)) (entry A j) V

ipra_subst kernelPathStep [subst_basisKernelMatrix, subst_entry, PTm.subst_succ]

private def pathData (T D W A V : PTm k) : PTm k := pairT (pairT T D) (pairT W (pairT A V))

private def startBody : PTm 1 := sndT (sndT (sndT (var 0)))

private def stepBody : PTm 3 :=
  kernelPathStep (fstT (fstT (var 2))) (sndT (fstT (var 2))) (fstT (sndT (var 2)))
    (fstT (sndT (sndT (var 2)))) (var 0) (var 1)

private def pathF : PR 2 := rec2 startBody stepBody

/-- The value vector after the specified number of actual source kernel stages. -/
def kernelPathPrefix (T D W A V m : PTm k) : PTm k := ap2 pathF m (pathData T D W A V)

theorem kernel_path_prefix_zero (T D W A V : PTm k) :
    Γ ⊢[PRAAx] kernelPathPrefix T D W A V zero ≐ V := by
  refine (rec2_zero startBody stepBody (pathData T D W A V)).eqTrans ?_
  simp only [startBody, pathData, subst_sndT, Syn.subst_var]
  have ta := snd_pair (Γ := Γ) (pairT T D) (pairT W (pairT A V))
  have av := (congrSnd ta).eqTrans (snd_pair W (pairT A V))
  exact (congrSnd av).eqTrans (snd_pair A V)

/-- The open recurrence for the actual primitive-recursive kernel product. -/
theorem kernel_path_prefix_succ (T D W A V m : PTm k) :
    Γ ⊢[PRAAx] kernelPathPrefix T D W A V (succ m) ≐
      kernelPathStep T D W A m (kernelPathPrefix T D W A V m) := by
  refine (rec2_succ startBody stepBody m (pathData T D W A V)).eqTrans ?_
  simp only [kernelPathPrefix, pathF, stepBody, pathData, subst_kernelPathStep, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have td := fst_pair (Γ := Γ) (pairT T D) (pairT W (pairT A V))
  have wa := snd_pair (Γ := Γ) (pairT T D) (pairT W (pairT A V))
  have av := (congrSnd wa).eqTrans (snd_pair W (pairT A V))
  ipra_congr (kernelPathStep (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst td).eqTrans (fst_pair T D), (congrSnd td).eqTrans (snd_pair T D),
      (congrFst wa).eqTrans (fst_pair W (pairT A V)), (congrFst av).eqTrans (fst_pair A V),
      .eqRefl _, .eqRefl _]

/-- Every noninitial stage has its declared Weyl width. -/
theorem kernel_path_prefix_succ_length (T D W A V m : PTm k) :
    Γ ⊢[PRAAx] length (kernelPathPrefix T D W A V (succ m)) ≐ entry W (succ m) := by
  have eq := kernel_path_prefix_succ (Γ := Γ) T D W A V m
  have h : Γ ⊢[PRAAx] length (kernelPathPrefix T D W A V (succ m)) ≐
      length (kernelPathStep T D W A m (kernelPathPrefix T D W A V m)) := by
    ipra_congr (length (var 0) : PTm 1) with [eq]
  exact h.eqTrans (basis_kernel_matrix_length _ _ _ _ _ _)

/-- The reference product of the original supplied kernel matrices, with a
separate Weyl width at every stage. -/
noncomputable def kernelPathReference {K : Type*} [CommRing K] (f : ℂ →+* K)
    (D W A V : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K) :
    (m : ℕ) → Fin (termValue (entry W (num m)) e) → K
  | 0, i => readBasisVector f (entry V (num i.val)) D e basis
  | m + 1, i => ∑ j : Fin (termValue (entry W (num m)) e),
      readBasisVector f (entry (entry (entry A (num m)) (num i.val)) (num j.val)) D e basis *
        kernelPathReference f D W A V e basis m j

private theorem read_entry_value_congr (P Q i : PTm k) (e : Fin k → ℕ)
    (h : termValue P e = termValue Q e) :
    termValue (entry P i) e = termValue (entry Q i) e :=
  (eval_entry P i e).trans ((congrArg (fun u => entryValue u (termValue i e)) h).trans (eval_entry Q i e).symm)

/-- The standard reading of the literal kernel recursion is the successive
family of matrix products at every stage. -/
theorem read_kernel_path_prefix {K : Type*} [CommRing K] (f : ℂ →+* K)
    (T D W A V : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      f (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (m : ℕ) (i : Fin (termValue (entry W (num m)) e)) :
    readBasisVector f (entry (kernelPathPrefix T D W A V (num m)) (num i.val)) D e basis =
      kernelPathReference f D W A V e basis m i := by
  induction m with
  | zero =>
    have code := StandardArithmetic.eval_eq e (kernel_path_prefix_zero (Γ := []) T D W A V)
    change termValue (kernelPathPrefix T D W A V (num 0)) e = termValue V e at code
    exact read_basis_vector_of_value_eq f D e basis
      (read_entry_value_congr (kernelPathPrefix T D W A V (num 0)) V (num i.val) e code)
  | succ m ih =>
    have code := StandardArithmetic.eval_eq e (kernel_path_prefix_succ (Γ := []) T D W A V (num m))
    change termValue (kernelPathPrefix T D W A V (num (m+1))) e =
      termValue (kernelPathStep T D W A (num m) (kernelPathPrefix T D W A V (num m))) e at code
    have hAt := read_entry_value_congr (kernelPathPrefix T D W A V (num (m+1)))
      (kernelPathStep T D W A (num m) (kernelPathPrefix T D W A V (num m))) (num i.val) e code
    refine (read_basis_vector_of_value_eq f D e basis hAt).trans ?_
    have step := read_basis_kernel_matrix f T D (entry W (num m)) (entry W (num (m+1)))
      (entry A (num m)) (kernelPathPrefix T D W A V (num m)) e basis h i
    refine step.trans ?_
    change (∑ j : Fin (termValue (entry W (num m)) e),
      readBasisVector f (entry (entry (entry A (num m)) (num i.val)) (num j.val)) D e basis *
        readBasisVector f (entry (kernelPathPrefix T D W A V (num m)) (num j.val)) D e basis) =
      ∑ j : Fin (termValue (entry W (num m)) e),
        readBasisVector f (entry (entry (entry A (num m)) (num i.val)) (num j.val)) D e basis *
          kernelPathReference f D W A V e basis m j
    exact Finset.sum_congr rfl fun j _ => congrArg
      ((readBasisVector f (entry (entry (entry A (num m)) (num i.val)) (num j.val)) D e basis) * ·) (ih j)

private theorem width_at_value (W m : PTm k) (e : Fin k → ℕ) :
    termValue (entry W m) e = termValue (entry W (num (termValue m e))) e := by
  simp only [eval_entry, eval_numeral]

/-- The same reference product reads the actual path prefix also at an
open stage term. The output coordinate is transported across the equality
of the two declared widths. -/
theorem read_kernel_path_prefix_at {K : Type*} [CommRing K] (f : ℂ →+* K)
    (T D W A V m : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      f (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (i : Fin (termValue (entry W m) e)) :
    readBasisVector f (entry (kernelPathPrefix T D W A V m) (num i.val)) D e basis =
      kernelPathReference f D W A V e basis (termValue m e) (i.cast (width_at_value W m e)) := by
  have code : termValue (kernelPathPrefix T D W A V m) e =
      termValue (kernelPathPrefix T D W A V (num (termValue m e))) e := by
    unfold kernelPathPrefix
    rw [StandardArithmetic.eval_ap2, StandardArithmetic.eval_ap2, eval_numeral]
  have eq := read_entry_value_congr (kernelPathPrefix T D W A V m)
    (kernelPathPrefix T D W A V (num (termValue m e))) (num i.val) e code
  exact (read_basis_vector_of_value_eq f D e basis eq).trans
    (read_kernel_path_prefix f T D W A V e basis h (termValue m e) (i.cast (width_at_value W m e)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteKernelPath
