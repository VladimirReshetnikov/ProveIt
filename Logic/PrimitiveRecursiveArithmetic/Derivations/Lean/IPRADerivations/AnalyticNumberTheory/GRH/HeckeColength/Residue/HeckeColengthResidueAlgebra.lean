import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthPackedProducts

/-!
# Finite algebra vector products at Hecke residue precision

The coded vector product reads the same literal multiplication tensor.
The fold stores every intermediate vector at the same residue
precision and starts with the supplied unit vector.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAlgebra

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry sequence sequence_decode subst_sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length sequence_congr_bounded)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open StandardArithmetic (eval_eq eval_eq_single eval_ap2 holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (eval_entry)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open TerminalJetResidueProducts (productCoordinate read_product_coordinate symmetricSlice product_coordinate_comm)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 260000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem subst_productCoordinate {n : ℕ} (σ : Fin k → PTm n) (q T D A B l : PTm k) :
    subst σ (productCoordinate q T D A B l) =
      productCoordinate (subst σ q) (subst σ T) (subst σ D) (subst σ A) (subst σ B) (subst σ l) := by
  simp only [productCoordinate, rem, subst_ap2, subst_pairT]
  congr 3
  change subst σ (pairT T (pairT A (pairT B l))) =
    pairT (subst σ T) (pairT (subst σ A) (pairT (subst σ B) (subst σ l)))
  simp only [subst_pairT]

/-- Two vectors constructed at the same width have equal codes when
their live entries agree. -/
theorem packed_vectors_eq_of_entries (D A B : PTm k)
    (hA : ∃ (f : PTm 2) (x : PTm k), A = sequence f D x)
    (hB : ∃ (g : PTm 2) (y : PTm k), B = sequence g D y)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] A ≐ B := by
  obtain ⟨f, x, rfl⟩ := hA
  obtain ⟨g, y, rfl⟩ := hB
  refine sequence_congr_bounded f g D x y (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D) := Prf.hyp0
  have atEntry : Δ ⊢[PRAAx] entry (sequence f (Syn.shift D) (Syn.shift x)) (var 0) ≐
      entry (sequence g (Syn.shift D) (Syn.shift y)) (var 0) := by
    simpa only [Δ, Syn.shift, subst_sequence] using h.allOpen.wk.impE live
  exact (sequence_decode f (x := Syn.shift x) live).eqSymm.eqTrans
    (atEntry.eqTrans (sequence_decode g (x := Syn.shift y) live))

private def vectorData (q T D A B : PTm k) : PTm k := pairT (pairT q T) (pairT D (pairT A B))

ipra_subst vectorData [subst_pairT]

private def vectorBody : PTm 2 :=
  productCoordinate (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

/-- Product of two residue vectors, using the supplied table at
every live coordinate. -/
def productVector (q T D A B : PTm k) : PTm k :=
  sequence vectorBody D (vectorData q T D A B)

ipra_subst productVector [subst_sequence, subst_vectorData]

theorem product_vector_length (q T D A B : PTm k) :
    Γ ⊢[PRAAx] length (productVector q T D A B) ≐ D :=
  sequence_length _ _ _

theorem product_vector_at (q T D A B l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (productVector q T D A B) l ≐ productCoordinate q T D A B l := by
  refine (sequence_decode vectorBody hl).eqTrans ?_
  simp only [vectorBody, vectorData, inst2, subst_productCoordinate, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have qt := fst_pair (Γ := Γ) (pairT q T) (pairT D (pairT A B))
  have rest := snd_pair (Γ := Γ) (pairT q T) (pairT D (pairT A B))
  have ab := (congrSnd rest).eqTrans (snd_pair D (pairT A B))
  ipra_congr (productCoordinate (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst qt).eqTrans (fst_pair q T), (congrSnd qt).eqTrans (snd_pair q T),
      (congrFst rest).eqTrans (fst_pair D (pairT A B)), (congrFst ab).eqTrans (fst_pair A B),
      (congrSnd ab).eqTrans (snd_pair A B), .eqRefl l] using [subst_productCoordinate]

/-- Symmetry of every live slice of the tensor gives commutativity
of the complete residue product codes. -/
theorem product_vector_comm (q T D A B : PTm k)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      symmetricSlice (Syn.shift T) (Syn.shift D) (var 0))) :
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D B A := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let l : PTm (k+1) := var 0
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have h' := h.allOpen.wk.impE live
  have result := (product_vector_at q' T' D' A' B' l live).eqTrans
    ((product_coordinate_comm q' T' D' A' B' l h').eqTrans (product_vector_at q' T' D' B' A' l live).eqSymm)
  simpa only [Δ, q', T', D', A', B', l, Syn.shift, subst_productVector] using result

/-- Read the literal natural residues in the specified basis of a
residue algebra. The scalar map has the given finite modulus. -/
def readResidueVector {K : Type*} [CommRing K] {q : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue q e) →+* K) (A D : PTm k)
    (basis : Fin (termValue D e) → K) : K :=
  ∑ l : Fin (termValue D e), φ (termValue (entry A (num l.val)) e) * basis l

theorem read_residue_vector_of_value_eq {K : Type*} [CommRing K] {q : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue q e) →+* K) {A B : PTm k} (D : PTm k)
    (basis : Fin (termValue D e) → K) (h : termValue A e = termValue B e) :
    readResidueVector φ A D basis = readResidueVector φ B D basis := by
  unfold readResidueVector
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_entry, eval_entry, h]

private theorem product_contraction {K : Type*} [CommRing K] {d : ℕ}
    (u v basis : Fin d → K) (T : Fin d → Fin d → Fin d → K)
    (h : ∀ i j, basis i * basis j = ∑ l, T i j l * basis l) :
    (∑ l, (∑ i, ∑ j, u i * v j * T i j l) * basis l) =
      (∑ i, u i * basis i) * ∑ j, v j * basis j := by
  calc
    _ = ∑ l, ∑ i, ∑ j, (u i * v j * T i j l) * basis l := by simp only [Finset.sum_mul]
    _ = ∑ i, ∑ l, ∑ j, (u i * v j * T i j l) * basis l := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, (u i * v j * T i j l) * basis l := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i, ∑ j, (u i * basis i) * (v j * basis j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ l, (u i * v j) * (T i j l * basis l) := by
          apply Finset.sum_congr rfl
          intro l _
          ring
        _ = (u i * v j) * ∑ l, T i j l * basis l := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [← h i j]; ring
    _ = _ := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]

/-- If the actual tensor is the multiplication table of the chosen
basis, the vector program reads as multiplication in the residue
algebra. -/
theorem product_vector_reads_mul {K : Type*} [CommRing K] {q : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue q e) →+* K) (T D A B : PTm k) (hq : 0 < termValue q e)
    (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      φ (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l) :
    readResidueVector φ (productVector q T D A B) D basis =
      readResidueVector φ A D basis * readResidueVector φ B D basis := by
  unfold readResidueVector
  refine Eq.trans ?_ (product_contraction _ _ basis _ h)
  apply Finset.sum_congr rfl
  intro l _
  have hl : naturalTerms.Holds (lt (num l.val) D) e :=
    (holds_lt _ _ e).2 (by simpa only [eval_numeral] using l.isLt)
  rw [eval_eq_single e hl (product_vector_at q T D A B (num l.val) Prf.hyp0),
    read_product_coordinate _ _ _ _ _ _ e hq]
  simp only [map_sum, map_mul]

private def foldData (q T D U x : PTm k) : PTm k :=
  pairT (pairT q T) (pairT D (pairT U x))

ipra_subst foldData [subst_pairT]

private def foldBase : PTm 1 := fstT (sndT (sndT (var 0)))

private def foldStep (body : PTm 2) : PTm 3 :=
  productVector (fstT (fstT (var 2))) (sndT (fstT (var 2))) (fstT (sndT (var 2))) (var 1)
    (inst2 body (var 0) (sndT (sndT (sndT (var 2)))))

/-- Multiply the literal factors from the scheduled body, starting
with the supplied unit vector. -/
def productFold (body : PTm 2) (q T D U N x : PTm k) : PTm k :=
  ap2 (rec2 foldBase (foldStep body)) N (foldData q T D U x)

ipra_subst productFold [subst_ap2, subst_foldData]

theorem product_fold_zero (body : PTm 2) (q T D U x : PTm k) :
    Γ ⊢[PRAAx] productFold body q T D U zero x ≐ U := by
  refine (rec2_zero foldBase (foldStep body) (foldData q T D U x)).eqTrans ?_
  simp only [foldData, foldBase, Syn.subst_var, subst_fstT, subst_sndT]
  exact (congrFst ((congrSnd (snd_pair (pairT q T) (pairT D (pairT U x)))).eqTrans
    (snd_pair D (pairT U x)))).eqTrans (fst_pair U x)

theorem product_fold_succ (body : PTm 2) (q T D U N x : PTm k) :
    Γ ⊢[PRAAx] productFold body q T D U (succ N) x ≐
      productVector q T D (productFold body q T D U N x) (inst2 body N x) := by
  refine (rec2_succ foldBase (foldStep body) N (foldData q T D U x)).eqTrans ?_
  simp only [foldStep, subst_productVector, subst_fstT, subst_sndT, subst_inst2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp only [productFold, foldData, foldStep]
  have qt := fst_pair (Γ := Γ) (pairT q T) (pairT D (pairT U x))
  have d_ux := snd_pair (Γ := Γ) (pairT q T) (pairT D (pairT U x))
  have ux := (congrSnd d_ux).eqTrans (snd_pair D (pairT U x))
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (inst2 body (var 4) (var 5)) : PTm 6)
    with [(congrFst qt).eqTrans (fst_pair q T), (congrSnd qt).eqTrans (snd_pair q T),
      (congrFst d_ux).eqTrans (fst_pair D (pairT U x)), .eqRefl _, .eqRefl N,
      (congrSnd ux).eqTrans (snd_pair U x)]

/-- Two literal product folds agree when their selected factors
agree at every live index. -/
theorem product_fold_congr_bounded (f g : PTm 2) (q T D U N x y : PTm k)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] productFold f q T D U N x ≐ productFold g q T D U N y := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let x' := Syn.shift x
  let y' := Syn.shift y
  let i : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := productFold f q' T' D' U' i x' ≐ productFold g q' T' D' U' i y'
  have atN : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simpa only [I, i, q', T', D', U', x', y', Fm.subst_eq, subst_productFold,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        (product_fold_zero (Γ := Γ) f q T D U x).eqTrans (product_fold_zero g q T D U y).eqSymm
    · refine .impI ?_
      let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
      have factorEq := h.allOpen.wk.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N))
      have productEq : Δ ⊢[PRAAx] productVector q' T' D' (productFold f q' T' D' U' i x') (inst2 f i x') ≐
          productVector q' T' D' (productFold g q' T' D' U' i y') (inst2 g i y') := by
        ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl q', .eqRefl T', .eqRefl D', (Prf.hyp0.wk : Δ ⊢[PRAAx] I), factorEq]
      have step := (product_fold_succ f q' T' D' U' i x').eqTrans
        (productEq.eqTrans (product_fold_succ g q' T' D' U' i y').eqSymm)
      simpa only [Δ, I, i, q', T', D', U', x', y', Fm.subst_eq, subst_productFold,
        subst_repl_shift, Syn.subst_var, Syn.repl_zero] using step
  simpa only [I, i, q', T', D', U', x', y', Fm.subst_eq, subst_productFold,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atN

/-- The same finite modular fold reads as the product of the
specified factors, with the specified unit. -/
theorem product_fold_reads_prod {K : Type*} [CommRing K] {q : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue q e) →+* K) (body : PTm 2) (T D U N x : PTm k)
    (hq : 0 < termValue q e) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      φ (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hU : readResidueVector φ U D basis = 1) :
    readResidueVector φ (productFold body q T D U N x) D basis =
      ∏ j ∈ Finset.range (termValue N e), readResidueVector φ (inst2 body (num j) x) D basis := by
  have numeral (s : ℕ) : readResidueVector φ (productFold body q T D U (num s) x) D basis =
      ∏ j ∈ Finset.range s, readResidueVector φ (inst2 body (num j) x) D basis := by
    induction s with
    | zero =>
      have h0 := StandardArithmetic.eval_eq e (product_fold_zero (Γ := []) body q T D U x)
      rw [num, read_residue_vector_of_value_eq φ D basis h0, hU, Finset.prod_range_zero]
    | succ s ih =>
      have hs := StandardArithmetic.eval_eq e (product_fold_succ (Γ := []) body q T D U (num s) x)
      rw [num, read_residue_vector_of_value_eq φ D basis hs, product_vector_reads_mul φ _ _ _ _ hq basis h,
        ih, Finset.prod_range_succ]
  have hCode : termValue (productFold body q T D U N x) e =
      termValue (productFold body q T D U (num (termValue N e)) x) e := by
    unfold productFold
    rw [eval_ap2, eval_ap2, eval_numeral]
  exact (read_residue_vector_of_value_eq φ D basis hCode).trans (numeral (termValue N e))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAlgebra
