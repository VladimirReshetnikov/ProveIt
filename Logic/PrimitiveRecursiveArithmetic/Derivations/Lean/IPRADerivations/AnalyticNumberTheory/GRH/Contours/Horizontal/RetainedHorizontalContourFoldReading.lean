import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourKernelReading

/-! # Standard interpretation of the literal finite horizontal contour fold -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourFoldReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_le holds_lt eval_add eval_mul eval_monus eval_two eval_eq_single)
open StandardGaussian (readGaussian readGaussian_represented_model readInteger readInteger_nat read_code)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq)
open ComplexQuarticTableReading (imaginaryArgument)
open QuarticTaylorCoefficientReading (eval_anchor)
open RetainedHorizontalContourGeometry (centered rowCount)
open RetainedHorizontalContourKernel (rowWeight)
open RetainedHorizontalContourKernelReading (horizontalPoint row_weight_error)
open RetainedHorizontalContourFold (queryRows weightRows query_lookup weight_lookup)
open RetainedRightContourRootSum (perRootFold)
open RetainedRightContourFoldReading (read_perRootFold)
open scoped BigOperators Fm

variable {n : ℕ}

theorem read_centered_point (J x S a b : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (centered J x S a b) e =
      horizontalPoint (termValue x e) (termValue S e) (termValue a e) (termValue b e) -
        (QuarticTaylorApproximation.anchor (termValue J e) : ℂ) := by
  let u : ZT n := ⟨x,S*QuarticTaylorCoefficientProgram.anchor J⟩
  let v : ZT n := ⟨a,b⟩
  let z := ComplexLogarithmRemainder.code u v
  let Δ := [le one S]
  have val : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
    intro φ hm
    have eq : φ = le one S := by simpa only [Δ,List.mem_singleton] using hm
    rw [eq]
    exact (holds_le _ _ e).2 hS
  have rep := GaussianRationalHorner.ofGaussian_represents z S
    (Prf.hyp0 : Δ ⊢[PRAAx] le one S)
  change readGaussian (GaussianRationalHorner.ofGaussian z S) e = _
  rw [readGaussian_represented_model _ _ _ e (naturalTerms_sound rep e val) hS]
  dsimp only [z]
  rw [(read_code u v e).1,(read_code u v e).2]
  have hSn : (termValue S e : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp only [readInteger,u,eval_mul,eval_anchor,Nat.cast_mul,horizontalPoint,Complex.sub_re,
      Complex.natCast_re,sub_div,mul_div_cancel_left₀ _ hSn]
  · simp only [v,readInteger,imaginaryArgument,horizontalPoint,Complex.sub_im,Complex.natCast_im,_root_.sub_zero]

/-- Sum the standard readings of the actual row weights, at their
original left endpoints, against a function on the real abscissa. -/
noncomputable def sampledHorizontal (p y h S L a b : PTm n) (e : Fin n → ℕ) (g : ℝ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (termValue (rowCount S L) e),
    readGaussian (rowWeight p y h (L+num j) S a b) e*
      g (((termValue L e : ℝ)+(j : ℝ))/termValue S e)

/-- The sum over the physical root occurrences, indexed by the actual
returned root list. -/
noncomputable def horizontalPoleSum (R J a b S : PTm n) (e : Fin n → ℕ) (x : ℝ) : ℂ :=
  let t := imaginaryArgument (termValue a e) (termValue b e) (termValue S e)
  let A := QuarticTaylorApproximation.anchor (termValue J e)
  ∑ i ∈ Finset.range (termValue (length R) e),
    ((⟨x,t⟩ : ℂ)-(readGaussian (entry R (num i)) e+(A : ℂ)))⁻¹

private theorem read_query_row (J S L a b : PTm n) (e : Fin n → ℕ) (j : ℕ)
    (hS : 0 < termValue S e) (hj : j < termValue (rowCount S L) e) :
    readGaussian (entry (queryRows J S L a b) (num j)) e =
      horizontalPoint (termValue L e+j) (termValue S e) (termValue a e) (termValue b e) -
        (QuarticTaylorApproximation.anchor (termValue J e) : ℂ) := by
  have live : naturalTerms.Holds (lt (num j) (rowCount S L)) e :=
    (holds_lt _ _ e).2 (by rwa [eval_numeral])
  rw [read_eq_of_value_eq e (eval_eq_single e live (query_lookup J S L a b (num j) Prf.hyp0)),
    read_centered_point _ _ _ _ _ e hS,eval_add,eval_numeral]

private theorem read_weight_row (p y h S L a b : PTm n) (e : Fin n → ℕ) (j : ℕ)
    (hj : j < termValue (rowCount S L) e) :
    readGaussian (entry (weightRows p y h S L a b) (num j)) e =
      readGaussian (rowWeight p y h (L+num j) S a b) e := by
  have live : naturalTerms.Holds (lt (num j) (rowCount S L)) e :=
    (holds_lt _ _ e).2 (by rwa [eval_numeral])
  exact read_eq_of_value_eq e (eval_eq_single e live (weight_lookup p y h S L a b (num j) Prf.hyp0))

/-- The exact root-first fold over the literal horizontal weight table
reads as the sampled horizontal sum. Nonzero clearance is only needed
in the height coordinate, uniformly for each root occurrence. -/
theorem read_horizontal_perRootFold (p y h R J S L a b : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e)
    (hclear : ∀ i < termValue (length R) e,
      imaginaryArgument (termValue a e) (termValue b e) (termValue S e) ≠
        (readGaussian (entry R (num i)) e).im) :
    let V := queryRows J S L a b
    let W := weightRows p y h S L a b
    readGaussian (perRootFold R V W (rowCount S L)) e =
      sampledHorizontal p y h S L a b e (horizontalPoleSum R J a b S e) := by
  let V := queryRows J S L a b
  let W := weightRows p y h S L a b
  let t := imaginaryArgument (termValue a e) (termValue b e) (termValue S e)
  let A := QuarticTaylorApproximation.anchor (termValue J e)
  let r := fun i => readGaussian (entry R (num i)) e+(A : ℂ)
  let z := fun j : ℕ => (⟨((termValue L e : ℝ)+(j : ℝ))/termValue S e,t⟩ : ℂ)
  have eq (j i : ℕ) (hj : j < termValue (rowCount S L) e) :
      readGaussian (entry V (num j)) e-readGaussian (entry R (num i)) e = z j-r i := by
    rw [read_query_row J S L a b e j hS hj]
    dsimp only [z,r,horizontalPoint,t]
    rw [Nat.cast_add]
    ring
  have hne (i : ℕ) (hi : i < termValue (length R) e) (j : ℕ) (hj : j < termValue (rowCount S L) e) :
      readGaussian (entry V (num j)) e ≠ readGaussian (entry R (num i)) e := by
    apply sub_ne_zero.1
    rw [eq j i hj]
    intro hz
    have im := congrArg Complex.im hz
    simp only [z,r,Complex.sub_im,Complex.add_im,Complex.natCast_im,_root_.add_zero,Complex.zero_im] at im
    exact hclear i hi (sub_eq_zero.1 im)
  change readGaussian (perRootFold R V W (rowCount S L)) e = _
  rw [read_perRootFold R V W _ e hne,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  change (∑ i ∈ Finset.range (termValue (length R) e), readGaussian (entry W (num j)) e*
    (readGaussian (entry V (num j)) e-readGaussian (entry R (num i)) e)⁻¹) =
    readGaussian (rowWeight p y h (L+num j) S a b) e*
      (∑ i ∈ Finset.range (termValue (length R) e), (z j-r i)⁻¹)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq j i hj',read_weight_row p y h S L a b e j hj']


open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open RetainedRightContourRootSum (quotientFold)
open RetainedHorizontalContourClearanceReading (height_guard_complete read_horizontal_fold_of_true_guard)

variable {Γ : List (Fm PTm n)}

/-- The retained quotient reads as the actual sampled horizontal pole
integrand once the chosen height is separated from the returned roots. -/
theorem read_retained_horizontal_quotientFold (p y h q ordinal J k S L a b A B : PTm n)
    (e : Fin n → ℕ) (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hex : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, (termValue A e : ℝ)/termValue B e ≤
        |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
          (readGaussian (entry R (num i)) e).im|) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let V := queryRows J S L a b
    let W := weightRows p y h S L a b
    readGaussian (quotientFold (buffer q ordinal J k) V W (rowCount S L)) e =
      sampledHorizontal p y h S L a b e (horizontalPoleSum R J a b S e) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  have hs' : 0 < termValue S e := (holds_le _ _ e).1 (naturalTerms_sound hS e valid)
  have ha' : 0 < termValue A e := (holds_le _ _ e).1 (naturalTerms_sound hA e valid)
  have hb' : 0 < termValue B e := (holds_le _ _ e).1 (naturalTerms_sound hB e valid)
  have positive : (0 : ℝ) < (termValue A e : ℝ)/termValue B e := by positivity
  have hg := height_guard_complete R S a b A B e hs' hb' hex
  have ho := read_horizontal_fold_of_true_guard p y h q ordinal J k S L a b A B e valid hS hA hB hs hg
  refine ho.trans (read_horizontal_perRootFold p y h R J S L a b e hs' ?_)
  intro i hi he
  have c := hex i hi
  rw [he,_root_.sub_self,abs_zero] at c
  exact (not_le_of_gt positive) c

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourFoldReading
