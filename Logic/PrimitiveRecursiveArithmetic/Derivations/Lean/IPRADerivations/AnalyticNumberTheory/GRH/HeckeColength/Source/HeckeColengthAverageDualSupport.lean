import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitGenerators
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageDualMatrix
import IPRADerivations.Foundations.RuntimeWordAppend

/-! The native dual action uses a column of the actual large-weight
Schur orbit whenever its input tensor word is eligible. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualSupport

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)
open HeckeColengthAssignmentHistogram (assignmentCount)
open HeckeColengthAverageDualMatrix (monomialDualMatrix monomial_dual_matrix_at)
open HeckeColengthAverageOrbitIncidence (orbitIncidenceBit orbitRowMultiplicity orbit_incidence_row_multiplicity)
open HeckeColengthAverageMomentWeight (momentProfile momentWeight)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix orbit_generator_matrix_at largeTensorWeightBit
  subst_largeTensorWeightBit)
open HeckeColengthAverageOrbitWords (orbitWordIncidence subst_orbitWordIncidence twoBlockWord)
open HeckeColengthExponentWords (exponentWords exponentCount)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthSelectedDeterminant (residueWordVector)

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exact address of the original generator with the given tensor
word and retained monomial. Both coordinates remain in source order. -/
theorem orbit_generator_word_at (K d a r t i j m : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (pw K d)) (hj : Γ ⊢[PRAAx] lt j (pw K d))
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d))) :
    let P := momentProfile K d
    let N := exponentCount P
    let M := entry (exponentWords P) m
    Γ ⊢[PRAAx] cell (orbitGeneratorMatrix K d a r t) i (N*j+m) ≐
      largeTensorWeightBit K d a r t j * orbitWordIncidence K d r i j M := by
  intro P N M
  let s := pw K d
  let c := N*j+m
  have more : Γ ⊢[PRAAx] le one N := le_trans (Order.succ_le_succ (zero_le m)) hm
  have address : Γ ⊢[PRAAx] j*N+m ≐ c := congrAdd (mul_comm j N) (.eqRefl m)
  have live : Γ ⊢[PRAAx] lt c (s*N) := lt_congr address (.eqRefl _) (Order.mul_add_lt_mul hj hm)
  have div := divide_unique N c j m more (.eqRefl c) hm
  have read := orbit_generator_matrix_at K d a r t i c hi live
  refine read.eqTrans ?_
  have hM := entry_congr (.eqRefl (exponentWords P)) div.andE₂
  let F : PTm 8 := largeTensorWeightBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 6) *
    orbitWordIncidence (var 0) (var 1) (var 3) (var 5) (var 6) (var 7)
  let data : Fin 8 → EqPair Γ := ![⟨K,K,.eqRefl K⟩,⟨d,d,.eqRefl d⟩,⟨a,a,.eqRefl a⟩,⟨r,r,.eqRefl r⟩,
    ⟨t,t,.eqRefl t⟩,⟨i,i,.eqRefl i⟩,⟨_,_,div.andE₁⟩,⟨_,_,hM⟩]
  have h3 : data 3 = ⟨r,r,.eqRefl r⟩ := rfl
  have h4 : data 4 = ⟨t,t,.eqRefl t⟩ := rfl
  have hp := eqCongrPairs F data
  simp only [F, PTm.subst_mul, subst_largeTensorWeightBit, subst_orbitWordIncidence, Syn.subst_var,
    h3, h4, data, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec8_5, vec8_6, vec8_7] at hp
  exact hp

/-- On an eligible input tensor word, the weighted dual column is
exactly its corresponding generated orbit column in the common packet. -/
theorem monomial_dual_column_from_orbit_at (R K d a r t p h f m i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (pw K d)) (hj : Γ ⊢[PRAAx] lt j (pw K d))
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d)))
    (hl : Γ ⊢[PRAAx] lt l (width R))
    (eligible : Γ ⊢[PRAAx] largeTensorWeightBit K d a r t j ≐ one) :
    let N := exponentCount (momentProfile K d)
    let η := momentWeight K d m p h f
    let G := orbitGeneratorMatrix K d a r t
    Γ ⊢[PRAAx] entry (cell (monomialDualMatrix R K d r p h f m) i j) l ≐
      rem ((η * cell G i (N*j+m)) * entry (unitVector R) l) (modulus R) := by
  intro N η G
  let M := entry (exponentWords (momentProfile K d)) m
  let u := entry (unitVector R) l
  let q := modulus R
  let b := orbitWordIncidence K d r i j M
  have read : Γ ⊢[PRAAx] cell G i (N*j+m) ≐ b := by
    exact (orbit_generator_word_at K d a r t i j m hi hj hm).eqTrans
      ((congrMul eligible (.eqRefl b)).eqTrans (one_mul b))
  exact (monomial_dual_matrix_at R K d r p h f m i j l hi hj hl).eqTrans
    (congrAp2 remF (congrMul (congrMul (.eqRefl η) read.eqSymm) (.eqRefl u)) (.eqRefl q))

/-- The same dual entry is zero when its requested orbit incidence fails. -/
theorem monomial_dual_coordinate_zero_of_incidence (R K d r p h f m i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (pw K d)) (hj : Γ ⊢[PRAAx] lt j (pw K d))
    (hl : Γ ⊢[PRAAx] lt l (width R))
    (absent : Γ ⊢[PRAAx] orbitWordIncidence K d r i j (entry (exponentWords (momentProfile K d)) m) ≐ zero) :
    Γ ⊢[PRAAx] entry (cell (monomialDualMatrix R K d r p h f m) i j) l ≐ zero := by
  let η := momentWeight K d m p h f
  let u := entry (unitVector R) l
  let q := modulus R
  have mul := (congrMul (.eqRefl η) absent).eqTrans (mul_zero η)
  exact (monomial_dual_matrix_at R K d r p h f m i j l hi hj hl).eqTrans
    ((congrAp2 remF ((congrMul mul (.eqRefl u)).eqTrans (zero_mul u)) (.eqRefl q)).eqTrans (rem_zero q))

/-- A bad monomial's dual operator has every column in the original
large-weight generating family. Each column is its literal generator
at `N*j+m`, scaled by the actual moment weight in the common residue basis. -/
theorem monomial_dual_bad_row_weight_at (R K d a r t p h f m i j l : PTm k)
    (hK : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] lt a K) (hr : Γ ⊢[PRAAx] lt r K)
    (hi : Γ ⊢[PRAAx] lt i (pw K d)) (hj : Γ ⊢[PRAAx] lt j (pw K d))
    (hm : Γ ⊢[PRAAx] lt m (exponentCount (momentProfile K d)))
    (hl : Γ ⊢[PRAAx] lt l (width R)) :
    let P := momentProfile K d
    let N := exponentCount P
    let M := entry (exponentWords P) m
    let A := residueWordVector (succ (succ d)) (K*K) M
    let η := momentWeight K d m p h f
    let G := orbitGeneratorMatrix K d a r t
    (Γ ⊢[PRAAx] lt (t + orbitRowMultiplicity K A a) (orbitRowMultiplicity K A r)) →
    (Γ ⊢[PRAAx] entry (cell (monomialDualMatrix R K d r p h f m) i j) l ≐
      rem ((η * cell G i (N*j+m)) * entry (unitVector R) l) (modulus R)) := by
  intro P N M A η G bad
  let B := twoBlockWord K r
  let b := orbitWordIncidence K d r i j M
  let W := largeTensorWeightBit K d a r t j
  let u := entry (unitVector R) l
  let q := modulus R
  have cases : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one) := by
    unfold b orbitWordIncidence orbitIncidenceBit
    exact LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases _ _
  refine .orE cases ?_ ?_
  · let Δ := (b ≐ zero) :: Γ
    have left := monomial_dual_coordinate_zero_of_incidence R K d r p h f m i j l hi.wk hj.wk hl.wk
      (Prf.hyp0 : Δ ⊢[PRAAx] b ≐ zero)
    have col : Δ ⊢[PRAAx] cell G i (N*j+m) ≐ zero :=
      (orbit_generator_word_at K d a r t i j m hi.wk hj.wk hm.wk).eqTrans
        ((congrMul (.eqRefl W) Prf.hyp0).eqTrans (mul_zero W))
    have right : Δ ⊢[PRAAx] rem ((η * cell G i (N*j+m)) * u) q ≐ zero := by
      have product := (congrMul (.eqRefl η) col).eqTrans (mul_zero η)
      exact (congrAp2 remF ((congrMul product (.eqRefl u)).eqTrans (zero_mul u)) (.eqRefl q)).eqTrans (rem_zero q)
    exact left.eqTrans right.eqSymm
  · let Δ := (b ≐ one) :: Γ
    have incident : Δ ⊢[PRAAx] orbitIncidenceBit K d (residueWordVector K d i) (residueWordVector K d j) A B ≐ one := Prf.hyp0
    have ca := orbit_incidence_row_multiplicity K d i j A B a hK.wk ha.wk incident
    have cr := orbit_incidence_row_multiplicity K d i j A B r hK.wk hr.wk incident
    have high : Δ ⊢[PRAAx] lt (t + assignmentCount K d j a) (assignmentCount K d j r) :=
      lt_congr (congrAdd (.eqRefl t) ca) cr bad.wk
    have live : Δ ⊢[PRAAx] W ≐ one := eqb_of_eq high
    exact monomial_dual_column_from_orbit_at R K d a r t p h f m i j l hi.wk hj.wk hm.wk hl.wk live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualSupport
