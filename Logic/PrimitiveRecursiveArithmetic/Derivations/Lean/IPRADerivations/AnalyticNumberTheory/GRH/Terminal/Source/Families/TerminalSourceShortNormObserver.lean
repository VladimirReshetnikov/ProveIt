import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortObserver
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectedCoordinateVariation

/-!
# The fast name of an original source column norm

The diagonal of the stacked filling Gram matrix is the original class sum.
The determinant observation clock also pays for the variation of one Gram
cell. Each norm sample therefore uses the same coordinate table as the
determinant sample at that precision.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortNormObserver

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceShortObserver (rowData subst_rowData tables table_at sourceClock
  subst_sourceClock stacked_observations)
open TerminalSourceShortNorm (stackedRows subst_stackedRows sourceShortNorm subst_sourceShortNorm
  source_short_norm_at)
open TerminalSourceShortRowsVariation (classEntriesBounded classEntriesClose)
open TerminalSourceProjectedCoordinates (projectedCoordinates)
open TerminalSourceProjectedCoordinateVariation (projectionObserverF projectionObserverData projectionPacketBounds
  projectionPacketDistances projection_observer_at projection_observer_inputs)
open GaussianSignedNameExponentialOrder (realSamples)
open TerminalWeightedGramObserver (data subst_data tablesBounded tablesRegular subst_tablesBounded
  subst_tablesRegular table_bound_at table_error_at amplification clock)
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalRowGramVariation (entriesBounded weighted_gram_entry_distance unit_weights_bounded)
open TerminalRowGramDiagonal (diagonalValue weighted_gram_diagonal_value)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarColumnSelection (cell_congr)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianCharacteristicPrecisionShift (shifted_distance)
open GaussianRootSchedule (binary_length_correct)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianEuclideanDistanceName (pointCN)
open RationalGaussianEmbedding (embed embed_congr embed_canonical embed_axis axis_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

def observe (a : PR 2) (p b k j K z : PTm n) : PTm n :=
  cell (weightedGram unitWeight (ap2 a (p+K) z) b k zero) j j

private def observationBody (a : PR 2) (p d : PTm n) : PTm n :=
  observe a p (fstT (fstT d)) (sndT (fstT d)) (fstT (sndT d))
    (fstT (sndT (sndT d))) (sndT (sndT (sndT d)))

/-- The primitive recursive norm observer of a stacked table program. -/
def nameF (a : PR 2) : PR 2 := PTm.toPR (observationBody a (var 0) (var 1))

ipra_subst observe [subst_cell, subst_weightedGram, PTm.subst_zero]
ipra_subst observationBody

theorem sample_at (a : PR 2) (p b k j K z : PTm n) :
    Γ ⊢[PRAAx] ap2 (nameF a) p (data b k j K z) ≐ observe a p b k j K z := by
  let d := data b k j K z
  have run : Γ ⊢[PRAAx] ap2 (nameF a) p d ≐ observationBody a p d := by
    simpa [nameF, ap2] using toPR_eq (Γ := Γ) (observationBody a (var 0) (var 1) : PTm 2) ![p,d]
  have l : Γ ⊢[PRAAx] fstT d ≐ pairT b k := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT d ≐ pairT j (pairT K z) := snd_pair _ _
  apply run.eqTrans
  unfold observationBody
  ipra_congr (observe a (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl p, l.fstE, l.sndE, r.fstE, r.sndE.fstE, r.sndE.sndE] using [subst_observe]

/-- For a valid column, the determinant's clock pays the smaller diagonal error. -/
private theorem diagonal_clock (b k R C j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] le (b*(R+R)*C) (unit (clock b k R one C)) := by
  let B := b*(one*(R*R))
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le j) hj
  have hf : Γ ⊢[PRAAx] le one (factorial k) :=
    Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Primes.fact_pos k)
  have hp := pw_one_le (le_of_eq_add (Γ := Γ) (d := B) (by ipra_ring : Γ ⊢[PRAAx] B+one ≐ one+B)) (pred k)
  have htwo : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have β := le_mul_mono (le_mul_mono (le_mul_mono (pw_one_le htwo k) hf) hk) hp
  have hs : Γ ⊢[PRAAx] le one (sensitivity k B) := le_congr (by ipra_ring) (.eqRefl _) β
  have step : Γ ⊢[PRAAx] le (b*(R+R)*C) (amplification b k R one*C) := by
    refine le_congr (a := one*(b*(R+R)*C)) (b := sensitivity k B*(b*(R+R)*C)) (by ipra_ring) ?_
      (mul_le_mul_right (b*(R+R)*C) hs)
    unfold amplification B
    ipra_ring
  exact le_trans step (binary_length_correct _).andE₁

private theorem sample_distance (a : PR 2) (p t b k j R C z : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hb : Γ ⊢[PRAAx] tablesBounded a b k R z)
    (hr : Γ ⊢[PRAAx] tablesRegular a b k C z) :
    let d := data b k j (clock b k R one C) z
    Γ ⊢[PRAAx] distanceBounded (ap2 (nameF a) p d) (ap2 (nameF a) t d)
      (unit p+unit t) (unit p*unit t) := by
  intro d
  let K := clock b k R one C
  let u := p+K
  let v := t+K
  have positive := positive_product (Γ := Γ) _ _ (unit_positive u) (unit_positive v)
  have raw := weighted_gram_entry_distance unitWeight (ap2 a u z) (ap2 a v z) b k zero R one
    (C*(unit u+unit v)) (unit u*unit v) j j positive
    (table_bound_at a u b k R z hb) (table_bound_at a v b k R z hb)
    (table_error_at a u v b k C z hr) (unit_weights_bounded b zero) hj hj
  have fast := shifted_distance _ _ _ p t K (diagonal_clock b k R C j hj)
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) raw)
  exact distance_congr (sample_at a p b k j K z).eqSymm (sample_at a t b k j K z).eqSymm
    (.eqRefl _) (.eqRefl _) fast

/-- The computed observer is a fast complex name at any valid column. -/
theorem name_regular (a : PR 2) (b k j R C z : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hb : Γ ⊢[PRAAx] tablesBounded a b k R z)
    (hr : Γ ⊢[PRAAx] tablesRegular a b k C z) :
    Γ ⊢[PRAAx] pointCN (nameF a) (data b k j (clock b k R one C) z) := by
  refine .allI (.allI ?_)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  have hj' : Δ ⊢[PRAAx] lt (sh j) (sh k) := Order.shift_lt (Order.shift_lt hj)
  have hb' : Δ ⊢[PRAAx] tablesBounded a (sh b) (sh k) (sh R) (sh z) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_tablesBounded] using hb.shift.shift
  have hr' : Δ ⊢[PRAAx] tablesRegular a (sh b) (sh k) (sh C) (sh z) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_tablesRegular] using hr.shift.shift
  simpa only [pointCN, Δ, sh, Syn.shift, subst_data, TerminalWeightedGramObserver.subst_clock,
    PTm.subst_succ, PTm.subst_zero, unit, GaussianEuclideanPointDistance.unit] using
    sample_distance a (var 1) (var 0) (sh b) (sh k) (sh j) (sh R) (sh C) (sh z) hj' hb' hr'

/-- Data for the original source norm of column `j`, at the determinant's clock. -/
def sourceData (F c b N k S R C z j : PTm n) : PTm n :=
  data (b*c) k j (sourceClock b c N k S R C) (rowData F c b N k z)

ipra_subst sourceData [subst_data, subst_sourceClock, subst_rowData, PTm.subst_mul]

/-- A sample is the exact real-axis embedding of the original class-summed norm. -/
theorem source_sample_at (a : PR 2) (p F c b N k S R C z j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j k) :
    let X := ap2 a (p+sourceClock b c N k S R C) z
    Γ ⊢[PRAAx] ap2 (nameF (tables a)) p (sourceData F c b N k S R C z j) ≐
      embed (sourceShortNorm F X c b N k j) := by
  intro X
  let K := sourceClock b c N k S R C
  let A := stackedRows F X c b N k
  have rows := table_at (Γ := Γ) a (p+K) F c b N k z
  have same : Γ ⊢[PRAAx] weightedGram unitWeight (ap2 (tables a) (p+K) (rowData F c b N k z))
      (b*c) k zero ≐ weightedGram unitWeight A (b*c) k zero := by
    ipra_congr (weightedGram unitWeight (var 0) (var 1) (var 2) zero : PTm 3)
      with [rows, .eqRefl _, .eqRefl _] using [subst_weightedGram, PTm.subst_zero]
  exact (sample_at (tables a) p (b*c) k j K (rowData F c b N k z)).eqTrans
    ((cell_congr same (.eqRefl _) (.eqRefl _)).eqTrans
      ((weighted_gram_diagonal_value unitWeight A (b*c) k zero j hj).eqTrans
        (embed_congr (source_short_norm_at F X c b N k j hb hj).eqSymm)))

/-- The real sample preserves the original rational code exactly. -/
theorem source_real_sample_at (a : PR 2) (p F c b N k S R C z j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] fstT (ap2 (nameF (tables a)) p (sourceData F c b N k S R C z j)) ≐
      sourceShortNorm F (ap2 a (p+sourceClock b c N k S R C) z) c b N k j := by
  let X := ap2 a (p+sourceClock b c N k S R C) z
  let d := diagonalValue unitWeight (stackedRows F X c b N k) (b*c) zero j
  have e := source_short_norm_at F X c b N k j hb hj
  have fixed : Γ ⊢[PRAAx] fstT (embed d) ≐ d :=
    (fst_pair _ _).eqTrans
      (RationalNormalForm.well_formed_unique _ _ (RationalArithmetic.recode_guard d)
        (RationalFiniteSum.sum_well_formed _ _ _)
        (RationalGaussianEmbedding.rational_cross _ _ (RationalArithmetic.recode_equal d)))
  exact (congrFst (source_sample_at a p F c b N k S R C z j hb hj)).eqTrans
    (((congrFst (embed_congr e)).eqTrans fixed).eqTrans e.eqSymm)

/-- The original coordinate-entry bounds give regularity of the constructed norm name. -/
theorem source_name_regular (a : PR 2) (F c b N k S R C z j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j k)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (bound : Γ.map Fm.shift ⊢[PRAAx] classEntriesBounded (ap2 a (var 0) (Syn.shift z))
      (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift R))
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] classEntriesClose
      (ap2 a (var 1) (Syn.shift (Syn.shift z))) (ap2 a (var 0) (Syn.shift (Syn.shift z)))
      (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift k))
      (Syn.shift (Syn.shift C)*(unit (var 1)+unit (var 0))) (unit (var 1)*unit (var 0))) :
    Γ ⊢[PRAAx] pointCN (nameF (tables a)) (sourceData F c b N k S R C z j) := by
  have obs := stacked_observations a F c b N k S R C z hb hf bound error
  exact name_regular (tables a) (b*c) k j (N*(S*R)) (N*(S*C)) (rowData F c b N k z)
    hj obs.andE₁ obs.andE₂


/-- Every exact norm sample is a canonical point on the real axis. -/
theorem source_real_samples (a : PR 2) (F c b N k S R C z j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] realSamples (nameF (tables a)) (sourceData F c b N k S R C z j) := by
  refine .allI ?_
  let sh (x : PTm n) := Syn.shift x
  have e := source_sample_at (Γ := Γ.map Fm.shift) a (var 0) (sh F) (sh c) (sh b) (sh N)
    (sh k) (sh S) (sh R) (sh C) (sh z) (sh j) (Order.shift_one_le hb) (Order.shift_lt hj)
  simpa only [realSamples, sh, Syn.shift, subst_sourceData] using
    Prf.andI (GaussianRationalHorner.canonical_congr e (embed_canonical _))
      (axis_congr e.eqSymm (embed_axis _))

/-- Supply the read and regularity premises for an open source column, at the
same precision and coordinate table used by the determinant cap. -/
theorem source_norm_observations (a : PR 2) (p F c b N k S R C z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (bounds : Γ ⊢[PRAAx] tablesBounded (tables a) (b*c) k (N*(S*R)) (rowData F c b N k z))
    (variation : Γ ⊢[PRAAx] tablesRegular (tables a) (b*c) k (N*(S*C)) (rowData F c b N k z)) :
    let sh (x : PTm n) := Syn.shift x
    let d := sourceData (sh F) (sh c) (sh b) (sh N) (sh k) (sh S) (sh R) (sh C) (sh z) (var 0)
    let X := ap2 a (p+sourceClock b c N k S R C) z
    (Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh k) ⟶ fstT (ap2 (nameF (tables a)) (sh p) d) ≐
      sourceShortNorm (sh F) (sh X) (sh c) (sh b) (sh N) (sh k) (var 0)) ∧
    (Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (sh k) ⟶ pointCN (nameF (tables a)) d) := by
  intro sh d X
  let Δ := lt (var 0) (sh k) :: Γ.map Fm.shift
  have j : Δ ⊢[PRAAx] lt (var 0) (sh k) := Prf.hyp0
  refine ⟨.impI ?_, .impI ?_⟩
  · simpa only [Δ, d, X, sh, Syn.shift, subst_ap2, PTm.subst_add, subst_sourceClock] using
      source_real_sample_at a (sh p) (sh F) (sh c) (sh b) (sh N) (sh k)
        (sh S) (sh R) (sh C) (sh z) (var 0) (Order.shift_one_le hb).wk j
  · have bounded : Δ ⊢[PRAAx] tablesBounded (tables a) (sh b*sh c) (sh k)
        (sh N*(sh S*sh R)) (rowData (sh F) (sh c) (sh b) (sh N) (sh k) (sh z)) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_tablesBounded, subst_rowData, PTm.subst_mul]
        using bounds.shift.wk
    have close : Δ ⊢[PRAAx] tablesRegular (tables a) (sh b*sh c) (sh k)
        (sh N*(sh S*sh C)) (rowData (sh F) (sh c) (sh b) (sh N) (sh k) (sh z)) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_tablesRegular, subst_rowData, PTm.subst_mul]
        using variation.shift.wk
    exact name_regular (tables a) (sh b*sh c) (sh k) (var 0) (sh N*(sh S*sh R))
      (sh N*(sh S*sh C)) (rowData (sh F) (sh c) (sh b) (sh N) (sh k) (sh z)) j bounded close


/-- Read the original packet, form its projected coordinates, and read the
class-summed squared norm at the same clock as the determinant. -/
theorem projected_source_real_sample_at (a : PR 2) (p F c b N k q S R A B z j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j k) :
    let r := q*(R*q)
    let v := q*(A*q+R*B)
    let P := ap2 a (p+sourceClock b c N k S r v) z
    Γ ⊢[PRAAx] fstT (ap2 (nameF (tables (projectionObserverF a))) p
      (sourceData F c b N k S r v (projectionObserverData c N k q z) j)) ≐
        sourceShortNorm F (projectedCoordinates P c N k q) c b N k j := by
  intro r v P
  apply (source_real_sample_at (projectionObserverF a) p F c b N k S r v
    (projectionObserverData c N k q z) j hb hj).eqTrans
  ipra_congr (sourceShortNorm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl _, projection_observer_at a (p+sourceClock b c N k S r v) c N k q z,
      .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _] using [subst_sourceShortNorm]

/-- The original input and coefficient bounds certify the compiled projected
norm's regularity, at every valid column and the shared observation clock. -/
theorem projected_source_name_regular (a : PR 2) (F c b N k q S R A B z j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j k)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (bound : Γ.map Fm.shift ⊢[PRAAx] projectionPacketBounds (ap2 a (var 0) (Syn.shift z))
      (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift q) (Syn.shift R))
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] projectionPacketDistances
      (ap2 a (var 1) (Syn.shift (Syn.shift z))) (ap2 a (var 0) (Syn.shift (Syn.shift z)))
      (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift q))
      (Syn.shift (Syn.shift A)*(unit (var 1)+unit (var 0))) (Syn.shift (Syn.shift B)*(unit (var 1)+unit (var 0)))
      (unit (var 1)*unit (var 0))) :
    Γ ⊢[PRAAx] pointCN (nameF (tables (projectionObserverF a)))
      (sourceData F c b N k S (q*(R*q)) (q*(A*q+R*B)) (projectionObserverData c N k q z) j) := by
  have h := projection_observer_inputs a c N k q R A B z bound error
  exact source_name_regular (projectionObserverF a) F c b N k S (q*(R*q)) (q*(A*q+R*B))
    (projectionObserverData c N k q z) j hb hj hf h.1 h.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortNormObserver
