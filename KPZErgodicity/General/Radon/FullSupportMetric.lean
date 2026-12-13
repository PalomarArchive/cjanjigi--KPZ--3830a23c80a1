module

public import KPZErgodicity.General.Radon.VagueMetric
public import KPZErgodicity.Frozen.AppendixD.DFullSupport

/-!
The full-support metric in `lem:subspace`: rational atomic perturbations,
reciprocal limits and agreement with the vague subspace topology.
-/

@[expose] public section

namespace KPZErgodicity.Measure

open MeasureTheory Filter Topology TopologicalSpace
open scoped CompactlySupported NNReal ENNReal

/-- The reciprocal-coordinate distance in `lem:subspace`. -/
noncomputable abbrev dFullSupport (φ : QuotientTestFamily) (μ ν : FullSupportMeasure) : ℝ :=
  AppendixD.dFullSupport φ μ ν

/-- Positive test integrals characterize full support, for `lem:subspace`. -/
theorem full_support_test_iff (φ : QuotientTestFamily) (ν : PositiveRadonMeasure) :
    ν.1.support = Set.univ ↔ ∀ j, 0 < (testIntegral ν (φ.1 j)).1 := by
  constructor
  · intro hs j
    -- A nonzero continuous test has a nonempty open support.
    have hn : (Function.support (φ.1 j)).Nonempty := by
      by_contra h
      apply φ.2.2.2.1 j
      ext x
      exact Function.notMem_support.mp (fun hx => h ⟨x, hx⟩)
    obtain ⟨x, hx⟩ := hn
    have hxν : x ∈ ν.1.support := by rw [hs]; exact Set.mem_univ x
    have hp : 0 < ν.1 (Function.support (φ.1 j)) :=
      (Measure.mem_support_iff_forall x).mp hxν _
        ((φ.1 j).continuous.isOpen_support.mem_nhds hx)
    exact (integral_pos_iff_support_of_nonneg (φ.2.1 j)
      (testIntegral ν (φ.1 j)).2.1).mpr hp
  · intro hp
    -- Every neighborhood contains an interval-supported test with positive integral.
    apply Set.eq_univ_of_forall
    intro x
    apply (Measure.mem_support_iff_forall x).mpr
    intro U hU
    obtain ⟨a, b, hx, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨j, hj⟩ := φ.2.2.2.2 a b (hx.1.trans hx.2)
    have hjp := (integral_pos_iff_support_of_nonneg (φ.2.1 j)
      (testIntegral ν (φ.1 j)).2.1).mp (hp j)
    exact hjp.trans_le (measure_mono ((subset_tsupport (φ.1 j)).trans (hj.trans habU)))

private theorem distance_series (φ : QuotientTestFamily) (μ ν : FullSupportMeasure) :
    dFullSupport φ μ ν = ∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) *
      min 1 (|(testIntegral μ.1 (φ.1 j)).1 - (testIntegral ν.1 (φ.1 j)).1| +
        |1 / (testIntegral μ.1 (φ.1 j)).1 - 1 / (testIntegral ν.1 (φ.1 j)).1|) := by
  simp only [dFullSupport, AppendixD.dFullSupport, min_comm]

/-- The full-support distance dominates the ambient vague distance term by term,
as used in the Cauchy and topology steps of `lem:subspace`. -/
theorem dPositiveRadon_le_dFullSupport (φ : QuotientTestFamily) (μ ν : FullSupportMeasure) :
    dPositiveRadon φ μ.1 ν.1 ≤ dFullSupport φ μ ν := by
  change (∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) *
    min (|(testIntegral μ.1 (φ.1 j)).1 - (testIntegral ν.1 (φ.1 j)).1|) 1) ≤ _
  simp only [min_comm, distance_series]
  apply Summable.tsum_le_tsum
  · intro j
    exact mul_le_mul_of_nonneg_left
      (min_le_min_left 1 (le_add_of_nonneg_right (abs_nonneg _)))
      (GreensCDRP.two_zpow_neg_succ_pos j).le
  · exact GreensCDRP.summable_two_zpow_neg_succ_mul
      (fun _ => le_min zero_le_one (abs_nonneg _)) (fun _ => min_le_left _ _)
  · exact GreensCDRP.summable_two_zpow_neg_succ_mul
      (fun _ => le_min zero_le_one (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      (fun _ => min_le_left _ _)

private theorem coordinate_le (φ : QuotientTestFamily) (μ ν : FullSupportMeasure) (j : ℕ) :
    (2 : ℝ) ^ (-(j + 1 : ℤ)) *
      min 1 (|(testIntegral μ.1 (φ.1 j)).1 - (testIntegral ν.1 (φ.1 j)).1| +
        |1 / (testIntegral μ.1 (φ.1 j)).1 - 1 / (testIntegral ν.1 (φ.1 j)).1|) ≤
      dFullSupport φ μ ν := by
  rw [distance_series]
  exact GreensCDRP.term_le_tsum_two_zpow_mul_min_one
    (t := fun i => |(testIntegral μ.1 (φ.1 i)).1 - (testIntegral ν.1 (φ.1 i)).1| +
      |1 / (testIntegral μ.1 (φ.1 i)).1 - 1 / (testIntegral ν.1 (φ.1 i)).1|)
    (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) j

private theorem integral_coordinate_le (φ : QuotientTestFamily) (μ ν : FullSupportMeasure) (j : ℕ) :
    (2 : ℝ) ^ (-(j + 1 : ℤ)) *
      min 1 (|(testIntegral μ.1 (φ.1 j)).1 - (testIntegral ν.1 (φ.1 j)).1|) ≤
      dFullSupport φ μ ν :=
  (mul_le_mul_of_nonneg_left (min_le_min_left 1 (le_add_of_nonneg_right (abs_nonneg _)))
    (GreensCDRP.two_zpow_neg_succ_pos j).le).trans (coordinate_le φ μ ν j)

private theorem inverse_coordinate_le (φ : QuotientTestFamily) (μ ν : FullSupportMeasure) (j : ℕ) :
    (2 : ℝ) ^ (-(j + 1 : ℤ)) *
      min 1 (|1 / (testIntegral μ.1 (φ.1 j)).1 - 1 / (testIntegral ν.1 (φ.1 j)).1|) ≤
      dFullSupport φ μ ν :=
  (mul_le_mul_of_nonneg_left (min_le_min_left 1 (le_add_of_nonneg_left (abs_nonneg _)))
    (GreensCDRP.two_zpow_neg_succ_pos j).le).trans (coordinate_le φ μ ν j)

private theorem coordinate_pos (φ : QuotientTestFamily) (μ : FullSupportMeasure) (j : ℕ) :
    0 < (testIntegral μ.1 (φ.1 j)).1 :=
  (full_support_test_iff φ μ.1).mp μ.2 j

private theorem tendsto_distance (φ : QuotientTestFamily) (μ : ℕ → FullSupportMeasure) (ν : FullSupportMeasure)
    (hc : ∀ j, Tendsto (fun n => (testIntegral (μ n).1 (φ.1 j)).1) atTop
      (𝓝 (testIntegral ν.1 (φ.1 j)).1)) :
    Tendsto (fun n => dFullSupport φ (μ n) ν) atTop (𝓝 0) := by
  rw [show (fun n => dFullSupport φ (μ n) ν) = _ from funext fun n => distance_series φ (μ n) ν]
  apply GreensCDRP.tendsto_tsum_two_zpow_mul_min_one
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  intro j
  have hi := ((tendsto_const_nhds (x := (1 : ℝ))).div (hc j) (coordinate_pos φ ν j).ne')
  simpa only [Pi.div_apply, sub_self, abs_zero, add_zero] using
    (((hc j).sub (tendsto_const_nhds (x := (testIntegral ν.1 (φ.1 j)).1))).abs.add
      (hi.sub (tendsto_const_nhds (x := 1 / (testIntegral ν.1 (φ.1 j)).1))).abs)

private theorem exists_metric (φ : QuotientTestFamily) :
    ∃ M : MetricSpace FullSupportMeasure, ∀ μ ν, @dist _ M.toDist μ ν = dFullSupport φ μ ν := by
  -- Apply the capped triangle inequality to the two coordinate differences.
  apply GreensCDRP.exists_metricSpace_of_dist
  · intro μ
    simp only [dFullSupport, AppendixD.dFullSupport, sub_self, abs_zero, zero_add, min_eq_left zero_le_one,
      mul_zero, tsum_zero]
  · intro μ ν
    simp only [dFullSupport, AppendixD.dFullSupport, abs_sub_comm]
  · intro μ ν η
    simp only [distance_series]
    apply GreensCDRP.tsum_two_zpow_mul_min_one_triangle
      (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    intro j
    linarith only [abs_sub_le (testIntegral μ.1 (φ.1 j)).1
      (testIntegral ν.1 (φ.1 j)).1 (testIntegral η.1 (φ.1 j)).1,
      abs_sub_le (1 / (testIntegral μ.1 (φ.1 j)).1)
        (1 / (testIntegral ν.1 (φ.1 j)).1) (1 / (testIntegral η.1 (φ.1 j)).1)]
  · intro μ ν hz
    apply Subtype.ext
    apply φ.measure_eq
    intro j
    have h := integral_coordinate_le φ μ ν j
    rw [hz] at h
    have hmin := nonpos_of_mul_nonpos_right h (GreensCDRP.two_zpow_neg_succ_pos j)
    have ha : |(testIntegral μ.1 (φ.1 j)).1 - (testIntegral ν.1 (φ.1 j)).1| = 0 := by
      rcases le_total 1 (|(testIntegral μ.1 (φ.1 j)).1 - (testIntegral ν.1 (φ.1 j)).1|) with hh | hh
      · rw [min_eq_left hh] at hmin
        linarith
      · rw [min_eq_right hh] at hmin
        exact le_antisymm hmin (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp ha)

private noncomputable def gaussianPerturbation (p : GreensCDRP.RationalAtomicData)
    (n : ℕ) : FullSupportMeasure := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  let c : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  let : IsFiniteMeasureOnCompacts (rationalAtomicRadon p).1 := (rationalAtomicRadon p).2
  let μ : PositiveRadonMeasure := ⟨(rationalAtomicRadon p).1 + c • γ,
    ⟨fun K hK => by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩⟩
  have hγ : Measure.IsOpenPosMeasure γ :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  letI := hγ
  have hcpos : 0 < (c : ℝ) := by change 0 < 1 / ((n : ℝ) + 1); positivity
  have hc : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hcpos.ne')
  letI : Measure.IsOpenPosMeasure ((c : ℝ≥0∞) • γ) := Measure.isOpenPosMeasure_smul γ hc
  letI : Measure.IsOpenPosMeasure μ.1 :=
    (show (c : ℝ≥0∞) • γ ≤ μ.1 from le_add_of_nonneg_left bot_le).isOpenPosMeasure
  exact ⟨μ, Measure.support_eq_univ⟩

private theorem perturbation_integral (p : GreensCDRP.RationalAtomicData) (n : ℕ)
    (ψ : C_c(ℝ, ℝ)) :
    (testIntegral (gaussianPerturbation p n).1 ψ).1 =
      (testIntegral (rationalAtomicRadon p) ψ).1 +
        (1 / ((n : ℝ) + 1)) *
          (testIntegral ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ ψ).1 := by
  let : IsFiniteMeasureOnCompacts (rationalAtomicRadon p).1 := (rationalAtomicRadon p).2
  have hi := ψ.continuous.integrable_of_hasCompactSupport
    (μ := ProbabilityTheory.gaussianReal 0 1) ψ.hasCompactSupport
  let c : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  change (∫ x, ψ x ∂((rationalAtomicRadon p).1 +
    c • ProbabilityTheory.gaussianReal 0 1)) = _
  rw [integral_add_measure (testIntegral (rationalAtomicRadon p) ψ).2.1 hi.smul_measure_nnreal,
    integral_smul_nnreal_measure]
  rfl

private theorem metric_separable (φ : QuotientTestFamily) (M : MetricSpace FullSupportMeasure)
    (hM : ∀ μ ν, @dist _ M.toDist μ ν = dFullSupport φ μ ν) :
    @SeparableSpace FullSupportMeasure M.toUniformSpace.toTopologicalSpace := by
  let := M
  have hd : DenseRange (fun q : GreensCDRP.RationalAtomicData × ℕ =>
      gaussianPerturbation q.1 q.2) := by
    intro ν
    -- Approximate successively more coordinates by rational atoms.
    obtain ⟨p, hc⟩ := exists_rationalAtomicRadon_sequence φ ν.1
    -- The Gaussian perturbation tends to zero in every test coordinate.
    have hg (j : ℕ) : Tendsto
        (fun n => (testIntegral (gaussianPerturbation (p n) n).1 (φ.1 j)).1)
        atTop (𝓝 (testIntegral ν.1 (φ.1 j)).1) := by
      simp only [perturbation_integral]
      simpa only [zero_mul, add_zero] using (hc j).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (testIntegral ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ (φ.1 j)).1)
    have hv : Tendsto (fun n => gaussianPerturbation (p n) n) atTop (𝓝 ν) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [hM]
      exact tendsto_distance φ _ ν hg
    exact isClosed_closure.mem_of_tendsto hv
      (Eventually.of_forall fun n => subset_closure (Set.mem_range_self (p n, n)))
  exact SeparableSpace.of_denseRange _ hd

private theorem metric_complete (φ : QuotientTestFamily) (M : MetricSpace FullSupportMeasure)
    (hM : ∀ μ ν, @dist _ M.toDist μ ν = dFullSupport φ μ ν) :
    @CompleteSpace FullSupportMeasure M.toUniformSpace := by
  apply GreensCDRP.completeSpace_of_dist M
  intro μ hd
  -- The larger distance makes the sequence Cauchy in the complete ambient space.
  obtain ⟨A, hA⟩ := exists_radon_metric φ
  let : MetricSpace PositiveRadonMeasure := A
  let : CompleteSpace PositiveRadonMeasure := radon_metric_complete φ A hA
  have hambient : CauchySeq (fun n => (μ n).1) := Metric.cauchySeq_iff.mpr (by
    intro ε hε
    obtain ⟨N, hN⟩ := hd ε hε
    refine ⟨N, fun p hp q hq => ?_⟩
    rw [hA]
    exact (dPositiveRadon_le_dFullSupport φ (μ p) (μ q)).trans_lt
      (by simpa only [hM] using hN p hp q hq))
  obtain ⟨ν, hνlim⟩ := cauchySeq_tendsto_of_complete hambient
  have hν (ψ : C_c(ℝ, ℝ)) : Tendsto
      (fun n => (testIntegral (μ n).1 ψ).1) atTop (𝓝 (testIntegral ν ψ).1) := by
    apply φ.tendsto_integral (fun n => (μ n).1) ν _ ψ
    intro j
    exact radon_coordinate_tendsto φ _ ν
      (by simpa only [hA] using tendsto_iff_dist_tendsto_zero.mp hνlim) j
  have hpos (j : ℕ) : 0 < (testIntegral ν (φ.1 j)).1 := by
    have hi : CauchySeq fun n => 1 / (testIntegral (μ n).1 (φ.1 j)).1 := by
      apply GreensCDRP.cauchySeq_of_mul_min_one_abs_le (GreensCDRP.two_zpow_neg_succ_pos j)
        (D := fun p q => dFullSupport φ (μ p) (μ q))
      · simpa only [hM] using hd
      · exact fun p q => inverse_coordinate_le φ (μ p) (μ q) j
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hi
    -- The product identity passes to the limit and prevents a zero coordinate.
    have he : (testIntegral ν (φ.1 j)).1 * b = 1 := by
      apply tendsto_nhds_unique ((hν (φ.1 j)).mul hb)
      convert tendsto_const_nhds (x := (1 : ℝ)) using 1
      ext n
      exact mul_one_div_cancel (coordinate_pos φ (μ n) j).ne'
    have hn : 0 ≤ (testIntegral ν (φ.1 j)).1 := integral_nonneg (φ.2.1 j)
    exact lt_of_le_of_ne hn (fun hz => by rw [← hz, zero_mul] at he; norm_num at he)
  refine ⟨⟨ν, (full_support_test_iff φ ν).mpr hpos⟩, ?_⟩
  simp only [hM]
  exact tendsto_distance φ μ _ (fun j => hν (φ.1 j))

private theorem topology_eq (φ : QuotientTestFamily) (M : MetricSpace FullSupportMeasure)
    (hM : ∀ μ ν, @dist _ M.toDist μ ν = dFullSupport φ μ ν) :
    M.toUniformSpace.toTopologicalSpace = fullSupportTopology := by
  -- Compare coordinate convergence and continuity of the weighted distance.
  apply le_antisymm
  · unfold fullSupportTopology AppendixD.fullSupportTopology
    rw [← continuous_iff_le_induced]
    apply continuous_iInf_rng.mpr
    intro ψ
    rw [continuous_induced_rng]
    apply GreensCDRP.continuous_of_tendsto_dist M
    intro μ ν hd
    apply φ.tendsto_integral
    intro j
    exact radon_coordinate_tendsto φ (fun n => (μ n).1) ν.1
      (squeeze_zero
        (fun n => by
          obtain ⟨A, hA⟩ := exists_radon_metric φ
          rw [← hA]
          exact @dist_nonneg _ A.toPseudoMetricSpace (μ n).1 ν.1)
        (fun n => dPositiveRadon_le_dFullSupport φ (μ n) ν)
        (by simpa only [hM] using hd)) j
  · apply GreensCDRP.le_topology_of_continuous_dist M
    intro μ
    let : TopologicalSpace PositiveRadonMeasure := vagueTopology
    let : TopologicalSpace FullSupportMeasure := fullSupportTopology
    have hc (j : ℕ) : Continuous (fun ν : FullSupportMeasure => (testIntegral ν.1 (φ.1 j)).1) := by
      have h : Continuous[vagueTopology, _] (fun ν : PositiveRadonMeasure => (testIntegral ν (φ.1 j)).1) :=
        continuous_iInf_dom (i := φ.1 j) continuous_induced_dom
      exact h.comp (continuous_induced_dom (f := (Subtype.val : FullSupportMeasure → PositiveRadonMeasure)))
    simp only [hM, distance_series]
    apply GreensCDRP.continuous_tsum_two_zpow_mul_min_one
    · intro j
      exact (continuous_const.sub (hc j)).abs.add
        (continuous_const.sub (continuous_const.div (hc j) (fun ν => (coordinate_pos φ ν j).ne'))).abs
    · exact fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The reciprocal-coordinate distance is complete, separable and bounded by one,
with the vague subspace topology, for `lem:subspace`. -/
theorem full_support_complete_metric (φ : QuotientTestFamily) :
    (∀ ν η, dFullSupport φ ν η ≤ 1) ∧
    CompleteMetricFor FullSupportMeasure fullSupportTopology (dFullSupport φ) := by
  obtain ⟨M, hM⟩ := exists_metric φ
  have hsep := metric_separable φ M hM
  have hcomplete := metric_complete φ M hM
  have htop := topology_eq φ M hM
  refine ⟨?_, ⟨M, hM, htop, hcomplete, hsep⟩⟩
  intro μ ν
  rw [distance_series]
  exact capped_coordinate_series_le_one _
    (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))

end KPZErgodicity.Measure
