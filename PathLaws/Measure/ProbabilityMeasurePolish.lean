module

public import PathLaws.Measure.ProbabilityMeasurePolishAux
public import PathLaws.Measure.ProbabilityWeakBorel

/-! Probability measures on a Polish space form a Polish space in the weak topology. -/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace PathLaws

/-- The Lévy–Prokhorov metric on probabilities over a complete separable metric space is
complete, by the tightness argument and Prokhorov's compactness theorem.
Task `KM-GEN-PMPOLISH`: combine `PathLaws.isTightMeasureSet_range_of_cauchySeq`,
`isCompact_closure_of_isTightMeasureSet`, and
`MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph`. -/
theorem levyProkhorov_probabilityMeasure_completeSpace
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    CompleteSpace (LevyProkhorov (ProbabilityMeasure X)) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  -- Tightness puts the weak laws in a set with compact closure.
  let S := range (fun n => (u n).toMeasure)
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S} := by
    convert isTightMeasureSet_range_of_cauchySeq u hu using 1
    ext μ
    simp only [S, mem_ofPred_eq, mem_range, exists_exists_eq_and]
  have hcompact := isCompact_closure_of_isTightMeasureSet htight
  -- The weak topology and the metric topology agree, so a Cauchy sequence has a cluster point.
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  have himage : IsCompact (e '' closure S) := hcompact.image e.continuous
  have hrange : map u atTop ≤ 𝓟 (e '' closure S) := by
    apply le_principal_iff.mpr
    change ∀ᶠ n in atTop, u n ∈ e '' closure S
    apply Eventually.of_forall
    intro n
    exact ⟨(u n).toMeasure, subset_closure (mem_range_self n), rfl⟩
  obtain ⟨v, -, hv⟩ := himage.exists_clusterPt hrange
  -- A Cauchy sequence with a cluster point converges to it.
  exact ⟨v, le_nhds_of_cauchy_adhp hu hv⟩

/-- The weak topology on probability measures over a Polish space is Polish.
Task `KM-GEN-PMPOLISH`: combine `PathLaws.levyProkhorov_probabilityMeasure_completeSpace`,
`PathLaws.probabilityMeasure_secondCountableTopology`, and
`MeasureTheory.LevyProkhorov.probabilityMeasureHomeomorph`. -/
instance instPolishSpaceProbabilityMeasure
    {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] : PolishSpace (ProbabilityMeasure X) := by
  let := upgradeIsCompletelyMetrizable X
  -- A compatible complete metric gives a complete Lévy–Prokhorov metric on laws.
  let : CompleteSpace (LevyProkhorov (ProbabilityMeasure X)) :=
    levyProkhorov_probabilityMeasure_completeSpace
  have : SecondCountableTopology (ProbabilityMeasure X) :=
    probabilityMeasure_secondCountableTopology
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  have : SecondCountableTopology (LevyProkhorov (ProbabilityMeasure X)) :=
    e.symm.isEmbedding.secondCountableTopology
  have : PolishSpace (LevyProkhorov (ProbabilityMeasure X)) := inferInstance
  exact e.isClosedEmbedding.polishSpace

/-- On probabilities over a Polish space, the native evaluation sigma algebra is the
Borel sigma algebra of the weak topology.
Task `KM-GEN-PMPOLISH`: specialize the accepted bridge
`PathLaws.probabilityMeasure_borel_eq` to a compatible complete metric. -/
instance instBorelSpaceProbabilityMeasure
    {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] : BorelSpace (ProbabilityMeasure X) := by
  let := upgradeIsCompletelyMetrizable X
  exact ⟨probabilityMeasure_borel_eq⟩

end PathLaws
