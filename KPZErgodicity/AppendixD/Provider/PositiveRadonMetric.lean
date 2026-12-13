module

public import KPZErgodicity.Frozen.AppendixD.VagueTopology
public import KPZErgodicity.Frozen.AppendixD.DPositiveRadon
public import KPZErgodicity.General.Radon.VagueMetric

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- In `sec:quotient`, the positive Radon distance is bounded by one and its metric
induces the vague topology. -/
theorem positive_radon_metric_provider (φ : QuotientTestFamily) :
    (∀ μ ν : PositiveRadonMeasure, dPositiveRadon φ μ ν ≤ 1) ∧
    ∃ M : MetricSpace PositiveRadonMeasure,
      (∀ μ ν, @dist _ M.toDist μ ν = dPositiveRadon φ μ ν) ∧
      M.toUniformSpace.toTopologicalSpace = vagueTopology := by
  -- Apply the general vague metric theorem to the identical test family.
  have hmetric := KPZErgodicity.Measure.vague_complete_metric φ
  -- Retain the bound, metric formula, and topology from its stronger conclusion.
  obtain ⟨M, hdist, htop, _, _⟩ := hmetric.2.1
  exact ⟨hmetric.1, M, hdist, htop⟩

end KPZErgodicity.AppendixD

end
