module

public import KPZErgodicity.Frozen.AppendixD.FullSupportTopology
public import KPZErgodicity.Frozen.AppendixD.DFullSupport
public import KPZErgodicity.General.Radon.FullSupportMetric

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `lem:subspace`: the full-support distance is bounded by one and admits a
complete separable metric inducing the vague subspace topology. -/
theorem full_support_complete_separable_metric_provider (φ : QuotientTestFamily) :
    (∀ μ ν : FullSupportMeasure, dFullSupport φ μ ν ≤ 1) ∧
    ∃ M : MetricSpace FullSupportMeasure,
      (∀ μ ν, @dist _ M.toDist μ ν = dFullSupport φ μ ν) ∧
      @CompleteSpace _ M.toUniformSpace ∧
      @SeparableSpace _ M.toUniformSpace.toTopologicalSpace ∧
      M.toUniformSpace.toTopologicalSpace = fullSupportTopology := by
  -- The general full-support theorem uses definitionally identical carriers and formulas.
  obtain ⟨hbound, M, hdist, htop, hcomplete, hsep⟩ :=
    KPZErgodicity.Measure.full_support_complete_metric φ
  -- Put completeness, separability and topology in the installed statement's order.
  exact ⟨hbound, M, hdist, hcomplete, hsep, htop⟩

end KPZErgodicity.AppendixD

end
