module

public import KPZErgodicity.Frozen.AppendixD.RadonTopology
public import KPZErgodicity.Frozen.AppendixD.DRadonCemetery
public import KPZErgodicity.General.Radon.ScalingQuotient

/-!
The cemetery specialization of the complete metric construction in `sec:quotient`.
-/

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `sec:quotient`: adjoining the isolated cemetery at distance one preserves
completeness and separability and induces the stated sum topology. -/
theorem cemetery_complete_separable_metric_provider (φ : QuotientTestFamily) :
    ∃ M : MetricSpace Radon,
      (∀ x y, @dist _ M.toDist x y = dRadonCemetery φ x y) ∧
      @CompleteSpace _ M.toUniformSpace ∧
      @SeparableSpace _ M.toUniformSpace.toTopologicalSpace ∧
      M.toUniformSpace.toTopologicalSpace = radonTopology := by
  obtain ⟨M, hdist, htop, hcomplete, hsep⟩ :=
    KPZErgodicity.Measure.radon_cemetery_complete_metric φ
  exact ⟨M, hdist, hcomplete, hsep, htop⟩

end KPZErgodicity.AppendixD

end
