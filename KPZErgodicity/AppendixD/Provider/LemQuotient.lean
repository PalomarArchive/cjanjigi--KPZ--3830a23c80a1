module

public import KPZErgodicity.Frozen.AppendixD.DRadon
public import KPZErgodicity.General.Radon.ScalingQuotient

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `lem:quotient` and `dRadon`: the scaling quotient is Polish and is homeomorphic
to a closed subspace of the cemetery extension. The displayed pullback metric is
complete, separable, and induces its quotient topology. -/
theorem quotient_polish_and_pullback_metric_provider (φ : QuotientTestFamily) :
    @PolishSpace RadonQuotient radonQuotientTopology ∧
    ∃ Y : Set Radon, @IsClosed Radon radonTopology Y ∧
      ∃ f : @Homeomorph RadonQuotient Y radonQuotientTopology
          (TopologicalSpace.induced Subtype.val radonTopology),
        ∃ M : MetricSpace RadonQuotient,
          (∀ x y, @dist _ M.toDist x y = dRadon φ Y f x y) ∧
          @CompleteSpace _ M.toUniformSpace ∧
          @SeparableSpace _ M.toUniformSpace.toTopologicalSpace ∧
          M.toUniformSpace.toTopologicalSpace = radonQuotientTopology :=
by
  -- The installed definitions identify the quotient and its pullback metric with the general API.
  exact KPZErgodicity.Measure.quotient_polish_and_pullback_metric φ

end KPZErgodicity.AppendixD

end
