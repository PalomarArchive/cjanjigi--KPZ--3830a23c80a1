-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.VagueTopology
public import KPZErgodicity.Frozen.AppendixD.PositiveContinuousDensityClass

import KPZErgodicity.AppendixD.Provider.PositiveContinuousDensityBorel

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `lm:density` / `mm8`: the Radon measures with strictly positive continuous
Lebesgue densities form a Borel set for the vague topology. -/
theorem positive_continuous_density_borel :
    @MeasurableSet PositiveRadonMeasure (@borel PositiveRadonMeasure vagueTopology)
      positiveContinuousDensityClass :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixD.positive_continuous_density_borel_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixD

end
-- FROZEN_ANCHOR_SUFFIX_END
