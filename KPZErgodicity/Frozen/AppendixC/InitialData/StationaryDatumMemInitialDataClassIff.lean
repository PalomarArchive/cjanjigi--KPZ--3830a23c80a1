-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.LocallyBoundedLog
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3

import KPZErgodicity.AppendixC.Provider.InitialData.StationaryDatumMemInitialDataClassIff

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- `specialW`: for positive Borel data with locally bounded logarithm, membership
of the time-independent data in the printed `𝔽_λ` is equivalent to the tail
conditions `G1`, `G2`, or `G3`, according to the sign of the slope. -/
theorem stationary_datum_mem_initial_data_class_iff (lam : ℝ) (g : ℝ → PositiveReal)
    (hg : Measurable g) (hlog : locally_bounded_log g) :
    stationaryDatum g ∈ initialDataClass lam ↔
      (0 < lam → g1 g lam) ∧ (lam < 0 → g2 g lam) ∧ (lam = 0 → g3 g) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixC.stationary_datum_mem_initial_data_class_iff_provider lam g hg hlog
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end

end KPZErgodicity.AppendixC

end
-- FROZEN_ANCHOR_SUFFIX_END
