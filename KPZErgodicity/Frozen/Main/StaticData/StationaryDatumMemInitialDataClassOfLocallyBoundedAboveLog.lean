-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3
public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.MeasureTheory.Measure.WithDensity
public import KPZErgodicity.Frozen.Main.StaticData.LocallyBoundedAboveLog
public import KPZErgodicity.Main.Provider.StaticData.StationaryDatumMemInitialDataClassOfLocallyBoundedAboveLog

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

theorem stationary_datum_mem_initial_data_class_of_locally_bounded_above_log
    (lam : ℝ) (g : ℝ → AppendixC.PositiveReal) (hg : Measurable g)
    (hlog : locally_bounded_above_log g)
    (hG1 : 0 < lam → AppendixC.g1 g lam)
    (hG2 : lam < 0 → AppendixC.g2 g lam)
    (hG3 : lam = 0 → AppendixC.g3 g) :
    AppendixC.stationaryDatum g ∈ AppendixC.initialDataClass lam :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.stationary_datum_mem_initial_data_class_of_locally_bounded_above_log_provider lam g hg hlog hG1 hG2 hG3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
