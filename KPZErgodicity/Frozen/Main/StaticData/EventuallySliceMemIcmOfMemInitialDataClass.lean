-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3
public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.MeasureTheory.Measure.WithDensity
public import KPZErgodicity.Frozen.Main.StaticData.InitialDatumSliceMeasure
public import KPZErgodicity.Main.Data.StaticSufficiency

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

theorem eventually_slice_mem_icm_of_mem_initial_data_class
    (lam : ℝ) (f : AppendixC.InitialDatum) (hf : f ∈ AppendixC.initialDataClass lam) :
    ∀ᶠ r : AppendixC.NegativeReal in AppendixC.negativeInfinity,
      initialDatumSliceMeasure f ⟨r, r.property.le⟩ ∈ GreensCDRP.icm :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.eventually_slice_mem_icm_of_mem_initial_data_class_provider lam f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
