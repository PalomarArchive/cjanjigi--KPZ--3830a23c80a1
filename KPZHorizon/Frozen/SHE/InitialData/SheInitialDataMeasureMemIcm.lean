-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.MeasureTheory.Measure.WithDensity
public import GreensCDRP.Frozen.SHE.SheInitialData
import KPZHorizon.Provider.SHE.InitialData.SheInitialDataMeasureMemIcm

@[expose] public section

open MeasureTheory

namespace KPZHorizon

theorem she_initial_data_measure_mem_icm (f : ℝ → ℝ) (hf : GreensCDRP.she_initial_data f) :
    (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x)) ∈ GreensCDRP.icm :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_initial_data_measure_mem_icm_provider f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
