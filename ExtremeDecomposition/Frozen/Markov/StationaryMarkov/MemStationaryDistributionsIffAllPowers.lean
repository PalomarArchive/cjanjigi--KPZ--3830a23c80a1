-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.MarkovKernelPower
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.MemStationaryDistributionsIffAllPowers

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem mem_stationaryDistributions_iff_all_powers {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) (ν : ProbabilityMeasure E) :
    ν ∈ stationaryDistributions p ↔ ∀ n : ℕ, IsInvariantMeasure (markovKernelPower p n) ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.mem_stationaryDistributions_iff_all_powers_provider p ν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
