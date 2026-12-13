-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryDistributionUniqueExtremeRepresentation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem stationaryDistribution_unique_extreme_representation {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    MeasurableSet {ν : stationaryDistributions p | ν.val ∈ extremePoints (stationaryDistributions p)} ∧
      ∀ ν : stationaryDistributions p,
        ∃! μ : ProbabilityMeasure (extremePoints (stationaryDistributions p)),
          IsBarycentre (extremePoints (stationaryDistributions p)) μ ν.val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.stationaryDistribution_unique_extreme_representation_provider p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
