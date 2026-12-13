-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributions
import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeStationaryDistributionUniqueExtremeRepresentation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

theorem realTimeStationaryDistribution_unique_extreme_representation {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    MeasurableSet {ν : realTimeStationaryDistributions p |
      ν.val ∈ extremePoints (realTimeStationaryDistributions p)} ∧
    ∀ ν : realTimeStationaryDistributions p,
      ∃! μ : ProbabilityMeasure (extremePoints (realTimeStationaryDistributions p)),
        IsBarycentre (extremePoints (realTimeStationaryDistributions p)) μ ν.val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.realTimeStationaryDistribution_unique_extreme_representation_provider p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
