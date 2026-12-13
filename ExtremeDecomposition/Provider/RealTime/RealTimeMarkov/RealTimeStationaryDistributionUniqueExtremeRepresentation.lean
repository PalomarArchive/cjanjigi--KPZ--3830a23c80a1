module

public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeStationaryDistributionsIsSimplex
public import ExtremeDecomposition.Proofs.SimplexExtremeSubtypeRepresentation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

/-- Dynkin §12.2: every stationary distribution has a unique barycentric
representation by a probability measure on the extreme stationary distributions. -/
theorem realTimeStationaryDistribution_unique_extreme_representation_provider {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    MeasurableSet {ν : realTimeStationaryDistributions p |
      ν.val ∈ extremePoints (realTimeStationaryDistributions p)} ∧
    ∀ ν : realTimeStationaryDistributions p,
      ∃! μ : ProbabilityMeasure (extremePoints (realTimeStationaryDistributions p)),
        IsBarycentre (extremePoints (realTimeStationaryDistributions p)) μ ν.val := by
  -- Section 12.2 supplies the simplex of stationary state distributions.
  have hsimplex : IsSimplex (realTimeStationaryDistributions p) :=
    realTimeStationaryDistributions_isSimplex_provider p hp
  -- View its unique extreme-supported representation on the extreme subtype.
  exact simplex_extreme_subtype_representation (realTimeStationaryDistributions p) hsimplex

end ExtremeDecomposition

end
