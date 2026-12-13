module

public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryDistributionsIsSimplex
public import ExtremeDecomposition.Proofs.SimplexExtremeSubtypeRepresentation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §12.2: every stationary distribution has a unique barycentric
representation by a probability measure on the extreme stationary distributions. -/
theorem stationaryDistribution_unique_extreme_representation_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    MeasurableSet {ν : stationaryDistributions p | ν.val ∈ extremePoints (stationaryDistributions p)} ∧
      ∀ ν : stationaryDistributions p,
        ∃! μ : ProbabilityMeasure (extremePoints (stationaryDistributions p)),
          IsBarycentre (extremePoints (stationaryDistributions p)) μ ν.val := by
  -- Section 12.2 supplies the simplex of stationary state distributions.
  have hsimplex : IsSimplex (stationaryDistributions p) :=
    stationaryDistributions_isSimplex_provider p
  -- Transfer the extreme-supported law to the extreme subtype and back by inclusion.
  exact simplex_extreme_subtype_representation (stationaryDistributions p) hsimplex

end ExtremeDecomposition

end
