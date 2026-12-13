module

public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLawsIsSimplex
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.ExistsRealTimeStationaryMarkovIsomorphism
public import ExtremeDecomposition.Proofs.ConvexIsomorphismTransport

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

/-- Dynkin §12.2: stationary state distributions form a simplex, by the
isomorphism with stationary real-time Markov path laws. -/
theorem realTimeStationaryDistributions_isSimplex_provider {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    IsSimplex (realTimeStationaryDistributions p) := by
  -- Theorem 12.1 supplies the simplex of stationary path laws.
  have hlaws : IsSimplex (realTimeStationaryMarkovLaws p) :=
    realTimeStationaryMarkovLaws_isSimplex_provider p hp
  -- Section 12.2 identifies stationary distributions with those path laws.
  obtain ⟨T, hT, _⟩ := exists_realTimeStationaryMarkov_isomorphism_provider p hp
  -- Transport the simplex property back through this isomorphism.
  exact (extreme_and_simplex_iff_of_convexMeasurableIsomorphism_provider _ _ T hT).2.mpr
    hlaws

end ExtremeDecomposition

end
