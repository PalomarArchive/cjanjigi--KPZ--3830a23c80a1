module

public import ExtremeDecomposition.Proofs.SimplexExtremeSubtypeRepresentation
public import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLawsIsSimplex

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

/-- The Q2 regular-path consequence of Dynkin §12.2: each continuous stationary
Markov law has a unique barycentric representation on the extreme laws. -/
theorem continuousStationaryMarkovLaw_unique_extreme_representation_provider {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p) :
    MeasurableSet {P : continuousStationaryMarkovLaws p |
      P.val ∈ extremePoints (continuousStationaryMarkovLaws p)} ∧
    ∀ P : continuousStationaryMarkovLaws p,
      ∃! μ : ProbabilityMeasure (extremePoints (continuousStationaryMarkovLaws p)),
        IsBarycentre (extremePoints (continuousStationaryMarkovLaws p)) μ P.val := by
  -- The regular-path consequence of §12.2 supplies the continuous simplex.
  have hsimplex := continuousStationaryMarkovLaws_isSimplex_provider p hp
  -- View its unique extreme-supported representation on the extreme subtype.
  exact simplex_extreme_subtype_representation (continuousStationaryMarkovLaws p) hsimplex

end ExtremeDecomposition

end
