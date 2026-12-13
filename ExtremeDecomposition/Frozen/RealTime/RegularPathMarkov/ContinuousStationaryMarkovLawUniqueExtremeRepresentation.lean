-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLaws
import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLawUniqueExtremeRepresentation

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

theorem continuousStationaryMarkovLaw_unique_extreme_representation {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p) :
    MeasurableSet {P : continuousStationaryMarkovLaws p |
      P.val ∈ extremePoints (continuousStationaryMarkovLaws p)} ∧
    ∀ P : continuousStationaryMarkovLaws p,
      ∃! μ : ProbabilityMeasure (extremePoints (continuousStationaryMarkovLaws p)),
        IsBarycentre (extremePoints (continuousStationaryMarkovLaws p)) μ P.val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.continuousStationaryMarkovLaw_unique_extreme_representation_provider p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
