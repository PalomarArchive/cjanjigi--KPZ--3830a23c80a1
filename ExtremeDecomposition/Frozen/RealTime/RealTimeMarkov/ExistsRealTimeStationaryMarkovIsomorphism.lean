-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexMeasurableIsomorphism
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributions
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsRealTimeStationaryMarkovLaw
import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.ExistsRealTimeStationaryMarkovIsomorphism

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

theorem exists_realTimeStationaryMarkov_isomorphism {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    ∃ T : realTimeStationaryDistributions p ≃ realTimeStationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (realTimeStationaryDistributions p)
        (realTimeStationaryMarkovLaws p) T ∧
      ∀ ν : realTimeStationaryDistributions p,
        IsRealTimeStationaryMarkovLaw p ν.val (T ν).val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.exists_realTimeStationaryMarkov_isomorphism_provider p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
