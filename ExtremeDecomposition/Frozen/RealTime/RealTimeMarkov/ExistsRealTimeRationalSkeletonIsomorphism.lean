-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexMeasurableIsomorphism
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryMarkovLaws
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeStationaryMarkovLaws
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalSkeleton
import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.ExistsRealTimeRationalSkeletonIsomorphism

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

theorem exists_realTime_rationalSkeleton_isomorphism {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    ∃ T : realTimeStationaryMarkovLaws p ≃ rationalTimeStationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (realTimeStationaryMarkovLaws p)
        (rationalTimeStationaryMarkovLaws p) T ∧
      ∀ P : realTimeStationaryMarkovLaws p, (T P).val = P.val.map rationalSkeleton :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.exists_realTime_rationalSkeleton_isomorphism_provider p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
