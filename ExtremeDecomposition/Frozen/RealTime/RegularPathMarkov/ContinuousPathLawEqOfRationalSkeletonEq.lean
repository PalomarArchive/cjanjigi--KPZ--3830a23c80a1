-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousPathSkeleton
import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousPathLawEqOfRationalSkeletonEq

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

theorem continuousPathLaw_eq_of_rationalSkeleton_eq {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (P Q : ProbabilityMeasure (ContinuousMarkovPath E))
    (hPQ : P.map continuousPathSkeleton = Q.map continuousPathSkeleton) : P = Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.continuousPathLaw_eq_of_rationalSkeleton_eq_provider P Q hPQ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
