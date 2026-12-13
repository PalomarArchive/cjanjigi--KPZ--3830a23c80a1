-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeStationaryMarkovLaws
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeInvariantTailField
import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalTimeInvariantTailIsHSufficient

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

theorem rationalTime_invariantTail_isHSufficient {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    IsHSufficient (rationalTimeStationaryMarkovLaws p) (rationalTimeInvariantTailField E) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.rationalTime_invariantTail_isHSufficient_provider p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
