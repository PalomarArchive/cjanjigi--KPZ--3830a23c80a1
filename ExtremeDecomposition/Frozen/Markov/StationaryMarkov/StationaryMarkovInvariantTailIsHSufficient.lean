-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryInvariantTailField
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryMarkovLaws
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryMarkovInvariantTailIsHSufficient

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem stationaryMarkov_invariantTail_isHSufficient {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    IsHSufficient (stationaryMarkovLaws p) (stationaryInvariantTailField E) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.stationaryMarkov_invariantTail_isHSufficient_provider p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
