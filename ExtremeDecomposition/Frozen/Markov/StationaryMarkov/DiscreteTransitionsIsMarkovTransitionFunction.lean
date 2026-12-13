-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.DiscreteTransitions
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.DiscreteTransitionsIsMarkovTransitionFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem discreteTransitions_isMarkovTransitionFunction {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) : IsMarkovTransitionFunction (discreteTransitions p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.discreteTransitions_isMarkovTransitionFunction_provider p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
