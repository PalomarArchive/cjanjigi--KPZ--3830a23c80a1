-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeTransitions
import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalTimeTransitionsIsMarkovTransitionFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

theorem rationalTimeTransitions_isMarkovTransitionFunction {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p) :
    IsMarkovTransitionFunction (rationalTimeTransitions p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.rationalTimeTransitions_isMarkovTransitionFunction_provider p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
