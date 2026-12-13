-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.DiscreteTransitions
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IntegerShift
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.MarkovLawsIntegerShiftStable

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem markovLaws_integerShift_stable {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) (k : ℤ) :
    ∀ P ∈ markovLaws (discreteTransitions p),
      P.map (integerShift k) ∈ markovLaws (discreteTransitions p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.markovLaws_integerShift_stable_provider p k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
