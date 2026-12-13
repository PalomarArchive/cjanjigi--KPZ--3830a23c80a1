-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.DiscreteTransitions
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.MarkovLawsIsConvexClass

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem markovLaws_isConvexClass {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    IsConvexClass (markovLaws (discreteTransitions p)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.markovLaws_isConvexClass_provider p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
