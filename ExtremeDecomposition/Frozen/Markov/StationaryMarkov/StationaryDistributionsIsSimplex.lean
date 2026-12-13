-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsSimplex
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryDistributionsIsSimplex

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem stationaryDistributions_isSimplex {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    IsSimplex (stationaryDistributions p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.stationaryDistributions_isSimplex_provider p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
