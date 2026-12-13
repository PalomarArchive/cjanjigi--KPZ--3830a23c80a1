-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexMeasurableIsomorphism
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryMarkovLaws
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IsStationaryMarkovLaw
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.ExistsStationaryMarkovIsomorphism

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem exists_stationaryMarkov_isomorphism {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) :
    ∃ T : stationaryDistributions p ≃ stationaryMarkovLaws p,
      IsConvexMeasurableIsomorphism (stationaryDistributions p) (stationaryMarkovLaws p) T ∧
        ∀ ν : stationaryDistributions p, IsStationaryMarkovLaw p ν.val (T ν).val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.exists_stationaryMarkov_isomorphism_provider p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
