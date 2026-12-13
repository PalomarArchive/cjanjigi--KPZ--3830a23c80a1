-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsRealTimeStationaryMarkovLaw
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.IsContinuousStationaryMarkovLaw
import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.IsContinuousStationaryMarkovLawToRealTime

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

theorem IsContinuousStationaryMarkovLaw.to_realTime {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (ν : ProbabilityMeasure E)
    (P : ProbabilityMeasure (ContinuousMarkovPath E))
    (hP : IsContinuousStationaryMarkovLaw p ν P) :
    IsRealTimeStationaryMarkovLaw p ν (P.map continuousPathToProduct) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.IsContinuousStationaryMarkovLaw.to_realTime_provider p ν P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
