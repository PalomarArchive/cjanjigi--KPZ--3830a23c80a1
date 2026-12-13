-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsErgodicRealFlow
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributions
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.IsContinuousStationaryMarkovLaw
import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.StationaryDistributionIsExtremePointIffContinuousFlowErgodic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

theorem stationaryDistribution_isExtremePoint_iff_continuousFlow_ergodic {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (ν : realTimeStationaryDistributions p) (P : ProbabilityMeasure (ContinuousMarkovPath E))
    (hP : IsContinuousStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (realTimeStationaryDistributions p) ν.val ↔
      IsErgodicRealFlow continuousPathShift P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.stationaryDistribution_isExtremePoint_iff_continuousFlow_ergodic_provider p hp ν P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
