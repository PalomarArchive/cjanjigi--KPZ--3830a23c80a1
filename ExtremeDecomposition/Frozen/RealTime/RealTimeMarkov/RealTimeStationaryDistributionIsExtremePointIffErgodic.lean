-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsErgodicRealFlow
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributions
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsRealTimeStationaryMarkovLaw
import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeStationaryDistributionIsExtremePointIffErgodic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

theorem realTimeStationaryDistribution_isExtremePoint_iff_ergodic {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (ν : realTimeStationaryDistributions p)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : IsRealTimeStationaryMarkovLaw p ν.val P) :
    IsExtremePoint (realTimeStationaryDistributions p) ν.val ↔
      IsErgodicRealFlow realTimeShift P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.realTimeStationaryDistribution_isExtremePoint_iff_ergodic_provider p hp ν P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
