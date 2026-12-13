-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsErgodicRealFlow
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLaws
import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousStationaryMarkovLawIsExtremePointIffErgodic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

theorem continuousStationaryMarkovLaw_isExtremePoint_iff_ergodic {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (P : continuousStationaryMarkovLaws p) :
    IsExtremePoint (continuousStationaryMarkovLaws p) P.val ↔
      IsErgodicRealFlow continuousPathShift P.val :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.continuousStationaryMarkovLaw_isExtremePoint_iff_ergodic_provider p hp P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
