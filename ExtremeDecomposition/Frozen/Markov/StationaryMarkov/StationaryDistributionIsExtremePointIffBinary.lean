-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Dynamics.Ergodic.Extreme
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributionMeasures
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryDistributionIsExtremePointIffBinary

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem stationaryDistribution_isExtremePoint_iff_binary {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : MarkovKernel E) (ν : ProbabilityMeasure E) :
    IsExtremePoint (stationaryDistributions p) ν ↔
      (ν : Measure E) ∈ Set.extremePoints ℝ≥0∞ (stationaryDistributionMeasures p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.stationaryDistribution_isExtremePoint_iff_binary_provider p ν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
