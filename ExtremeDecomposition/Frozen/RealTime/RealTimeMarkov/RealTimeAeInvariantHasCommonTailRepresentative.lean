-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Analysis.Convex.Extreme
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsAEInvariantRealFlowEvent
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeInvariantTailField
import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RealTimeAeInvariantHasCommonTailRepresentative

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ExtremeDecomposition

theorem realTime_aeInvariant_has_commonTail_representative {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p)
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : P ∈ realTimeStationaryMarkovLaws p)
    (A : Set (ProcessPath (fun _ : ℝ => E)))
    (hA : IsAEInvariantRealFlowEvent realTimeShift P A) :
    ∃ B : Set (ProcessPath (fun _ : ℝ => E)),
      MeasurableSet[realTimeInvariantTailField p] B ∧
        ∀ᵐ ω ∂(P : Measure _), ω ∈ A ↔ ω ∈ B :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.realTime_aeInvariant_has_commonTail_representative_provider p hp P hP A hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
