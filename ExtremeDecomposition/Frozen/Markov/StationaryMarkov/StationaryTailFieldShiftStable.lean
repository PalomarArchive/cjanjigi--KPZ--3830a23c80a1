-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IntegerShift
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryTailField
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryInvariantTailField
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryTailFieldShiftStable

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem stationaryTailField_shift_stable {E : Type*} [MeasurableSpace E] :
    @Measurable (ℤ → E) (ℤ → E) (stationaryTailField E) (stationaryTailField E)
      (integerShift 1) ∧
    ∀ A : Set (ℤ → E), MeasurableSet[stationaryInvariantTailField E] A ↔
      MeasurableSet[stationaryTailField E] A ∧ ∀ k : ℤ, integerShift k ⁻¹' A = A :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.stationaryTailField_shift_stable_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
