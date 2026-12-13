-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IntegerShift
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.IntegerShiftMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem integerShift_measurable {E : Type*} [MeasurableSpace E] (k : ℤ) :
    Measurable (integerShift k : (ℤ → E) → (ℤ → E)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.integerShift_measurable_provider k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
