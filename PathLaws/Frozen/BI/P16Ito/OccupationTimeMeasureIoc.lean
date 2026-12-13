-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Measure.FiniteHorizon

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

theorem occupationTimeMeasure_Ioc {T : ℝ≥0} (s u : Set.Iic T) (hsu : s ≤ u) :
    occupationTimeMeasure T (Set.Ioc s u) =
      ENNReal.ofReal ((u.1 : ℝ) - (s.1 : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.occupationTimeMeasure_Ioc_provider s u hsu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
