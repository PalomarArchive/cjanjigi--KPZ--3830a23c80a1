module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition.PositiveFunctions

abbrev naturalMeasurableSpace {Z : Type*} (M : Set (Z → ℝ≥0∞)) : MeasurableSpace M :=
  MeasurableSpace.comap Subtype.val inferInstance

end ExtremeDecomposition.PositiveFunctions

end
