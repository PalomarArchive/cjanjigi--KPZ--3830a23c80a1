module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The density deficit `(1-f)⁺` in `lm:var-dist`, for a nonnegative real density. -/
noncomputable def densityDeficit {Ω : Type*} (f : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  max (1 - (f ω : ℝ)) 0

end KPZErgodicity.AppendixC

end
