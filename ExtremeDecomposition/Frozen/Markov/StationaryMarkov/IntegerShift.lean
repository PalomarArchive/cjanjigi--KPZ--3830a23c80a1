module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def integerShift {E : Type*} (k : ℤ) (ω : ℤ → E) : ℤ → E := fun s => ω (s + k)

end ExtremeDecomposition

end
