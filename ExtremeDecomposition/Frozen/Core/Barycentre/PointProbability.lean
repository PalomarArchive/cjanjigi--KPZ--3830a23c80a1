module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

noncomputable def pointProbability {Ω : Type*} [MeasurableSpace Ω]
    (ω : Ω) : ProbabilityMeasure Ω :=
  ⟨Measure.dirac ω, inferInstance⟩

end ExtremeDecomposition

end
