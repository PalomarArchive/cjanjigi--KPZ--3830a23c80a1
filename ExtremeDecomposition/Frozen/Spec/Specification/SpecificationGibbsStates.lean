module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Spec.Specification.Specification
public import ExtremeDecomposition.Frozen.Spec.Specification.IsGibbsState

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

def Specification.gibbsStates {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω]
    (spec : Specification L Ω) : Set (ProbabilityMeasure Ω) :=
  {P | IsGibbsState spec P}

end ExtremeDecomposition

end
