module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Spec.Specification.Specification

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

abbrev Specification.tailField {L Ω : Type*} [PartialOrder L] [MeasurableSpace Ω]
    (spec : Specification L Ω) : MeasurableSpace Ω :=
  ⨅ Λ : L, spec.field Λ

end ExtremeDecomposition

end
