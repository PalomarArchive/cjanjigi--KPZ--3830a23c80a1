module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def kernelRow {Ω : Type*} [m : MeasurableSpace Ω] (Q : @MarkovKernel Ω m)
    (ω : Ω) : @ProbabilityMeasure Ω m :=
  ⟨Q.val ω, Q.property.isProbabilityMeasure ω⟩

end ExtremeDecomposition

end
