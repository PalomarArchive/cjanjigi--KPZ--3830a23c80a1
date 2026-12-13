module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def invariantMeasures {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) : Set (@ProbabilityMeasure Ω m) :=
  {P | @IsInvariantMeasure Ω m Q P}

end ExtremeDecomposition

end
