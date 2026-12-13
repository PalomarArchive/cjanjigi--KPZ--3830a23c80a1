module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

def familyInvariantMeasures {Ω T : Type*} [m : MeasurableSpace Ω]
    (V : T → (@MarkovKernel Ω m)) : Set (@ProbabilityMeasure Ω m) :=
  {P | ∀ t : T, @IsInvariantMeasure Ω m (V t) P}

end ExtremeDecomposition

end
