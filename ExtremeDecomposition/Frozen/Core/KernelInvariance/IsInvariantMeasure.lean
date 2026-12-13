module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsInvariantMeasure {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) (P : @ProbabilityMeasure Ω m) : Prop :=
  @KernelActsOnMeasure Ω m Q P P

end ExtremeDecomposition

end
