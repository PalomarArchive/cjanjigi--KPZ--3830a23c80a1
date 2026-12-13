module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatisticFor

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsSufficientStatistic {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (Q : @MarkovKernel Ω m) : Prop :=
  ∃ m₀ : MeasurableSpace Ω, @IsSufficientStatisticFor Ω m M m₀ Q

end ExtremeDecomposition

end
