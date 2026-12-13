module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatistic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsHSufficientStatistic {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (Q : @MarkovKernel Ω m) : Prop :=
  @IsSufficientStatistic Ω m M Q ∧ @HasRowsInClass Ω m M Q

end ExtremeDecomposition

end
