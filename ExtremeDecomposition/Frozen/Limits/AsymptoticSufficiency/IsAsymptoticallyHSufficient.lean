module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsHSufficientStatistic
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.TendstoKernelMAE

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def IsAsymptoticallyHSufficient {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Qn : ℕ → MarkovKernel Ω) : Prop :=
  ∃ Q : MarkovKernel Ω, IsHSufficientStatistic M Q ∧ TendstoKernelMAE M Qn Q

end ExtremeDecomposition

end
