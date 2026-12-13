module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsQInvariant

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsInvariantField {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) (m₀ : MeasurableSpace Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet[m₀] A ↔ @IsQInvariant Ω m Q A

end ExtremeDecomposition

end
