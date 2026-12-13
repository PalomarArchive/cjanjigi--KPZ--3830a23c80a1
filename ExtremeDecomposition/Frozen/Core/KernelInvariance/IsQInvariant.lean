module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def IsQInvariant {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) (A : Set Ω) : Prop :=
  MeasurableSet[m] A ∧ @KernelActsOnFunction Ω m Q
    (A.indicator (fun _ : Ω => (1 : ℝ))) (A.indicator (fun _ : Ω => (1 : ℝ)))

end ExtremeDecomposition

end
