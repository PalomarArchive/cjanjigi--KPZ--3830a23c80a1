module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

def HasAveragingProperty {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) : Prop :=
  ∀ f g : Ω → ℝ, IsBoundedMeasurable m f → IsBoundedMeasurable m g →
    ∃ Qf Qg QfQg : Ω → ℝ,
      @KernelActsOnFunction Ω m Q f Qf ∧ @KernelActsOnFunction Ω m Q g Qg ∧
      @KernelActsOnFunction Ω m Q (fun ω => f ω * Qg ω) QfQg ∧
      ∀ ω : Ω, QfQg ω = Qf ω * Qg ω

end ExtremeDecomposition

end
