module

public import KPZErgodicity.Frozen.Main.EternalSolution.NormalizedEternalPath
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBase

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

def has_eternal_shift_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : AppendixE.WhiteNoiseBase P) (u : Ω → NormalizedEternalPath) : Prop :=
  ∀ r : ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ,
    AppendixCExtension.normalize ((u (B.theta r ω)).1 t) =
      AppendixCExtension.normalize ((u ω).1 (t + r))

end KPZErgodicity

end
