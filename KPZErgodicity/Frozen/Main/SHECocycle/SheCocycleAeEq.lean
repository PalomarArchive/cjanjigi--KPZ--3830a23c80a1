module

public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocyclePhi

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

def she_cocycle_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D E : SHECocycle B) : Prop :=
  ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (f : AppendixCExtension.State),
    sheCocyclePhi D t ω f = sheCocyclePhi E t ω f

end KPZErgodicity

end
