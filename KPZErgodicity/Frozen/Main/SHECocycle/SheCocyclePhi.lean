module

public import KPZErgodicity.Frozen.Main.SHECocycle.SHECocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

def sheCocyclePhi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B)
    (t : ℝ≥0) (ω : Ω) (f : AppendixCExtension.State) : AppendixCExtension.State :=
  @AppendixE.Cocycle.phi Ω AppendixCExtension.State _ D.1 _ P B D.2 t ω f

end KPZErgodicity

end
