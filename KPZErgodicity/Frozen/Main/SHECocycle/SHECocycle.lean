module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstBorelSpaceState
public import KPZErgodicity.Frozen.AppendixE.Cocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

abbrev SHECocycle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : AppendixE.WhiteNoiseBase P) :=
  (d : MetricSpace AppendixCExtension.State) ×
    @AppendixE.Cocycle Ω AppendixCExtension.State _ d _ P B

end KPZErgodicity

end
