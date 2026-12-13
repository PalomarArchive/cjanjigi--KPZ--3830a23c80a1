module

public import KPZErgodicity.Frozen.Main.SHECocycle.SHECocycle
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

def is_she_invariant_graph {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B)
    (f : Ω → AppendixCExtension.State) : Prop :=
  @AppendixE.Cocycle.is_invariant_graph Ω AppendixCExtension.State _ D.1 _ P B D.2 f

end KPZErgodicity

end
