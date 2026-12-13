module

public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheInvariantGraph

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

abbrev InvariantProfile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B) :=
  {f : Ω → AppendixCExtension.State // is_she_invariant_graph D f}

end KPZErgodicity

end
