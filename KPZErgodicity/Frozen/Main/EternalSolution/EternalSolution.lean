module

public import KPZErgodicity.Frozen.Main.EternalSolution.IsEternalSolution

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

abbrev EternalSolution {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability) :=
  {u : Ω → NormalizedEternalPath // is_eternal_solution M B u}

end KPZErgodicity

end
