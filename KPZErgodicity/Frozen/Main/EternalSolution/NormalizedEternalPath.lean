module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstBorelSpaceProfile
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

abbrev NormalizedEternalPath :=
  {u : C(ℝ, AppendixCExtension.Profile) // (u 0).1 0 = 1}

end KPZErgodicity

end
