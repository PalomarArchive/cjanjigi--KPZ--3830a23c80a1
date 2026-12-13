module

public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace KPZErgodicity.AppendixC

open Filter

noncomputable section

/-- Approach to positive infinity on the positive ray (`G1`--`G2`). -/
def positiveInfinity : Filter PositiveReal :=
  Filter.comap (fun x : PositiveReal => (x : ℝ)) atTop

end

end KPZErgodicity.AppendixC

end
