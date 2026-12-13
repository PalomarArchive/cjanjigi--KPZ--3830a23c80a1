module

public import KPZErgodicity.Frozen.AppendixC.InitialData.NegativeReal
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace KPZErgodicity.AppendixC

open Filter

noncomputable section

/-- Approach to negative infinity on the negative ray (`W1`--`W''`, `G1`--`G2`). -/
def negativeInfinity : Filter NegativeReal :=
  Filter.comap (fun r : NegativeReal => (r : ℝ)) atBot

end

end KPZErgodicity.AppendixC

end
