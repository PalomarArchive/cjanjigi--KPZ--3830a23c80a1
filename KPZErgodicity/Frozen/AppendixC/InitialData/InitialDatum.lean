module

public import KPZErgodicity.Frozen.AppendixC.InitialData.NonpositiveTime
public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal

@[expose] public section

namespace KPZErgodicity.AppendixC

noncomputable section

/-- The time-dependent positive functions of `def:initF`, before imposing its conditions. -/
abbrev InitialDatum := NonpositiveTime → ℝ → PositiveReal

end

end KPZErgodicity.AppendixC

end
