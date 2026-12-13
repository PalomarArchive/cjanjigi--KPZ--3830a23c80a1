module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDatum

@[expose] public section

namespace KPZErgodicity.AppendixC

noncomputable section

/-- The time-independent data `f(r,x) = g(x)` in `specialW`. -/
def stationaryDatum (g : ℝ → PositiveReal) : InitialDatum := fun _ x => g x

end

end KPZErgodicity.AppendixC

end
