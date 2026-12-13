module

public import KPZInvariance.Frozen.BI.K17bSlice.InstMeasurableSpaceCicmSlice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

instance instBorelSpaceCicmSlice : BorelSpace CicmSlice := ⟨rfl⟩

end KPZInvariance
