module

public import KPZInvariance.Frozen.BI.K12aBridgeProjection.NoiseTestMeasurableSpace

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

instance noiseTestBorelSpace :
    BorelSpace (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) := ⟨rfl⟩

end KPZInvariance
