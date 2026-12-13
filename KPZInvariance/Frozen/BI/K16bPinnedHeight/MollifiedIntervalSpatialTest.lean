module

public import KPZInvariance.Frozen.BI.K3Regularity.SpatialTestFunction
public import GaussianAnalysis.Frozen.BI.A1Mollifier.IntervalFunctionProperties
public import GaussianAnalysis.Frozen.BI.A1Mollifier.IntervalFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def mollifiedIntervalSpatialTest
    (φ : GaussianAnalysis.RealMollifier) (δ : {d : ℝ // 0 < d})
    (a : ℝ) : SpatialTestFunction :=
  ⟨φ.intervalFunction δ a, (φ.intervalFunction_properties_provider δ a).1,
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (φ.intervalFunction_properties_provider δ a).2.1⟩

end KPZInvariance

end
