module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.Rescale
public import Mathlib.Topology.ContinuousMap.Ordered

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def mollifiedHeight (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (B : C(ℝ, ℝ)) (y : ℝ) : ℝ :=
  ∫ v, φ.rescale ε v * (B (y - v) - B (-v))

end KPZInvariance
