module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.Covariance
public import KPZInvariance.Frozen.BI.K3Regularity.SpatialTestFunction
public import Mathlib.Analysis.Convolution

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology Convolution

namespace KPZInvariance

noncomputable def steinCoefficient (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (f : SpatialTestFunction) : ℝ :=
  ∫ x, f.1 x * (φ.covariance ε ⋆ f.1) x

end KPZInvariance

end
