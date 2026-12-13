module

public import KPZInvariance.Frozen.BI.K2PathKernels.FrozenPathTest
public import KPZInvariance.Frozen.BI.K2PathKernels.RescaleHasCompactSupport
public import GaussianAnalysis.Frozen.BI.A1Mollifier.RescaleProperties

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def pathKernel (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
  frozenPathTest s T (φ.rescale ε) (φ.rescale_properties_provider ε).1.continuous
    (rescale_hasCompactSupport φ ε) X

end KPZInvariance
