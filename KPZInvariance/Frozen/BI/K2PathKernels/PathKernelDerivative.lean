module

public import KPZInvariance.Frozen.BI.K2PathKernels.PathKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def pathKernelDerivative (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
  frozenPathTest s T (deriv (φ.rescale ε))
    ((φ.rescale_properties_provider ε).1.continuous_deriv (by simp))
    (rescale_hasCompactSupport φ ε).deriv X

end KPZInvariance
