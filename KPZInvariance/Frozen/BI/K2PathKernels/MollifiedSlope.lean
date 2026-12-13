module

public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedHeight
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def mollifiedSlope (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (B : C(ℝ, ℝ)) : ℝ → ℝ :=
  deriv (mollifiedHeight φ ε B)

end KPZInvariance
