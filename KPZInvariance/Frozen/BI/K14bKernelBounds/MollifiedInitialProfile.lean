module

public import KPZInvariance.Frozen.BI.K2PathKernels.MollifiedHeight
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

noncomputable def mollifiedInitialProfile (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (B : C(ℝ, ℝ)) (y : ℝ) : ℝ :=
  Real.exp (mollifiedHeight φ ε B y)

end KPZInvariance

end
