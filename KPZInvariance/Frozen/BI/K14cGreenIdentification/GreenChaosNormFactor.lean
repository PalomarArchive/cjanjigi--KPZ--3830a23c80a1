module

public import GreensCDRP.Analysis.RhoKCoefficient

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

noncomputable def greenChaosNormFactor (T : {a : ℝ // 0 < a}) (n : ℕ) : ℝ :=
  Real.sqrt (GreensCDRP.rhoKNormCoefficient n * (T : ℝ) ^ ((n : ℝ) / 2))

end KPZInvariance

end
