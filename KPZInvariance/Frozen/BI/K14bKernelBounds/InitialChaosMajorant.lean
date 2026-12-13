module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

noncomputable def initialChaosMajorant (T : {a : ℝ // 0 < a}) (n : ℕ) : ℝ :=
  (Real.sqrt T / 2) ^ n / Real.Gamma (1 + (n : ℝ) / 2)

end KPZInvariance

end
