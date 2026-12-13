module

public import KPZInvariance.Frozen.BI.K2PathKernels.FrozenPathFunctionMemLp

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def frozenPathTest (s : ℝ) (T : ℝ≥0) (f : ℝ → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
  (frozenPathFunction_memLp s T f hf hc X).toLp (frozenPathFunction s T f X)

end KPZInvariance
