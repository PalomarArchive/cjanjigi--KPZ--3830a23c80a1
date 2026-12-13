module

public import GaussianAnalysis.Frozen.BI.A6aTimeCellProducts.ChronologicalTensorKernel
public import KPZInvariance.Frozen.BI.K2PathKernels.FrozenPathFunction
public import GaussianAnalysis.Frozen.BI.A1Mollifier.Rescale

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

noncomputable def pathChronologicalKernel (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) (n : ℕ)
    (z : Fin n → ℝ × ℝ) : ℝ :=
  GaussianAnalysis.chronologicalTensorKernel
    (frozenPathFunction s T (φ.rescale ε) X) n z

end KPZInvariance

end
