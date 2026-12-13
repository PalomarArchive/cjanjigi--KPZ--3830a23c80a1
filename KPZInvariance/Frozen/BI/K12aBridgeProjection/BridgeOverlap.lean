module

public import KPZInvariance.Frozen.BI.K2PathKernels.PathKernel
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def bridgeOverlap (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℝ :=
  inner ℝ (pathKernel φ ε s T X) (pathKernel φ ε s T Y)

end KPZInvariance
