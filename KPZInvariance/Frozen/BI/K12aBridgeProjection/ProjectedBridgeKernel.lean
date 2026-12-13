module

public import KPZInvariance.Frozen.BI.K2PathKernels.PathKernel
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def projectedBridgeKernel (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (K : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) [FiniteDimensional ℝ K]
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : K :=
  K.orthogonalProjectionOnto (pathKernel φ ε s T X)

end KPZInvariance
