module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.BI.A1Mollifier.IntervalTest
public import KPZInvariance.Frozen.BI.K2PathKernels.PathKernel
public import KPZInvariance.Frozen.BI.K4Directional.PolymerGaussianSpace

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def polymerLogKernel (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : PolymerGaussianSpace :=
  WithLp.toLp 2 (pathKernel φ ε s T X, φ.intervalTest ε (X ⟨T, T.2, le_rfl⟩))

end KPZInvariance

end
