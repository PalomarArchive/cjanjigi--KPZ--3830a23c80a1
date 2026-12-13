module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.BI.A1Mollifier.SlopeTest
public import KPZInvariance.Frozen.BI.K2PathKernels.PathKernelDerivative
public import KPZInvariance.Frozen.BI.K4Directional.PolymerGaussianSpace
public import KPZInvariance.Frozen.BI.K4Directional.PolymerNoise

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def polymerInsertionDirection (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0) (noise : PolymerNoise)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : PolymerGaussianSpace :=
  match noise with
  | .forcing => WithLp.toLp 2 (pathKernelDerivative φ ε s T X, 0)
  | .initialSlope => WithLp.toLp 2 (0, φ.slopeTest ε (X ⟨T, T.2, le_rfl⟩))

end KPZInvariance

end
