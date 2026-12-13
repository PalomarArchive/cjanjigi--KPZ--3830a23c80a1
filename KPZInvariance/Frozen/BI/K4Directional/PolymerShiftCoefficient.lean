module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import KPZInvariance.Frozen.BI.K4Directional.PolymerGaussianSpace
public import KPZInvariance.Frozen.BI.K4Directional.PolymerLogKernel

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def polymerShiftCoefficient (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (g : PolymerGaussianSpace) (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℝ :=
  inner ℝ (polymerLogKernel φ ε s T X) g

end KPZInvariance

end
