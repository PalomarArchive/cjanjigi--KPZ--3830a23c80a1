module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.BI.A1Mollifier.SlopeTest
public import GaussianAnalysis.Frozen.BI.A1Mollifier.IntervalTest

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def initialSlopeContraction (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (w z : ℝ) : ℝ :=
  inner ℝ (φ.intervalTest ε z) (φ.slopeTest ε w)

end KPZInvariance

end
