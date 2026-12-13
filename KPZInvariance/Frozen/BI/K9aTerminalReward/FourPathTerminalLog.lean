module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.IntervalTest
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace KPZInvariance

noncomputable def fourPathTerminalLog (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ‖∑ i : Fin 4, φ.intervalTest ε (y i)‖ ^ 2 / 2

end KPZInvariance
