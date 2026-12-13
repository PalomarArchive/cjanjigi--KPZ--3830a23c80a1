module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

abbrev PolymerGaussianSpace :=
  WithLp 2 (Lp ℝ 2 (volume : Measure (ℝ × ℝ)) × Lp ℝ 2 (volume : Measure ℝ))

end KPZInvariance

end
