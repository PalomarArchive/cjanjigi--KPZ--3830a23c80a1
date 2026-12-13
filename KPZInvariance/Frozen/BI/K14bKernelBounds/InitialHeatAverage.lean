module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

noncomputable def initialHeatAverage (q : {a : ℝ // 0 < a}) (b : ℝ → ℝ) (x : ℝ)
    (_hb : Integrable (fun y => GreensCDRP.heat q (x - y) * b y)
      (volume : Measure ℝ)) : ℝ :=
  ∫ y, GreensCDRP.heat q (x - y) * b y

end KPZInvariance

end
