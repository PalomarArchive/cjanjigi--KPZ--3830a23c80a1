module

public import KPZInvariance.Frozen.BI.K3Regularity.SpatialTestFunction
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def spatialTestL2 (f : SpatialTestFunction) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2 (p := 2)).toLp f.1

end KPZInvariance

end
