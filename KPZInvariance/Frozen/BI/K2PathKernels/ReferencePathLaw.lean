module

public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import PathLaws.Frozen.BI.P10aBridgeDisintegration.BrownianSegment

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def referencePathLaw (ν : StandardWienerLaw)
    (T : ℝ≥0) (x : ℝ) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
  ν.1.toMeasure.map (PathLaws.brownianSegment T x)

end KPZInvariance
