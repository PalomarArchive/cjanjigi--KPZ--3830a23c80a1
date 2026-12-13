module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYGibbs.SegmentPaths
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

noncomputable def freeTopBridge (N : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (η : EnsemblePaths N) :
    ProbabilityMeasure (SegmentPaths a b) :=
  PathLaws.brownianBridgeLaw hab (η 0 ⟨a, ha⟩) (η 0 ⟨b, ha.trans hab⟩) W

end PathLaws.Polymer.OCY

end
