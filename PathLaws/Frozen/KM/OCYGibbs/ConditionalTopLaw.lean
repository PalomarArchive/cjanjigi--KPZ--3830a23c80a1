module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import PathLaws.Frozen.KM.OCYEnsemble.OCYTransform
public import PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLaw
public import PathLaws.Frozen.KM.OCYGibbs.SegmentPaths
public import PathLaws.Frozen.KM.OCYGibbs.TopSegment
public import PathLaws.Frozen.KM.OCYGibbs.ExteriorRestriction
public import PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLawProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

noncomputable def conditionalTopLaw (N : ℕ) (a b : ℝ) (ha : 0 < a)
    (T : OCYTransform N) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (w : InputPaths N) : Measure (SegmentPaths a b) :=
  condDistrib (fun v => topSegment N a b ha (T.1 v))
    (fun v => exteriorRestriction N a b (T.1 v)) (brownianInputLaw N W)
    (exteriorRestriction N a b (T.1 w))

end PathLaws.Polymer.OCY

end
