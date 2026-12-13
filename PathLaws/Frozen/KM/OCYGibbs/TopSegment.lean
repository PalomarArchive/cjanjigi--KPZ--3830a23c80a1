module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYGibbs.SegmentPaths

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

def topSegment (N : ℕ) (a b : ℝ) (ha : 0 < a) (η : EnsemblePaths N) :
    SegmentPaths a b :=
  ⟨fun s => η 0 ⟨s.1, ha.trans_le s.2.1⟩, by fun_prop⟩

end PathLaws.Polymer.OCY

end
