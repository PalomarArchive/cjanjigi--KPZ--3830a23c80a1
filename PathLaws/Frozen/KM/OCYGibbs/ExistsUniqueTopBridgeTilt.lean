-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYGibbs.SegmentPaths
public import PathLaws.Frozen.KM.OCYGibbs.IsTopBridgeTilt
public import PathLaws.Provider.KM.OCYGibbs.ExistsUniqueTopBridgeTilt

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

theorem existsUnique_top_bridge_tilt (N : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (η : EnsemblePaths N) :
    ∃! ν : ProbabilityMeasure (SegmentPaths a b),
      is_top_bridge_tilt N a b ha hab W η (ν : Measure (SegmentPaths a b)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.OCY.existsUnique_top_bridge_tilt_provider N a b ha hab W η
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.OCY

end
-- FROZEN_ANCHOR_SUFFIX_END
