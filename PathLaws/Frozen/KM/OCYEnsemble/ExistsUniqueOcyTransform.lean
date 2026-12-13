-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYEnsemble.IsOcyTransform
public import PathLaws.Polymer.OCY.Ensemble

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

theorem existsUnique_ocy_transform (N : ℕ) :
    ∃! T : InputPaths N → EnsemblePaths N, is_ocy_transform N T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.OCY.existsUnique_ocy_transform_provider N
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.OCY

end
-- FROZEN_ANCHOR_SUFFIX_END
