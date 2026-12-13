-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYEnsemble.PositiveRestriction
public import PathLaws.Frozen.KM.OCYEnsemble.TransformWord
public import PathLaws.Frozen.KM.OCYEnsemble.TransformSteps
public import PathLaws.Polymer.OCY.Ensemble

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

theorem existsUnique_transform_output (N : ℕ) (w : InputPaths N) :
    ∃! η : EnsemblePaths N,
      transform_steps N (transformWord N) (positiveRestriction N w) η :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Polymer.OCY.existsUnique_transform_output_provider N w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Polymer.OCY

end
-- FROZEN_ANCHOR_SUFFIX_END
