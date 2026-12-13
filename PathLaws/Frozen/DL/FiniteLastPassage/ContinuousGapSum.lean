-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.GapSum
import PathLaws.Provider.DL.FiniteLastPassage.ContinuousGapSum

@[expose] public section

namespace PathLaws.DL

theorem continuous_gapSum {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    Continuous (gapSum f (xy := xy)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.continuous_gapSum_provider f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
