-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.HasJumpTimes
import PathLaws.Provider.DL.FiniteLastPassage.ExistsUniquePath

@[expose] public section

namespace PathLaws.DL

theorem existsUnique_path {k : ℕ} (ℓ : ℤ) {xy : TimeInterval}
    (t : jumpSimplex k xy) :
    ∃! π : Path k ℓ xy, HasJumpTimes π t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.existsUnique_path_provider ℓ t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
