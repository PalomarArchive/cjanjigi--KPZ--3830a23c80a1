-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.HasJumpTimes
import PathLaws.Provider.DL.FiniteLastPassage.ExistsUniqueJumpTimes

@[expose] public section

namespace PathLaws.DL

theorem existsUnique_jumpTimes {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (π : Path k ℓ xy) :
    ∃! t : jumpSimplex k xy, HasJumpTimes π t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.existsUnique_jumpTimes_provider π
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
