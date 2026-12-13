-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.RowLevel
import PathLaws.Provider.DL.FiniteLastPassage.RowLevelInjective

@[expose] public section

namespace PathLaws.DL

theorem rowLevel_injective (k : ℕ) (ℓ : ℤ) :
    Function.Injective (rowLevel (k := k) ℓ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.rowLevel_injective_provider k ℓ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
