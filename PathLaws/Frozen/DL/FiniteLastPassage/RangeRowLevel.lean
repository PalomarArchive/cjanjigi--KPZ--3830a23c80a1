-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.DL.FiniteLastPassage.RowLevel
public import Mathlib.Order.Interval.Set.Basic
import PathLaws.Provider.DL.FiniteLastPassage.RangeRowLevel

@[expose] public section

namespace PathLaws.DL

theorem range_rowLevel (k : ℕ) (ℓ : ℤ) :
    Set.range (rowLevel (k := k) ℓ) = Set.Icc (ℓ - (k : ℤ)) ℓ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.range_rowLevel_provider k ℓ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
