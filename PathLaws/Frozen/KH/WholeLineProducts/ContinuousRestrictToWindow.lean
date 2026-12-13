-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.WholeLineProducts.RestrictToWindow
import PathLaws.Convergence.WholeLineProducts

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

theorem continuous_restrictToWindow {E : Type*} [TopologicalSpace E] (m : ℕ) :
    Continuous (restrictToWindow (E := E) m) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.WholeLine.continuous_restrictToWindow_provider m
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.WholeLine

end
-- FROZEN_ANCHOR_SUFFIX_END
