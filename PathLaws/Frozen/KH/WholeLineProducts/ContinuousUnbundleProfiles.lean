-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.WholeLineProducts.UnbundleProfiles
import PathLaws.Convergence.WholeLineProducts

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

theorem continuous_unbundleProfiles {ι : Type*} [Fintype ι] :
    Continuous (unbundleProfiles (ι := ι)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.WholeLine.continuous_unbundleProfiles_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.WholeLine

end
-- FROZEN_ANCHOR_SUFFIX_END
