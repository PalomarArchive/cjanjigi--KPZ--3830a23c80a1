-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ICMTestFamily
import GreensCDRP.Topology.Provider.ICMTestFamilyExists

@[expose] public section

namespace GreensCDRP

theorem exists_icm_test_family :
    ∃ φ : ℕ → ℝ → ℝ, IsICMTestFamily φ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.exists_icm_test_family
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
