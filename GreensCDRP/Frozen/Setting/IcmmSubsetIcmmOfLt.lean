-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ICMM
import GreensCDRP.Setting.Provider.ICMMAnti

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem icmm_subset_icmm_of_lt :
    ∀ p q : ℝ≥0, p < q → icmm q ⊆ icmm p :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.icmm_subset_icmm_of_lt
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
