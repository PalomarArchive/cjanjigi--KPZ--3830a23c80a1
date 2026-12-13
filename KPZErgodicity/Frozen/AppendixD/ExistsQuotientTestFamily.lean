-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.IsQuotientTestFamily

import KPZErgodicity.AppendixD.Provider.ExistsQuotientTestFamily

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `sec:quotient`: there is a nonnegative LF-dense test family with the printed
nonzero-test and interval-support properties. -/
theorem exists_quotient_test_family : ∃ φ : ℕ → C_c(ℝ, ℝ),
    is_quotient_test_family φ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixD.exists_quotient_test_family_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixD

end
-- FROZEN_ANCHOR_SUFFIX_END
