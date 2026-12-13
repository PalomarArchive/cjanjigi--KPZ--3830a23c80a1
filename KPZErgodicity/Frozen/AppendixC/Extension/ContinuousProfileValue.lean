-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.InstBorelSpaceProfile

import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `CICM`: joint evaluation is continuous in the source's density topology. -/
@[fun_prop]
theorem continuous_profile_value : Continuous (fun p : Profile × ℝ => p.1.1 p.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.continuous_profile_value_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
