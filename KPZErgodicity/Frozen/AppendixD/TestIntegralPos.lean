-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.FullSupportMeasure
public import KPZErgodicity.Frozen.AppendixD.TestIntegral
public import KPZErgodicity.Frozen.AppendixD.QuotientTestFamily

import KPZErgodicity.AppendixD.Provider.TestIntegralPos

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `sec:quotient`: compact-test integrals of full-support measures are strictly
positive, so the reciprocals in the full-support distance are defined. -/
theorem test_integral_pos (φ : QuotientTestFamily) (μ : FullSupportMeasure) (j : ℕ) :
    Integrable (φ.1 j) μ.1.1 ∧ 0 < (testIntegral μ.1 (φ.1 j)).1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixD.test_integral_pos_provider φ μ j
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixD

end
-- FROZEN_ANCHOR_SUFFIX_END
