-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem heat_eq_variance_one (q z : ℝ) (hq : 0 < q) :
    GreensCDRP.heat q z =
      (Real.sqrt (2 * Real.pi * q))⁻¹ * Real.exp (-(z ^ 2) / (2 * q)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.heat_eq_variance_one_provider q z hq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
