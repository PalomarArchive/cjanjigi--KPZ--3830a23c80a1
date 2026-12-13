-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Topology.Instances.PNat
public import KPZHorizon.Frozen.OCY.GridIntegral.GridEndpointOffsetDef
import KPZHorizon.Provider.OCY.GridIntegral.GridEndpointOffset

@[expose] public section

open Filter

namespace KPZHorizon

theorem grid_endpoint_offset (s t : ℝ) (hst : s < t) (N : ℕ+) :
    0 ≤ gridLevelGap N s t ∧ -1 < gridEndpointOffset N s t ∧
      gridEndpointOffset N s t < 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.grid_endpoint_offset_provider s t hst N
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
