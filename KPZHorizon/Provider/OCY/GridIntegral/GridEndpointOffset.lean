module

public import KPZHorizon.OCY.GridIntegral

@[expose] public section

namespace KPZHorizon

/-- H `lem:int_conv`: the endpoint floor difference has error of absolute
value less than one. -/
theorem grid_endpoint_offset_provider (s t : ℝ) (hst : s < t) (N : ℕ+) :
    0 ≤ gridLevelGap N s t ∧ -1 < gridEndpointOffset N s t ∧
      gridEndpointOffset N s t < 1 :=
  grid_endpoint_offset_impl s t hst N

end KPZHorizon

end
