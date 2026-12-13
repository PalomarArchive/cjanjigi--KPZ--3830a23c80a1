-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyScalingPrefactor
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarTemperature
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarCenter
import KPZHorizon.Provider.SHE.HorizonInvariant.SheInvarScalingPrefactor

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

theorem she_invar_scaling_prefactor (β : PositiveTemperature) (N : ℕ+)
    (t x y : ℝ) :
    ocyScalingPrefactor N (sheInvarTemperature β N) 0 t x y =
      Real.sqrt (N : ℝ) * Real.exp
        (-((N : ℝ) + β.1 ^ 2 * Real.sqrt (N : ℝ) / 2) * t -
          sheInvarCenter β N * (y - x)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_invar_scaling_prefactor_provider β N t x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
