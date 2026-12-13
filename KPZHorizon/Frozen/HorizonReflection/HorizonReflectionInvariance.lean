-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.Frozen.HorizonReflection.HorizonReflectedFamily
import KPZHorizon.Provider.HorizonReflection.HorizonReflectionInvariance

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues

namespace KPZHorizon

theorem horizon_reflection_invariance (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    IdentDistrib horizonReflectedFamily (fun F : HorizonPath => F.1) μ μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
