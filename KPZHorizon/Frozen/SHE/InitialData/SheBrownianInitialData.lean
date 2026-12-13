-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import GreensCDRP.Frozen.MildSolutions.BG.HasExponentiallyBoundedInitialMoments
public import GreensCDRP.Frozen.SHE.SheInitialData
public import KPZHorizon.Frozen.SHE.InitialData.SheBrownianInitialProfile
import KPZHorizon.Provider.SHE.InitialData.SheBrownianInitialData

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace KPZHorizon

theorem she_brownian_initial_data {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (hB : PathLaws.IsTwoSidedBrownianReal B P)
    (β : PathLaws.Queues.PositiveTemperature) (lam : ℝ) :
    (∀ᵐ ω ∂P, GreensCDRP.she_initial_data (sheBrownianInitialProfile β (B ω) lam)) ∧
      GreensCDRP.HasExponentiallyBoundedInitialMoments P
        (fun ω => sheBrownianInitialProfile β (B ω) lam) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_brownian_initial_data_provider P B hB β lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
