-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
import KPZHorizon.Provider.SHE.InitialData.SheSolutionFromDataExists

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace KPZHorizon

theorem she_solution_from_data_exists {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ f : ℝ → ℝ, GreensCDRP.she_initial_data f → ∀ β : ℝ, 0 < β →
      ∀ s : ℝ, ∃! U : C(Set.Ioi s × ℝ, ℝ),
        ∀ p : Set.Ioi s × ℝ,
          GreensCDRP.she_solution_value (Z ω) β s p.1.1 p.2 p.1.2 f (U p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_solution_from_data_exists_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
