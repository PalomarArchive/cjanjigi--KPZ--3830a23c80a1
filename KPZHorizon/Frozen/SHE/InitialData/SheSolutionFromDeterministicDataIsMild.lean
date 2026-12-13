-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.MildSolutions.BG.HasContinuousPathOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsModificationOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsIndistinguishableOn
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
import KPZHorizon.Provider.SHE.InitialData.SheSolutionFromDeterministicDataIsMild

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace KPZHorizon

theorem she_solution_from_deterministic_data_is_mild {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β)
    (s : ℝ) (f : ℝ → ℝ) (hf : GreensCDRP.she_initial_data f) :
    (∀ (t : ℝ), s < t → ∀ y : ℝ,
      Integrable (fun x => GreensCDRP.heat (t - s) (y - x) * f x)) ∧
    ∃ U : ℝ → ℝ → Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ (t : ℝ) (hst : s < t) (y : ℝ),
        GreensCDRP.she_solution_value (Z ω) β s t y hst f (U t y ω)) ∧
      GreensCDRP.IsMildSolution P W s (GreensCDRP.noiseFiltration P W s) β
        (fun t y _ => ∫ x : ℝ, GreensCDRP.heat (t - s) (y - x) * f x) U ∧
      (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ioi s) U ω) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        GreensCDRP.IsMildSolution P W s (GreensCDRP.noiseFiltration P W s) β
          (fun t y _ => ∫ x : ℝ, GreensCDRP.heat (t - s) (y - x) * f x) V →
        GreensCDRP.IsModificationOn P (Set.Ioi s) V U ∧
        ((∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ioi s) V ω) →
          GreensCDRP.IsIndistinguishableOn P (Set.Ioi s) V U) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_solution_from_deterministic_data_is_mild_provider P W hW Z hZ β hβ s f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
