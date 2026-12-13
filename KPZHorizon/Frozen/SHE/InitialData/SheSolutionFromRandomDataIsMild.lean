-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.MildSolutions.BG.HasExponentiallyBoundedInitialMoments
public import GreensCDRP.Frozen.MildSolutions.BG.HasContinuousPathOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsModificationOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsIndistinguishableOn
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
import KPZHorizon.Provider.SHE.InitialData.SheSolutionFromRandomDataIsMild

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace KPZHorizon

theorem she_solution_from_random_data_is_mild {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : GreensCDRP.IsNoiseCompatible P W s G) (X₀ : Ω → C(ℝ, ℝ))
    (hX₀ : Measurable[G s le_rfl] X₀)
    (hdata : ∀ᵐ ω ∂P, GreensCDRP.she_initial_data (X₀ ω))
    (hmom : GreensCDRP.HasExponentiallyBoundedInitialMoments P X₀) :
    (∀ᵐ ω ∂P, ∀ (t : ℝ), s < t → ∀ y : ℝ,
      Integrable (fun x => GreensCDRP.heat (t - s) (y - x) * X₀ ω x)) ∧
    ∃ U : ℝ → ℝ → Ω → ℝ,
      (∀ y ω, U s y ω = X₀ ω y) ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ) (hst : s < t) (y : ℝ),
        GreensCDRP.she_solution_value (Z ω) β s t y hst (X₀ ω) (U t y ω)) ∧
      GreensCDRP.IsMildSolution P W s G β
        (fun t y ω => ∫ x : ℝ, GreensCDRP.heat (t - s) (y - x) * X₀ ω x) U ∧
      (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ici s) U ω) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        GreensCDRP.IsMildSolution P W s G β
          (fun t y ω => ∫ x : ℝ, GreensCDRP.heat (t - s) (y - x) * X₀ ω x) V →
        GreensCDRP.IsModificationOn P (Set.Ioi s) V U ∧
        ((∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ioi s) V ω) →
          GreensCDRP.IsIndistinguishableOn P (Set.Ioi s) V U) ∧
        ((∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ici s) V ω) →
          GreensCDRP.IsIndistinguishableOn P (Set.Ici s) V U) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_solution_from_random_data_is_mild_provider P W hW Z hZ β hβ s G hG X₀ hX₀ hdata hmom
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
