module

public import KPZHorizon.SHE.InitialProfiles

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- H ZZf and KH-E29: initial-data adapter. -/
theorem she_solution_from_random_data_is_mild_provider {Ω : Type*} [MeasurableSpace Ω]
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
by
  exact she_solution_from_random_data_is_mild_core P W hW Z hZ β hβ s G hG X₀ hX₀ hdata hmom

end KPZHorizon

end
