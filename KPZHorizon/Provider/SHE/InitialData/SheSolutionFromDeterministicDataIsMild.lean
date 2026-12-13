module

public import GreensCDRP.SHE.SolutionFromData

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- H ZZf, Green prop:IC and KH-E29: reuse the companion initial-data theorem. -/
theorem she_solution_from_deterministic_data_is_mild_provider {Ω : Type*} [MeasurableSpace Ω]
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
by
  exact GreensCDRP.she_solution_from_deterministic_data_is_mild_general P W hW Z hZ β hβ s f hf

end KPZHorizon

end
