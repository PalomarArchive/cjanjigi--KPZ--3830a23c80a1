module

public import GreensCDRP.SHE.SolutionFromData

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- H ZZf, Green prop:IC and KH-E29: reuse the companion initial-data theorem. -/
theorem she_solution_from_data_exists_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ f : ℝ → ℝ, GreensCDRP.she_initial_data f → ∀ β : ℝ, 0 < β →
      ∀ s : ℝ, ∃! U : C(Set.Ioi s × ℝ, ℝ),
        ∀ p : Set.Ioi s × ℝ,
          GreensCDRP.she_solution_value (Z ω) β s p.1.1 p.2 p.1.2 f (U p) :=
by
  exact GreensCDRP.she_solution_from_data_exists_general P W hW Z hZ

end KPZHorizon

end
