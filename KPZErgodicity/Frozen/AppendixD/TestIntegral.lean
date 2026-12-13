module

public import KPZErgodicity.Frozen.AppendixD.PositiveRadonMeasure

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `∫ ψ dμ` in `sec:quotient`, paired with its integrability and defining equation.
The compact test and Radon carrier ensure that this is always a finite integral. -/
noncomputable def testIntegral (μ : PositiveRadonMeasure) (ψ : C_c(ℝ, ℝ)) :
    {r : ℝ // Integrable ψ μ.1 ∧ r = ∫ x : ℝ, ψ x ∂μ.1} := by
  letI : IsFiniteMeasureOnCompacts μ.1 := μ.2
  exact ⟨∫ x : ℝ, ψ x ∂μ.1,
    ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport, rfl⟩

end KPZErgodicity.AppendixD

end
