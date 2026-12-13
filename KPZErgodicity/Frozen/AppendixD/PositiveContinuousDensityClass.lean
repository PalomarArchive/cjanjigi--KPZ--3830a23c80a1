module

public import KPZErgodicity.Frozen.AppendixD.PositiveRadonMeasure

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- The set in `mm8`: Radon measures represented by a strictly positive continuous
Lebesgue density. Gaussian integrability is not part of this appendix's density class. -/
def positiveContinuousDensityClass : Set PositiveRadonMeasure :=
  {μ | ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x : ℝ, 0 < f x) ∧
    μ.1 = volume.withDensity (fun x => ENNReal.ofReal (f x))}

end KPZErgodicity.AppendixD

end
