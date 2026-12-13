module

public import KPZErgodicity.Frozen.AppendixD.VagueTopology
public import KPZErgodicity.Frozen.AppendixD.PositiveContinuousDensityClass
public import KPZErgodicity.General.Radon.ContinuousDensityBorel

/-!
The Borel density class of `lm:density` in the installed function representation.
-/

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- `lm:density` / `mm8`: Radon measures with strictly positive continuous
Lebesgue densities form a Borel set for the vague topology. -/
theorem positive_continuous_density_borel_provider :
    @MeasurableSet PositiveRadonMeasure (@borel PositiveRadonMeasure vagueTopology)
      positiveContinuousDensityClass := by
  -- Apply the countable density test after identifying the density representations.
  have hclass : positiveContinuousDensityClass =
      {ν : KPZErgodicity.Measure.PositiveRadonMeasure |
        ∃ f : C(ℝ, ℝ), (∀ x, 0 < f x) ∧
          ν.1 = volume.withDensity (fun x => ENNReal.ofReal (f x))} := by
    ext ν
    constructor
    · rintro ⟨f, hf, hpos, hν⟩
      exact ⟨⟨f, hf⟩, hpos, hν⟩
    · rintro ⟨f, hpos, hν⟩
      exact ⟨f, f.continuous, hpos, hν⟩
  rw [hclass]
  exact KPZErgodicity.Measure.positive_continuous_density_borel

end KPZErgodicity.AppendixD

end
