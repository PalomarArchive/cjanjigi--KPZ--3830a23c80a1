module

public import KPZErgodicity.Frozen.Main.MarkovEvolution.HeightStateEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.HeightTransitionLaw
public import KPZErgodicity.AppendixC.MeasurableEvolution
public import KPZErgodicity.Main.State.QuotientReadouts

/-! Continuous height paths and their laws for `sec:KPZer`, `SHE`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `sec:KPZer`, `SHE`: height evolution has continuous paths and the prescribed transition law. -/
theorem height_markov_continuous_paths_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (s : ℝ) (h : HeightState) :
    (∀ ω : AppendixCExtension.Sample M,
      Continuous (fun t : Set.Ici s => heightStateEvolution M s t ω h)) ∧
      ∀ t : Set.Ici s,
        Measure.map (fun ω : AppendixCExtension.Sample M => heightStateEvolution M s t ω h)
          (AppendixCExtension.sampleProbability M) = heightTransitionLaw M s t h := by
  -- Apply the continuous logarithm to each continuous normalized SHE path.
  have hlog : Continuous logDensityState := exp_log_homeomorphisms_provider.2.2.2.2.2.2.2
  constructor
  · intro ω
    exact hlog.comp (AppendixCExtension.continuous_sols M s ω (expHeightState h))
  · intro t
    -- The fixed-time readout is measurable with its initial state held fixed.
    have hsol : Measurable (fun ω : AppendixCExtension.Sample M =>
        AppendixCExtension.sols M s t ω (expHeightState h)) :=
      (((AppendixCExtension.readouts_measurable_provider M).1 s).2 t).of_uncurry_right
    -- Compose the two pushforwards defining the transition law.
    unfold heightTransitionLaw AppendixCExtension.sheKernel heightStateEvolution
    exact (Measure.map_map hlog.measurable hsol).symm

end KPZErgodicity

end
