module

public import KPZErgodicity.Frozen.Main.MarkovEvolution.HeightStateEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.HeightTransitionLaw
public import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

/-- `eq:genKPZ`, `sec:KPZer`, `SHE`: exponentiation conjugates the pinned height
 evolution and its transition law to the normalized SHE, including the initial time. -/
theorem height_evolution_conjugacy_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (s : ℝ) (t : Set.Ici s) (ω : AppendixCExtension.Sample M) (h : HeightState) :
    heightStateEvolution M s ⟨s, le_rfl⟩ ω h = h ∧
      expHeightState (heightStateEvolution M s t ω h) =
        AppendixCExtension.sols M s t ω (expHeightState h) ∧
      Measure.map expHeightState (heightTransitionLaw M s t h) =
        AppendixCExtension.sheKernel M s t (expHeightState h) := by
  -- Restrict the profile inverse identities to the zero/one pinned subtypes.
  have hleft : Function.LeftInverse logDensityState expHeightState := by
    intro g
    exact Subtype.ext (GreensCDRP.logCICM_expCKPZ g.1)
  have hright : Function.RightInverse logDensityState expHeightState := by
    intro f
    exact Subtype.ext (GreensCDRP.expCKPZ_logCICM f.1)
  -- The same restriction preserves continuity, hence measurability.
  have hexp : Continuous expHeightState :=
    (GreensCDRP.continuous_expCKPZ.comp continuous_subtype_val).subtype_mk _
  have hlog : Continuous logDensityState :=
    (GreensCDRP.continuous_logCICM.comp continuous_subtype_val).subtype_mk _
  refine ⟨?_, ?_, ?_⟩
  · -- At the initial time the SHE returns the initial pinned state for every sample.
    unfold heightStateEvolution
    rw [AppendixCExtension.sols_initial]
    exact hleft h
  · -- Hopf--Cole inversion holds sample by sample, also at the initial time.
    exact hright (AppendixCExtension.sols M s t ω (expHeightState h))
  · -- Push the height law through exp and cancel the exact inverse composition.
    unfold heightTransitionLaw
    rw [Measure.map_map hexp.measurable hlog.measurable]
    have hinverse : expHeightState ∘ logDensityState = id := funext hright
    rw [hinverse, Measure.map_id]

end KPZErgodicity

end
