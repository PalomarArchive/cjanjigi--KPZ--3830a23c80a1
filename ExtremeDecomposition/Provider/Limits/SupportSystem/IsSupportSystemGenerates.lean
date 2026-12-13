module

public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsSupportSystem
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- A support system generates the ambient measurable field, by Dynkin §4.2.B. -/
theorem IsSupportSystem.generates_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (W : Set (Ω → ℝ)) (hW : IsSupportSystem W) :
    (⨆ f : W, MeasurableSpace.comap f.val inferInstance) = m := by
  classical
  let mW : MeasurableSpace Ω := ⨆ f : W, MeasurableSpace.comap f.val inferInstance
  -- Each support test is ambient measurable, so its generated field is smaller.
  have hle : mW ≤ m := by
    refine iSup_le fun f => ?_
    exact (hW.2.1 f.val f.property).1.comap_le
  -- Measurable tests for the generated field form the closure class in §4.2.B.
  have htests : ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
      @Measurable Ω ℝ mW inferInstance f := by
    apply hW.2.2.2 {f | @Measurable Ω ℝ mW inferInstance f}
    · intro f hf
      exact Measurable.of_comap_le (le_iSup (fun g : W =>
        MeasurableSpace.comap g.val inferInstance) ⟨f, hf⟩)
    · intro f hf g hg
      exact hf.add hg
    · intro c f hf
      exact measurable_const.mul hf
    · intro f g hf hfg
      exact measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hfg.1)
  -- Ambient event indicators therefore make every ambient event generated-measurable.
  have hge : m ≤ mW := by
    intro s hs
    have hind : IsBoundedMeasurable m (s.indicator (fun _ : Ω => (1 : ℝ))) := by
      refine ⟨measurable_const.indicator hs, 1, ?_⟩
      intro ω
      by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω]
        exact le_of_eq (abs_one)
      · rw [Set.indicator_of_notMem hω]
        simpa only [abs_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
    exact (measurable_indicator_const_iff (1 : ℝ)).mp (htests _ hind)
  exact le_antisymm hle hge

end ExtremeDecomposition

end
