module

public import KPZErgodicity.Frozen.Main.MarkovEvolution.HeightStateEvolution
public import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionIntegralAe
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability

/-! The normalized Hopf–Cole formula for height evolution. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal

/-- `eq:genKPZ`, `integrals`: normalized height evolution is the difference of
logarithms of the positive finite Green superpositions, with both integrability
conditions on one common event. -/
theorem height_state_evolution_log_formula_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω) :
    ∀ᵐ ω : AppendixCExtension.Sample M ∂(AppendixCExtension.sampleProbability M),
      ∀ (s : ℝ) (t : Set.Ici s) (hst : s < t.1) (h : HeightState) (x : ℝ),
    Integrable (fun y => GreensCDRP.greenFunction (M.green ω.1) 1 s y t.1 x hst *
      Real.exp (h.1.1 y)) ∧
    Integrable (fun y => GreensCDRP.greenFunction (M.green ω.1) 1 s y t.1 0 hst *
      Real.exp (h.1.1 y)) ∧
    0 < GreensCDRP.superposition (M.green ω.1) 1 s t.1 x hst
      (AppendixCExtension.density (expHeightState h).1) ∧
    GreensCDRP.superposition (M.green ω.1) 1 s t.1 x hst
      (AppendixCExtension.density (expHeightState h).1) < ⊤ ∧
    0 < GreensCDRP.superposition (M.green ω.1) 1 s t.1 0 hst
      (AppendixCExtension.density (expHeightState h).1) ∧
    GreensCDRP.superposition (M.green ω.1) 1 s t.1 0 hst
      (AppendixCExtension.density (expHeightState h).1) < ⊤ ∧
    (heightStateEvolution M s t ω h).1.1 x =
      Real.log (GreensCDRP.superposition (M.green ω.1) 1 s t.1 x hst
        (AppendixCExtension.density (expHeightState h).1)).toReal -
      Real.log (GreensCDRP.superposition (M.green ω.1) 1 s t.1 0 hst
        (AppendixCExtension.density (expHeightState h).1)).toReal := by
  -- Pull the simultaneous physical-integral event back to the regular domain.
  have hint := AppendixCExtension.physical_solution_integral_ae_provider M
  rw [← (AppendixCExtension.sample_probability_provider M).2.2.1] at hint
  have hsample := ae_of_ae_map
    (measurable_subtype_coe : Measurable (Subtype.val : AppendixCExtension.Sample M → Ω)).aemeasurable
    hint
  filter_upwards [hsample] with ω hω
  intro s t hst h x
  -- Apply the physical formula to the exponential profile at x and at zero.
  have hx := hω s (expHeightState h).1 t.1 hst x
  have hzero := hω s (expHeightState h).1 t.1 hst 0
  have hphysical (z : ℝ) :
      AppendixCExtension.physicalSolution M s t ω.1 (expHeightState h).1 z =
        GreensCDRP.superposition (M.green ω.1) 1 s t.1 z hst
          (AppendixCExtension.density (expHeightState h).1) := by
    simp only [AppendixCExtension.physicalSolution, dite_eq_left hst]
  have hxpos : 0 < (AppendixCExtension.physicalSolution M s t ω.1
      (expHeightState h).1 x).toReal :=
    ENNReal.toReal_pos hx.2.1.ne' hx.2.2.1.ne
  have hzeropos : 0 < (AppendixCExtension.physicalSolution M s t ω.1
      (expHeightState h).1 0).toReal :=
    ENNReal.toReal_pos hzero.2.1.ne' hzero.2.2.1.ne
  refine ⟨hx.1, hzero.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hphysical x) ▸ hx.2.1
  · exact (hphysical x) ▸ hx.2.2.1
  · exact (hphysical 0) ▸ hzero.2.1
  · exact (hphysical 0) ▸ hzero.2.2.1
  -- Normalization divides by the positive value at zero; take its logarithm.
  change Real.log ((AppendixCExtension.physicalSolution M s t ω.1
    (expHeightState h).1 x).toReal / (AppendixCExtension.physicalSolution M s t ω.1
    (expHeightState h).1 0).toReal) = _
  rw [Real.log_div hxpos.ne' hzeropos.ne', hphysical x, hphysical 0]

end KPZErgodicity

end
