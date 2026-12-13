module

public import KPZErgodicity.Frozen.AppendixC.VariationNorm
public import KPZErgodicity.Frozen.AppendixC.EventDifferenceSup
public import KPZErgodicity.Frozen.AppendixC.DensityDeficit
public import PathLaws.Measure.LocalizedVariation

/-! Density localization for the total variation comparison. -/

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- In `lm:var-dist`, the density deficit controls the signed event supremum
and half the unhalved variation, with a complement error after localization. -/
theorem total_variation_local_bound_provider {Ω : Type*} [MeasurableSpace Ω]
    (P Q : ProbabilityMeasure Ω) (_hQP : (Q : Measure Ω) ≪ (P : Measure Ω))
    (f : Ω → ℝ≥0) (hf : Measurable f)
    (h_density : (P : Measure Ω).withDensity (fun ω => (f ω : ℝ≥0∞)) = (Q : Measure Ω))
    (B : Set Ω) (hB : MeasurableSet B) :
    Integrable (fun ω => (f ω : ℝ)) (P : Measure Ω) ∧
    IntegrableOn (densityDeficit f) B (P : Measure Ω) ∧
    (1 / 2 : ℝ) * variationNorm P Q ≤ eventDifferenceSup P Q ∧
    eventDifferenceSup P Q ≤
      (∫ ω in B, densityDeficit f ω ∂(P : Measure Ω)) + (P : Measure Ω).real Bᶜ := by
  -- The localized event argument controls the supremum and identifies half the variation.
  obtain ⟨hfi, _, hBi, hhalf, hsup, hlocal⟩ :=
    PathLaws.localized_density_deficit P Q f hf h_density B hB
  have heq : (1 / 2 : ℝ) * variationNorm P Q = eventDifferenceSup P Q :=
    hhalf.trans hsup.symm
  exact ⟨hfi, hBi, heq.le, hsup.trans_le hlocal⟩

end KPZErgodicity.AppendixC

end
