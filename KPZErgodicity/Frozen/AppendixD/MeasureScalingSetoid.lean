module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.CompactlySupported

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- Positive finite scaling in `sec:quotient`, also used in the zero-class remark. -/
def measureScalingSetoid : Setoid (Measure ℝ) where
  r μ ν := ∃ c : ℝ≥0, 0 < c ∧ μ = c • ν
  iseqv := {
    refl := fun μ => ⟨1, zero_lt_one, (one_smul ℝ≥0 μ).symm⟩
    symm := by
      rintro μ ν ⟨c, hc, h⟩
      refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
      rw [h, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
    trans := by
      rintro μ ν ρ ⟨c, hc, h⟩ ⟨d, hd, h'⟩
      exact ⟨c * d, mul_pos hc hd, by rw [h, h', smul_smul]⟩ }

end KPZErgodicity.AppendixD

end
