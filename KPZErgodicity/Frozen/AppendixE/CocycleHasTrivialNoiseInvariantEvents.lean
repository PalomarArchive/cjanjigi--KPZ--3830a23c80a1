module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseNoiseField
public import KPZErgodicity.Frozen.AppendixE.CocycleSkewProduct

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `lm:attr2.i`: the zero-one criterion for invariant events on the noise product
field, with invariance modulo the joint law. Preservation of the law is stated separately. -/
def Cocycle.has_trivial_noise_invariant_events
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓}
    (D : Cocycle (X := X) B)
    (t : ℝ≥0) (ρ : Measure (Ω × X)) : Prop :=
  ∀ A : Set (Ω × X), MeasurableSet[B.noiseField.prod inferInstance] A →
    (D.skewProduct t ⁻¹' A =ᵐ[ρ] A) → ρ A = 0 ∨ ρ A = 1

end KPZErgodicity.AppendixE

end
