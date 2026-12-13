module

public import KPZErgodicity.Frozen.AppendixE.CocycleTransitionLaw
public import KPZErgodicity.Frozen.AppendixE.CocycleIsStationary

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- Total ergodicity of the Markov kernel (`lm:attr2.iii`), using its invariant-set criterion.
This includes stationarity; the zero-one criterion is imposed at every positive time. -/
def Cocycle.is_totally_ergodic
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) : Prop :=
  D.is_stationary P ∧ ∀ t : ℝ≥0, 0 < t → ∀ A : Set X, MeasurableSet A →
    (∀ᵐ x ∂(P : Measure X), (D.transitionLaw t x : Measure X) A =
      A.indicator (fun _ => (1 : ℝ≥0∞)) x) →
    (P : Measure X) A = 0 ∨ (P : Measure X) A = 1

end KPZErgodicity.AppendixE

end
