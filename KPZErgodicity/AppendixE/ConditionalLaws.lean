module

public import KPZErgodicity.Frozen.AppendixE.IsConditionalLaw
public import RandomDynamicalSystems.ConditionalLaws
public import KPZErgodicity.Frozen.AppendixE.IsMarkovian
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariant

/-! Appendix E conditional laws agree pointwise with the general bounded-test predicate. -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- In `skew`, the Appendix E and general conditional laws have the same bounded tests,
including all integrability conditions, for the same joint law and conditional family. -/
theorem is_conditional_law_iff_general
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : Measure Ω} (ρ : Measure (Ω × X)) (μ : Ω → ProbabilityMeasure X) :
    is_conditional_law (𝔓 := 𝔓) ρ μ ↔
      RandomDynamicalSystems.is_conditional_law (𝔓 := 𝔓) ρ μ := Iff.rfl

/-- `skew`: the measurable family of probabilities viewed as a Markov kernel. -/
def conditionalKernel {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → ProbabilityMeasure X) (hμ : Measurable μ) : Kernel Ω X :=
  RandomDynamicalSystems.conditionalKernel μ hμ

instance {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → ProbabilityMeasure X) (hμ : Measurable μ) :
    IsMarkovKernel (conditionalKernel μ hμ) := by
  change IsMarkovKernel (RandomDynamicalSystems.conditionalKernel μ hμ)
  infer_instance

/-- `skew`: the composite product satisfies the bounded Borel integral characterization. -/
theorem is_conditional_law_compProd
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (𝔓 : Measure Ω) [IsProbabilityMeasure 𝔓]
    (μ : Ω → ProbabilityMeasure X) (hμ : Measurable μ) :
    is_conditional_law (𝔓 := 𝔓) (𝔓 ⊗ₘ conditionalKernel μ hμ) μ := by
  exact RandomDynamicalSystems.is_conditional_law_compProd 𝔓 μ hμ

/-- `skew`: bounded Borel tests determine a finite joint law. -/
theorem eq_compProd_of_is_conditional_law
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
    {ρ : Measure (Ω × X)} [IsFiniteMeasure ρ]
    {μ : Ω → ProbabilityMeasure X} (h : is_conditional_law (𝔓 := 𝔓) ρ μ) :
    ρ = 𝔓 ⊗ₘ conditionalKernel μ h.1 := by
  exact RandomDynamicalSystems.eq_compProd_of_is_conditional_law h

/-- `E1.iv`: averaging the conditional kernel recovers the prescribed state marginal. -/
theorem conditional_kernel_mean
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
    {ρ : Measure (Ω × X)} [IsFiniteMeasure ρ]
    (μ : Ω → ProbabilityMeasure X) (hμ : is_conditional_law (𝔓 := 𝔓) ρ μ)
    (P : ProbabilityMeasure X) (hP : ρ.map Prod.snd = (P : Measure X)) :
    ∀ A, MeasurableSet A → ∫⁻ ω, (μ ω : Measure X) A ∂𝔓 = (P : Measure X) A := by
  exact RandomDynamicalSystems.conditional_kernel_mean μ hμ P hP

/-- The invariant Markovian lift with prescribed state marginal in `1to1`. -/
def IsMarkovianInvariantLift
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {𝔓 : Measure Ω} {B : WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (ρ : Measure (Ω × X)) : Prop :=
  D.is_invariant ρ ∧ is_markovian B ρ ∧ ρ.map Prod.snd = (P : Measure X)

end KPZErgodicity.AppendixE

end
