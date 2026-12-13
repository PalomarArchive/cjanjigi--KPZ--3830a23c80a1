module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Order.Directed
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

structure Specification (L Ω : Type*) [PartialOrder L] [m : MeasurableSpace Ω] where
  directed : IsDirected L (· ≤ ·)
  field : L → MeasurableSpace Ω
  field_le : ∀ Λ : L, field Λ ≤ m
  kernel : L → MarkovKernel Ω
  decreasing : ∀ Λ Λ' : L, Λ ≤ Λ' → field Λ' ≤ field Λ
  absorption : ∀ Λ Λ' : L, Λ ≤ Λ' →
    (kernel Λ).val ∘ₖ (kernel Λ').val = (kernel Λ').val
  output_measurable : ∀ (Λ : L) (f : Ω → ℝ), IsBoundedMeasurable m f →
    ∃ Pf : Ω → ℝ, KernelActsOnFunction (kernel Λ) f Pf ∧
      IsBoundedMeasurable (field Λ) Pf
  identity_on_field : ∀ (Λ : L) (f : Ω → ℝ), IsBoundedMeasurable (field Λ) f →
    KernelActsOnFunction (kernel Λ) f f

end ExtremeDecomposition

end
