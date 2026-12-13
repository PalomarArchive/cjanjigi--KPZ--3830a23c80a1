module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction
public import ExtremeDecomposition.Frozen.Spec.Specification.Specification

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

def IsGibbsState {L Ω : Type*} [PartialOrder L] [m : MeasurableSpace Ω]
    (spec : Specification L Ω) (P : ProbabilityMeasure Ω) : Prop :=
  ∀ f : Ω → ℝ, IsBoundedMeasurable m f → ∀ Λ : L,
    ∃ Pf : Ω → ℝ, KernelActsOnFunction (spec.kernel Λ) f Pf ∧
      Integrable f (P : Measure Ω) ∧
      (P : Measure Ω)[f | spec.field Λ] =ᵐ[(P : Measure Ω)] Pf

end ExtremeDecomposition

end
