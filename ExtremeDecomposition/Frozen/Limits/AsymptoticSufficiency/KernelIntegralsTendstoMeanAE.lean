module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def KernelIntegralsTendstoMeanAE {Ω : Type*} [MeasurableSpace Ω]
    (Qn : ℕ → MarkovKernel Ω) (P : ProbabilityMeasure Ω) (f : Ω → ℝ) : Prop :=
  Measurable f ∧ Integrable f (P : Measure Ω) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      (∀ n : ℕ, Integrable f ((Qn n).val ω)) ∧
      Tendsto (fun n => ∫ ω', f ω' ∂((Qn n).val ω)) atTop
        (𝓝 (∫ ω', f ω' ∂(P : Measure Ω)))

end ExtremeDecomposition

end
