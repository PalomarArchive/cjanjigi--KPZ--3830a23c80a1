module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def TendstoKernelMAE {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Qn : ℕ → MarkovKernel Ω)
    (Q : MarkovKernel Ω) : Prop :=
  ∀ P ∈ M, ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
    ∃ (Qnf : ℕ → Ω → ℝ) (Qf : Ω → ℝ),
      (∀ n : ℕ, KernelActsOnFunction (Qn n) f (Qnf n)) ∧
      KernelActsOnFunction Q f Qf ∧
      ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun n => Qnf n ω) atTop (𝓝 (Qf ω))

end ExtremeDecomposition

end
