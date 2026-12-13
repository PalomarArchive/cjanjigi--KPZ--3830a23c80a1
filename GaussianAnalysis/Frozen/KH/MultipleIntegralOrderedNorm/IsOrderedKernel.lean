module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Constructions.Pi
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.OrderedDomain

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis.MultipleIntegral

def is_ordered_kernel {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (τ : T → ℝ) (k : ℕ) (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ))) : Prop :=
  ∀ᵐ q ∂Measure.pi (fun _ : Fin k => μ), q ∉ orderedDomain τ k → f q = 0

end GaussianAnalysis.MultipleIntegral

end
