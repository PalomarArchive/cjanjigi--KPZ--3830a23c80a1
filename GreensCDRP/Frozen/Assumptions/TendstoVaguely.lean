module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

def TendstoVaguely (μs : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  IsLocallyFiniteMeasure μ ∧ (∀ n : ℕ, IsLocallyFiniteMeasure (μs n)) ∧
  ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
    (∀ n : ℕ, Integrable φ (μs n)) ∧ Integrable φ μ ∧
    Tendsto (fun n => ∫ x, φ x ∂μs n) atTop (𝓝 (∫ x, φ x ∂μ))

end GreensCDRP

end
