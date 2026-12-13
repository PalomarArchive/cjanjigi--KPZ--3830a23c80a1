module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.TendstoBoundedly

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

def HasSupportClosureProperty {Ω : Type*} (m : MeasurableSpace Ω)
    (W : Set (Ω → ℝ)) : Prop :=
  ∀ H : Set (Ω → ℝ), W ⊆ H →
    (∀ f ∈ H, ∀ g ∈ H, (fun ω => f ω + g ω) ∈ H) →
    (∀ (c : ℝ) (f : Ω → ℝ), f ∈ H → (fun ω => c * f ω) ∈ H) →
    (∀ (f : ℕ → Ω → ℝ) (g : Ω → ℝ),
      (∀ n : ℕ, f n ∈ H) → TendstoBoundedly f g → g ∈ H) →
    ∀ f : Ω → ℝ, IsBoundedMeasurable m f → f ∈ H

end ExtremeDecomposition

end
