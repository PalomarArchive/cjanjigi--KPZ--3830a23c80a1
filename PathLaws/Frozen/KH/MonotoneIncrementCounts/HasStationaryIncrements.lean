module

public import Mathlib.Probability.IdentDistrib

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

universe u

namespace PathLaws.Monotone

def has_stationary_increments {Ω : Type u} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ a : ℝ, IdentDistrib
    (fun (ω : Ω) (t : ℝ) => X (t + a) ω - X a ω)
    (fun (ω : Ω) (t : ℝ) => X t ω - X 0 ω) P P

end PathLaws.Monotone

end
