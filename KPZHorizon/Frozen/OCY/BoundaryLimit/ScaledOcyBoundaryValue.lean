module
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledOcyKernel

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

def scaled_ocy_boundary_value (B : Environment) (γ : InverseTemperature)
    (N : ℕ+) (t y : ℝ) (ht : 0 < t) (f : ℝ → ℝ) (v : ℝ) : Prop :=
  IntegrableOn (fun x => f x * scaledOcyKernel B γ N ⟨(0, x, t, y), ht⟩)
    (Set.Iic (t * Real.sqrt (N : ℝ) + y)) ∧
  v = ∫ x in Set.Iic (t * Real.sqrt (N : ℝ) + y),
    f x * scaledOcyKernel B γ N ⟨(0, x, t, y), ht⟩

end KPZHorizon

end
