module

public import KPZHorizon.Frozen.OCY.BoundaryLimit.ScaledOcyBoundaryValue

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

def is_normalized_scaled_ocy_boundary (B : Environment) (γ : InverseTemperature)
    (N : ℕ+) (t : ℝ) (ht : 0 < t) {k : ℕ}
    (f U : C(ℝ, Fin k → ℝ)) : Prop :=
  ∃ A : C(ℝ, Fin k → ℝ),
    (∀ (i : Fin k) (y : ℝ),
      scaled_ocy_boundary_value B γ N t y ht (fun x => f x i) (A y i)) ∧
    (∀ i : Fin k, 0 < A 0 i) ∧
    ∀ (y : ℝ) (i : Fin k), U y i = A y i / A 0 i

end KPZHorizon

end
