module

public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

def is_normalized_she_boundary (z : GreensCDRP.NormalizedGreenFunction)
    (β : PositiveTemperature) (t : ℝ) (ht : 0 < t) {k : ℕ}
    (f U : C(ℝ, Fin k → ℝ)) : Prop :=
  ∃ A : C(ℝ, Fin k → ℝ),
    (∀ (i : Fin k) (y : ℝ),
      GreensCDRP.she_solution_value z β.1 0 t y ht (fun x => f x i) (A y i)) ∧
    (∀ i : Fin k, 0 < A 0 i) ∧
    ∀ (y : ℝ) (i : Fin k), U y i = A y i / A 0 i

end KPZHorizon

end
