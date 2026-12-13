module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace KPZInvariance

def chronologicalTimeRegion (n : ℕ) (s t : ℝ) : Set (Fin n → ℝ) :=
  {r | StrictMono r ∧ ∀ i, s < r i ∧ r i < t}

end KPZInvariance

end
