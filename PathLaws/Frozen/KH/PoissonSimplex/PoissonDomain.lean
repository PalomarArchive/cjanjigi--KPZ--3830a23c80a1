module

public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace PathLaws.Poisson

def poisson_domain (n : ℤ) (y : ℝ) : Prop :=
  0 ≤ n ∧ 0 ≤ y

end PathLaws.Poisson

end
