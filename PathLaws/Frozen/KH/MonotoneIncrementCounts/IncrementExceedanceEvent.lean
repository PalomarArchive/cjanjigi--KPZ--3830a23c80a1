module

public import Mathlib.Basic.Real.Basic

@[expose] public section

universe u

namespace PathLaws.Monotone

def incrementExceedanceEvent {Ω : Type u} (X : ℝ → Ω → ℝ)
    (s t ε : ℝ) : Set Ω :=
  {ω | ε < X t ω - X s ω}

end PathLaws.Monotone

end
