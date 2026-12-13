module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace GreensCDRP

def weylChamber (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x}

end GreensCDRP

end
