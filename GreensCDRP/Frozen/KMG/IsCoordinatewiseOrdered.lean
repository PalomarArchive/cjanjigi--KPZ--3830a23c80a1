module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace GreensCDRP

universe u

def IsCoordinatewiseOrdered {n : ℕ} (B : Fin n → Set ℝ) : Prop :=
  ∀ i j : Fin n, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a < b

end GreensCDRP

end
