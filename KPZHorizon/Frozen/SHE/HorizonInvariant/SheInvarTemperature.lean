module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

noncomputable def sheInvarTemperature (β : PositiveTemperature) (N : ℕ+) :
    PositiveTemperature :=
  ⟨(N : ℝ) ^ (-1 / 4 : ℝ) * β.1,
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr N.pos) _) β.2⟩

end KPZHorizon

end
