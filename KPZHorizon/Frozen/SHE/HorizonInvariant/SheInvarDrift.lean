module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

noncomputable def sheInvarDrift (β : PositiveTemperature) (N : ℕ+) (lam : ℝ) : ℝ :=
  (lam + β.1 / 2) * (N : ℝ) ^ (-1 / 4 : ℝ) + β.1⁻¹ * (N : ℝ) ^ (1 / 4 : ℝ)

end KPZHorizon

end
