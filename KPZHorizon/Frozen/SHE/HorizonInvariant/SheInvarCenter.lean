module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

noncomputable def sheInvarCenter (β : PositiveTemperature) (N : ℕ+) : ℝ :=
  Real.sqrt (N : ℝ) + β.1 ^ 2 / 2

end KPZHorizon

end
