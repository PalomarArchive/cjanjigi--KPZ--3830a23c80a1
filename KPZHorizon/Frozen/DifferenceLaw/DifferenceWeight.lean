module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

noncomputable def differenceWeight (β : PositiveTemperature) (lam : ℝ)
    (B : C(ℝ, ℝ)) (x : ℝ) : ℝ :=
  Real.exp (Real.sqrt 2 * β.1 * B x + lam * β.1 * x)

end KPZHorizon

end
