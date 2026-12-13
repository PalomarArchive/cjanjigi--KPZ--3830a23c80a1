module
public import PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

noncomputable def ocyScalingPrefactor (N : ℕ+) (γ : InverseTemperature)
    (s t x y : ℝ) : ℝ :=
  Real.sqrt (N : ℝ) * Real.exp
    (-(N : ℝ) * (1 + γ.1 ^ 2 / 2) * (t - s) -
      Real.sqrt (N : ℝ) * (1 + γ.1 ^ 2 / 2) * (y - x))

end KPZHorizon

end
