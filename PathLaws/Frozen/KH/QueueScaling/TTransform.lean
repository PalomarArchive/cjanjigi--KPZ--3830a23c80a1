module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace PathLaws.Queues

noncomputable def tTransform (γ : PositiveTemperature) (α : ℝ)
    (f : C(ℝ, ℝ)) : C(ℝ, ℝ) where
  toFun x := γ.1⁻¹ * f (γ.1 ^ 2 * x) + α * x
  continuous_toFun := (continuous_const.mul
    (f.continuous.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul continuous_id)

end PathLaws.Queues

end
