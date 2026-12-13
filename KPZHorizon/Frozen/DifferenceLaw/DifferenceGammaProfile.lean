module

public import KPZHorizon.Frozen.DifferenceLaw.NonnegativeHalfIntegralPath
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open PathLaws.Queues
open scoped NNReal

namespace KPZHorizon

noncomputable def differenceGammaProfile (β : PositiveTemperature)
    (X : {x : ℝ // 0 < x}) (Y : NonnegativeHalfIntegralPath) : C(ℝ≥0, ℝ) where
  toFun y := β.1⁻¹ * Real.log (1 + X.1 * Y.1 y)
  continuous_toFun := by
    have hpos : ∀ y : ℝ≥0, 0 < 1 + X.1 * Y.1 y := fun y =>
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg X.2.le (Y.2 y))
    exact continuous_const.mul
      ((continuous_const.add (continuous_const.mul Y.1.continuous)).log
        (fun y => (hpos y).ne'))

end KPZHorizon

end
