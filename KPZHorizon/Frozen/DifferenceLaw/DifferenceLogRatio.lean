module

public import KPZHorizon.Frozen.DifferenceLaw.PositiveTailIntegralPath
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

noncomputable def differenceLogRatio (β : PositiveTemperature)
    (A : PositiveTailIntegralPath) : C(ℝ, ℝ) where
  toFun y := β.1⁻¹ * Real.log (A.1 y / A.1 0)
  continuous_toFun := by
    have hratio : ∀ y : ℝ, 0 < A.1 y / A.1 0 :=
      fun y => div_pos (A.2 y) (A.2 0)
    exact continuous_const.mul
      ((A.1.continuous.div_const (A.1 0)).log (fun y => (hratio y).ne'))

end KPZHorizon

end
