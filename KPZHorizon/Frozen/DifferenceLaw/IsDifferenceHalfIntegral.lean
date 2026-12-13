module

public import KPZHorizon.Frozen.DifferenceLaw.DifferenceWeight
public import KPZHorizon.Frozen.DifferenceLaw.NonnegativeHalfIntegralPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory PathLaws.Queues
open scoped NNReal

namespace KPZHorizon

def is_difference_half_integral (β : PositiveTemperature) (lam : ℝ)
    (B : C(ℝ, ℝ)) (Y : NonnegativeHalfIntegralPath) : Prop :=
  ∀ y : ℝ≥0,
    IntervalIntegrable (differenceWeight β lam B) volume 0 (y : ℝ) ∧
      Y.1 y = ∫ x in 0..(y : ℝ), differenceWeight β lam B x

end KPZHorizon

end
