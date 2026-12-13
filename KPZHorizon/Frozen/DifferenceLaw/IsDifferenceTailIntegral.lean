module

public import KPZHorizon.Frozen.DifferenceLaw.DifferenceWeight
public import KPZHorizon.Frozen.DifferenceLaw.PositiveTailIntegralPath
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

def is_difference_tail_integral (β : PositiveTemperature) (lam : ℝ)
    (B : C(ℝ, ℝ)) (A : PositiveTailIntegralPath) : Prop :=
  ∀ y : ℝ,
    IntegrableOn (differenceWeight β lam B) (Set.Iic y) ∧
      A.1 y = ∫ x in Set.Iic y, differenceWeight β lam B x

end KPZHorizon

end
