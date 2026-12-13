module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory

namespace PathLaws.Queues

def is_reciprocal_exponential_functional
    (β : PositiveTemperature) (lam : ℝ) (W : C(ℝ, ℝ)) (z : ℝ) : Prop :=
  0 < lam ∧
    IntegrableOn (fun x => Real.exp (Real.sqrt 2 * β.1 * W x + lam * β.1 * x))
      (Set.Iic 0) ∧
    0 < (∫ x in Set.Iic 0, Real.exp (Real.sqrt 2 * β.1 * W x + lam * β.1 * x)) ∧
    z = (∫ x in Set.Iic 0, Real.exp (Real.sqrt 2 * β.1 * W x + lam * β.1 * x))⁻¹

end PathLaws.Queues

end
