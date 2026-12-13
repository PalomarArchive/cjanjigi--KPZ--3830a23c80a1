module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

def cicm : Set (ℝ → ℝ) :=
  {f | Continuous f ∧ (∀ x : ℝ, 0 < f x) ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * f x)) < ∞}

end GreensCDRP

end

