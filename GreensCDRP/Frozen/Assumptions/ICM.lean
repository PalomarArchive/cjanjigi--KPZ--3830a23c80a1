module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

def icm : Set (Measure ℝ) :=
  {μ | μ ≠ 0 ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂μ) < ∞}

end GreensCDRP

end

