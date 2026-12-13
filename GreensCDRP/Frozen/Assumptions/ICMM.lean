module

public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal NNReal

def icmm (p : ℝ≥0) : Set (Measure ℝ × Measure ℝ) :=
  {q | q.1 ∈ icm ∧ q.2 ∈ icm ∧ ∀ a : ℝ, 0 < a →
    (∫⁻ z : ℝ, ∫⁻ w : ℝ,
      ENNReal.ofReal (Real.exp (-(a * (w - z) ^ 2)) *
        (1 + |w| ^ (p : ℝ) + |z| ^ (p : ℝ))) ∂q.1 ∂q.2) < ∞}

end GreensCDRP

end

