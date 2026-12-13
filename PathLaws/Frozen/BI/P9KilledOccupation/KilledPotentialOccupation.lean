module

public import PathLaws.Frozen.BI.P8KilledHalfLine.FirstZeroTime
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def killedPotentialOccupation (V : ℝ → ℝ≥0) (a : ℝ≥0)
    (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ∫⁻ v : ℝ in {v | 0 < v ∧
      (v.toNNReal : WithTop ℝ≥0) < firstZeroTime a w},
    (V (varianceTwoPathEval a v.toNNReal w) : ℝ≥0∞)

end PathLaws

end
