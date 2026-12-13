module

public import PathLaws.Frozen.BI.P8KilledHalfLine.FirstZeroTime
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable def orderedKilledPotentialOccupation (V : ℝ → ℝ≥0)
    (a : ℝ≥0) (w : C(ℝ≥0, ℝ)) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ v in {v : Fin n → ℝ | StrictMono v ∧
      ∀ i, 0 < v i ∧
        ((v i).toNNReal : WithTop ℝ≥0) < firstZeroTime a w},
    ∏ i, (V (varianceTwoPathEval a (v i).toNNReal w) : ℝ≥0∞)
      ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ))

end PathLaws

end
