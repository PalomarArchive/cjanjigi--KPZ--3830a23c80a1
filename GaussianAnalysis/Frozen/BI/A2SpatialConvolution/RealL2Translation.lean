module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis

def realL2Translation (v : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => x - v)
    (measurePreserving_sub_right volume v)

end GaussianAnalysis

end
