module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section

open MeasureTheory

namespace KPZInvariance

noncomputable def timeTranslateNoiseTest (u : ℝ)
    (h : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
  Lp.compMeasurePreserving (fun p : ℝ × ℝ => p + (-u, 0))
    (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (-u, 0)) h

end KPZInvariance
