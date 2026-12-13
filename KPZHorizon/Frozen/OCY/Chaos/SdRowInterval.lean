module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import KPZHorizon.Frozen.OCY.Chaos.SdNoiseMeasure

@[expose] public section

open MeasureTheory

namespace KPZHorizon

noncomputable def sdRowInterval (r : ℤ) (a b : ℝ) : Lp ℝ 2 sdNoiseMeasure :=
  indicatorConstLp 2
    ((measurableSet_singleton r).prod (measurableSet_Ioc (a := a) (b := b)))
    (by simp [sdNoiseMeasure, Measure.prod_prod]) (1 : ℝ)

end KPZHorizon

end
