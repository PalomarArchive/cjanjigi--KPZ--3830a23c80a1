module

public import KPZHorizon.Frozen.DifferenceLaw.HorizonDifference

@[expose] public section

open scoped NNReal

namespace KPZHorizon

def horizonHalfDifference (lam : OrderedDrifts 2) (F : HorizonPath) : C(ℝ≥0, ℝ) where
  toFun y := horizonDifference lam F (y : ℝ)
  continuous_toFun := (horizonDifference lam F).continuous.comp continuous_subtype_val

end KPZHorizon

end
